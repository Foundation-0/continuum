#!/usr/bin/env python3
"""Bounded-RAM streaming transcoder for a split POSIX tar.

A shard file (.nsz) is a sequence of independently compressed frames.
Each frame is at most ``frame_bytes`` of the original tar stream, so a
reader never has to hold a multi-gigabyte shard in memory. The default
frame cap is 32 MiB. The transcoder refuses a configuration whose
explicit buffers could reach 512 MiB.

Reconstruction writes the original tar bytes back, then the same part
size produces the same SHA256SUMS.parts text (64 hex digits, two spaces,
the part name, a newline).

No network calls are made by the self-test. HTTP range access is the
pure function ``locate_spans`` plus ``CallbackSplitStream``, which the
self-test drives with in-memory parts.
"""

from __future__ import annotations

import base64
import hashlib
import io
import json
import os
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile
import zlib
from pathlib import Path

NSZ_MAGIC = b"NSZ1"
FRAME_MAGIC = b"NSZF"
NSZ_VERSION = 1
CODEC_ZLIB = 1
CODEC_LZMA = 2
CODEC_ZSTD = 3
CODEC_BZ2 = 4
CODEC_OF = {"zlib": CODEC_ZLIB, "lzma": CODEC_LZMA, "zstd": CODEC_ZSTD, "bz2": CODEC_BZ2}
NAME_OF = {value: key for key, value in CODEC_OF.items()}
RAM_CEILING = 512 * 1024 * 1024
DEFAULT_FRAME = 32 * 1024 * 1024
# SHA-256 of the empty string. It is not the published hold_splines member.
EMPTY_SHA256 = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
HOLD_SPLINES_SHA256 = "3e4fa5930dc53be93b52b785d02acfc65f2e943042b602da7d33513dc2c6f60b"
HOLD_SPLINES_SIZE = 8709620354
# HTTP/2 206 body, bytes 30942720-30944255 of alpha1.tar.part00.
HOLD_HEADER_SHA256 = "036d2a7658980d7260b90025ba5bdb6b10f2f5044ec5748d7cf6635774f7be87"
HOLD_HEADER_B64 = "Li8uL0BQYXhIZWFkZXIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADAwMDAwMDAAMDAwMDAwMAAwMDAwMDAwADAwMDAwMDAwMDIzADAwMDAwMDAwMDAwADAxMDIxMAAgeAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB1c3RhcgAwMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAxOSBzaXplPTg3MDk2MjAzNTQKAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAGFscGhhMS9jb3VudC9ob2xkX3NwbGluZXMubnB6AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAwMDAwNjQ0ADAwMDAwMDAAMDAwMDAwMAAwMDAwMDAwMDAwMAAxNTMxNDA1MjQwMAAwMTM0NzYAIDAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAdXN0YXIAMDAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"


def fail(message: str) -> None:
    raise RuntimeError(message)


def check(condition: bool, message: str) -> None:
    if not condition:
        fail(message)


def refuse_stale_empty(name: str, size: int, digest: str) -> None:
    """Reject a zero-byte npz, and any stand-in for hold_splines.npz.

    The published member is 8,709,620,354 bytes. A ustar header stores a
    zero size field for it and puts the real size in the preceding pax
    record. Recording the empty-file digest for that name is a stale checksum.
    """
    base = name.replace("\\", "/").rsplit("/", 1)[-1]
    if base == "hold_splines.npz":
        if int(size) != HOLD_SPLINES_SIZE or digest != HOLD_SPLINES_SHA256:
            fail(
                "hold_splines.npz size %s digest %s does not match published size %s digest %s"
                % (size, digest, HOLD_SPLINES_SIZE, HOLD_SPLINES_SHA256)
            )
    if base.endswith(".npz") and int(size) == 0 and digest == EMPTY_SHA256:
        fail("refusing a zero-byte npz fixture: %s" % name)


def sha256_bytes(blob: bytes) -> bytes:
    return hashlib.sha256(blob).digest()


def sha256_hex(blob: bytes) -> str:
    return hashlib.sha256(blob).hexdigest()


def zstd_path() -> str | None:
    return shutil.which("zstd")


def compress_blob(codec: str, blob: bytes) -> bytes:
    if codec == "zlib":
        return zlib.compress(blob, 9)
    if codec == "bz2":
        import bz2
        return bz2.compress(blob, 9)
    if codec == "lzma":
        import lzma
        return lzma.compress(blob, preset=6)
    if codec == "zstd":
        tool = zstd_path()
        if tool is None:
            fail("zstd CLI is not installed")
        proc = subprocess.run(
            [tool, "-T1", "-q", "-3", "-c"],
            input=blob,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=False,
        )
        if proc.returncode != 0:
            fail("zstd compress failed")
        return proc.stdout
    fail(f"unknown codec {codec}")
    return b""


def decompress_blob(codec: str, blob: bytes) -> bytes:
    if codec == "zlib":
        return zlib.decompress(blob)
    if codec == "bz2":
        import bz2
        return bz2.decompress(blob)
    if codec == "lzma":
        import lzma
        return lzma.decompress(blob)
    if codec == "zstd":
        tool = zstd_path()
        if tool is None:
            fail("zstd CLI is not installed")
        proc = subprocess.run(
            [tool, "-d", "-q", "-c"],
            input=blob,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=False,
        )
        if proc.returncode != 0:
            fail("zstd decompress failed")
        return proc.stdout
    fail(f"unknown codec {codec}")
    return b""


def configuration_ok(frame_bytes: int, max_ram: int) -> None:
    """Refuse a frame size that cannot be compressed under the RAM ceiling.

    The transcoder keeps one uncompressed frame, its compressed image,
    and a short carry while the tar scanner finishes a 512-byte header.
    Four frame copies plus a 2 MiB margin is the explicit budget.
    """
    if frame_bytes < 512:
        fail("frame_bytes must be at least 512")
    if max_ram > RAM_CEILING:
        fail("max_ram exceeds 512 MiB")
    if frame_bytes * 4 + 2_000_000 > max_ram:
        fail("frame_bytes does not fit in max_ram")


def locate_spans(part_sizes: list[int], offset: int, length: int) -> list[tuple[int, int, int]]:
    """Map a global half-open range onto (part_index, local_offset, count) spans."""
    if offset < 0 or length < 0:
        fail("negative range")
    spans: list[tuple[int, int, int]] = []
    left = length
    pos = offset
    total = sum(part_sizes)
    if pos + left > total:
        fail("range exceeds the split stream")
    while left:
        consumed = 0
        index = 0
        found = False
        for index, size in enumerate(part_sizes):
            if pos < consumed + size:
                local = pos - consumed
                take = min(left, size - local)
                spans.append((index, local, take))
                pos += take
                left -= take
                found = True
                break
            consumed += size
        if not found:
            fail("locate_spans fell off the end")
    return spans


def merkle_root(digests: list[bytes]) -> bytes:
    """Pairwise SHA-256 over raw digest bytes. An odd trailing node is promoted."""
    if not digests:
        return hashlib.sha256(b"").digest()
    level = list(digests)
    while len(level) > 1:
        nxt: list[bytes] = []
        index = 0
        while index < len(level):
            if index + 1 < len(level):
                nxt.append(hashlib.sha256(level[index] + level[index + 1]).digest())
                index += 2
            else:
                nxt.append(level[index])
                index += 1
        level = nxt
    return level[0]


def _tar_checksum_ok(block: bytes) -> bool:
    stored = block[148:156].split(b"\0", 1)[0].strip() or b"0"
    try:
        expected = int(stored, 8)
    except ValueError:
        return False
    total = sum(block[:148]) + sum(block[156:]) + 8 * 32
    return total == expected


def _parse_tar_number(field: bytes) -> int:
    """POSIX octal, or GNU base-256 when the high bit of the first byte is set."""
    if not field:
        fail("empty tar numeric field")
    marker = field[0]
    if marker in (0x80, 0xFF):
        rest = field[1:]
        value = int.from_bytes(rest, "big", signed=False)
        if marker == 0xFF:
            value -= 1 << (8 * len(rest))
        return value
    text = field.split(b"\x00", 1)[0].strip(b" ")
    if text == b"":
        return 0
    for byte in text:
        if byte < 48 or byte > 55:
            fail("bad tar octal field")
    return int(text, 8)


def _parse_ustar(block: bytes) -> dict:
    if block == b"\0" * 512:
        return {"zero": True}
    if block[257:262] != b"ustar":
        fail("tar header is not ustar")
    if not _tar_checksum_ok(block):
        fail("tar header checksum mismatch")
    name = block[0:100].split(b"\0", 1)[0].decode("utf-8", "replace")
    prefix = block[345:500].split(b"\0", 1)[0].decode("utf-8", "replace")
    if prefix:
        name = prefix + "/" + name
    size = _parse_tar_number(block[124:136])
    typeflag = block[156:157].decode("latin1") or "0"
    return {"zero": False, "name": name, "size": size, "typeflag": typeflag}


def _parse_pax(payload: bytes) -> dict[str, str]:
    out: dict[str, str] = {}
    index = 0
    limit = len(payload)
    while index < limit and payload[index] != 0:
        cursor = index
        while cursor < limit and 48 <= payload[cursor] <= 57:
            cursor += 1
        if cursor == index or cursor >= limit or payload[cursor] != 32:
            break
        length = int(payload[index:cursor])
        if length < 5 or index + length > limit:
            break
        record = payload[cursor + 1:index + length]
        if record.endswith(b"\n"):
            record = record[:-1]
        key, sep, value = record.partition(b"=")
        if sep != b"=":
            break
        out[key.decode("utf-8", "replace")] = value.decode("utf-8", "replace")
        index += length
    return out


class TarMemberScanner:
    """Incremental ustar/PAX scanner. Hashes logical file payloads only.

    PAX ``size`` and ``path`` records override the following ustar header.
    That is how members larger than 8 GiB are stored. GNU long-name blocks
    (typeflag ``L``) do the same for the name. The scanner retains at most
    the unfinished header (511 bytes) and one PAX body, capped at 1 MiB.
    """

    def __init__(self) -> None:
        self.carry = b""
        self.mode = "header"
        self.left = 0
        self.capture: bytearray | None = None
        self.hasher: "hashlib._Hash | None" = None
        self.pad_next = 0
        self.after_copy = ""
        self.override_size: int | None = None
        self.override_name: str | None = None
        self.pending_longname: str | None = None
        self.header_at = 0
        self.pos = 0
        self.members: list[dict] = []
        self.current: dict | None = None
        self.zeros = 0
        self.finished = False

    def feed(self, data: bytes) -> None:
        if self.carry:
            data = self.carry + data
            self.carry = b""
        index = 0
        limit = len(data)
        while index < limit and not self.finished:
            if self.mode == "header":
                if limit - index < 512:
                    self.carry = data[index:]
                    return
                block = data[index:index + 512]
                self.header_at = self.pos
                index += 512
                self.pos += 512
                self._on_header(block)
            else:
                have = limit - index
                take = min(self.left, have)
                chunk = data[index:index + take]
                if self.hasher is not None:
                    self.hasher.update(chunk)
                if self.capture is not None:
                    self.capture.extend(chunk)
                    if len(self.capture) > 1024 * 1024:
                        fail("tar metadata block exceeds 1 MiB")
                index += take
                self.pos += take
                self.left -= take
                if self.left == 0:
                    self._finish_copy()
        if index < limit and self.finished:
            self.pos += limit - index

    def _on_header(self, block: bytes) -> None:
        header = _parse_ustar(block)
        if header.get("zero"):
            self.zeros += 1
            if self.zeros >= 2:
                self.finished = True
            return
        self.zeros = 0
        name = header["name"]
        size = int(header["size"])
        typeflag = header["typeflag"]
        if typeflag in ("x", "g", "L", "K"):
            self.capture = bytearray()
            self.hasher = None
            self.current = {"kind": typeflag, "name": name}
            self._copy(size, "meta")
            return
        if self.override_name:
            name = self.override_name
            self.override_name = None
        if self.pending_longname is not None:
            name = self.pending_longname
            self.pending_longname = None
        if self.override_size is not None:
            size = self.override_size
            self.override_size = None
        if typeflag in ("0", "\0", "7"):
            self.current = {
                "name": name,
                "size": size,
                "data_offset": self.pos,
                "header_offset": self.header_at,
            }
            self.hasher = hashlib.sha256() if size else None
            self.capture = None
            self._copy(size, "file")
            return
        self.current = {"name": name, "size": size, "typeflag": typeflag, "header_offset": self.header_at}
        self.hasher = None
        self.capture = None
        self._copy(size, "skip")

    def _copy(self, size: int, kind: str) -> None:
        self.pad_next = (512 - (size % 512)) % 512
        self.after_copy = kind
        if size == 0:
            self._finish_copy()
            return
        self.mode = "copy"
        self.left = size

    def _finish_copy(self) -> None:
        kind = self.after_copy
        if kind == "meta" and self.capture is not None and self.current is not None:
            flag = self.current["kind"]
            if flag in ("x", "g"):
                records = _parse_pax(bytes(self.capture))
                if "size" in records:
                    self.override_size = int(records["size"])
                if "path" in records:
                    self.override_name = records["path"]
            elif flag == "L":
                self.pending_longname = bytes(self.capture).split(b"\0", 1)[0].decode("utf-8", "replace")
        elif kind == "file" and self.current is not None:
            digest = self.hasher.hexdigest() if self.hasher is not None else sha256_hex(b"")
            refuse_stale_empty(self.current["name"], int(self.current["size"]), digest)
            self.members.append({
                "name": self.current["name"],
                "size": self.current["size"],
                "sha256": digest,
                "data_offset": self.current["data_offset"],
                "header_offset": self.current["header_offset"],
            })
        self.capture = None
        self.hasher = None
        self.current = None
        if self.pad_next:
            self.mode = "copy"
            self.left = self.pad_next
            self.pad_next = 0
            self.after_copy = "pad"
            return
        self.mode = "header"


class LocalSplitStream:
    def __init__(self, paths: list[Path]):
        self.paths = paths
        self.sizes = [path.stat().st_size for path in paths]
        self.index = 0
        self.handle = open(paths[0], "rb") if paths else None
        self.pos = 0

    def close(self) -> None:
        if self.handle is not None:
            self.handle.close()
            self.handle = None

    def read(self, count: int) -> bytes:
        if count < 0:
            fail("negative read")
        out = bytearray()
        while count and self.handle is not None:
            chunk = self.handle.read(count)
            if not chunk:
                self.handle.close()
                self.index += 1
                if self.index >= len(self.paths):
                    self.handle = None
                    break
                self.handle = open(self.paths[self.index], "rb")
                continue
            out += chunk
            count -= len(chunk)
            self.pos += len(chunk)
        return bytes(out)


class CallbackSplitStream:
    """Read a virtual concatenation through a ``fetch(part, start, end)`` callable.

    ``end`` is inclusive, matching an HTTP Range request. The self-test
    passes a callable over local part bytes. No socket is opened.
    """

    def __init__(self, part_sizes: list[int], fetch) -> None:
        self.part_sizes = list(part_sizes)
        self.total = sum(self.part_sizes)
        self.fetch = fetch
        self.pos = 0

    def close(self) -> None:
        return None

    def read(self, count: int) -> bytes:
        if count < 0:
            fail("negative read")
        remaining = self.total - self.pos
        if remaining <= 0 or count == 0:
            return b""
        count = min(count, remaining)
        out = bytearray()
        for index, local, take in locate_spans(self.part_sizes, self.pos, count):
            blob = self.fetch(index, local, local + take - 1)
            if len(blob) != take:
                fail("range callback returned a short body")
            out += blob
        self.pos += count
        return bytes(out)


class Budget:
    def __init__(self, limit: int):
        self.limit = limit
        self.current = 0
        self.peak = 0

    def alloc(self, count: int) -> None:
        self.current += count
        if self.current > self.peak:
            self.peak = self.current
        if self.current > self.limit:
            fail("tracked RAM exceeded max_ram")

    def free(self, count: int) -> None:
        self.current -= count
        if self.current < 0:
            fail("RAM budget went negative")


def _note_parts(blob: bytes, part_size: int, state: dict) -> None:
    offset = 0
    while offset < len(blob):
        room = part_size - state["filled"]
        take = min(room, len(blob) - offset)
        state["hasher"].update(blob[offset:offset + take])
        state["filled"] += take
        offset += take
        if state["filled"] == part_size:
            state["parts"].append({
                "name": f"alpha1.tar.part{state['index']:02d}",
                "size": part_size,
                "sha256": state["hasher"].hexdigest(),
            })
            state["hasher"] = hashlib.sha256()
            state["filled"] = 0
            state["index"] += 1


def write_frame(handle, codec: str, raw: bytes) -> bytes:
    if len(raw) > 0xFFFFFFFF:
        fail("frame exceeds 4 GiB")
    compressed = compress_blob(codec, raw)
    if len(compressed) > 0xFFFFFFFF:
        fail("compressed frame exceeds 4 GiB")
    digest = sha256_bytes(raw)
    header = FRAME_MAGIC + struct.pack(
        ">BBHII",
        CODEC_OF[codec],
        0,
        0,
        len(raw),
        len(compressed),
    ) + digest
    handle.write(header)
    handle.write(compressed)
    return digest


def iter_frames(path: Path):
    with path.open("rb") as handle:
        magic = handle.read(4)
        if magic != NSZ_MAGIC:
            fail("not an nsz shard")
        version = struct.unpack(">H", handle.read(2))[0]
        codec_byte = handle.read(1)
        reserved = handle.read(1)
        if version != NSZ_VERSION or len(codec_byte) != 1 or len(reserved) != 1:
            fail("bad nsz preface")
        shard_codec = NAME_OF.get(codec_byte[0])
        if shard_codec is None:
            fail("bad shard codec")
        while True:
            magic = handle.read(4)
            if magic == b"":
                return
            if magic != FRAME_MAGIC:
                fail("bad frame magic")
            fields = handle.read(12)
            digest = handle.read(32)
            if len(fields) != 12 or len(digest) != 32:
                fail("truncated frame header")
            codec_id, _res_b, _res_h, raw_len, comp_len = struct.unpack(">BBHII", fields)
            codec = NAME_OF.get(codec_id, shard_codec)
            compressed = handle.read(comp_len)
            if len(compressed) != comp_len:
                fail("truncated frame body")
            raw = decompress_blob(codec, compressed)
            if len(raw) != raw_len or sha256_bytes(raw) != digest:
                fail("frame SHA-256 mismatch")
            yield raw


def repack_stream(
    reader,
    out_dir: Path,
    *,
    frame_bytes: int,
    shard_uncompressed: int,
    codec: str,
    part_size: int,
    max_ram: int,
) -> dict:
    configuration_ok(frame_bytes, max_ram)
    if shard_uncompressed < frame_bytes:
        fail("shard_uncompressed is smaller than a frame")
    if part_size < 1:
        fail("part_size must be positive")
    out_dir.mkdir(parents=True, exist_ok=True)
    budget = Budget(max_ram)
    scanner = TarMemberScanner()
    part_state = {
        "hasher": hashlib.sha256(),
        "filled": 0,
        "index": 0,
        "parts": [],
    }
    frame_digests: list[bytes] = []
    shards: list[dict] = []
    shard_index = 0
    shard_raw = 0
    shard_compressed = 0
    shard_frames = 0
    handle = None
    tar_hasher = hashlib.sha256()
    tar_size = 0
    shard_name = ""

    def open_shard() -> None:
        nonlocal handle, shard_name, shard_raw, shard_compressed, shard_frames
        shard_name = f"shard-{shard_index:06d}.nsz"
        handle = open(out_dir / shard_name, "wb")
        handle.write(NSZ_MAGIC)
        handle.write(struct.pack(">H", NSZ_VERSION))
        handle.write(bytes([CODEC_OF[codec], 0]))
        shard_raw = 0
        shard_compressed = 0
        shard_frames = 0

    def close_shard(final: bool) -> None:
        nonlocal handle, shard_index
        if handle is None:
            return
        handle.close()
        handle = None
        if shard_frames == 0 and not final:
            return
        shards.append({
            "name": shard_name,
            "frames": shard_frames,
            "uncompressed_bytes": shard_raw,
            "codec": codec,
        })
        shard_index += 1

    open_shard()
    try:
        while True:
            raw = reader.read(frame_bytes)
            if not raw:
                break
            budget.alloc(len(raw))
            tar_hasher.update(raw)
            tar_size += len(raw)
            _note_parts(raw, part_size, part_state)
            scanner.feed(raw)
            digest = write_frame(handle, codec, raw)
            # Compressed image is released by write_frame; count its size then drop it.
            compressed_len = handle.tell()  # not the frame size; track via digest only
            del compressed_len
            frame_digests.append(digest)
            shard_frames += 1
            shard_raw += len(raw)
            budget.free(len(raw))
            if shard_raw >= shard_uncompressed:
                close_shard(False)
                open_shard()
    finally:
        if reader_close := getattr(reader, "close", None):
            reader_close()
        if handle is not None:
            close_shard(True)
    if part_state["filled"]:
        part_state["parts"].append({
            "name": f"alpha1.tar.part{part_state['index']:02d}",
            "size": part_state["filled"],
            "sha256": part_state["hasher"].hexdigest(),
        })
    lines = [f"{item['sha256']}  {item['name']}\n" for item in part_state["parts"]]
    manifest = {
        "format": "nsz-manifest-v1",
        "codec": codec,
        "frame_bytes": frame_bytes,
        "tar_size": tar_size,
        "tar_sha256": tar_hasher.hexdigest(),
        "merkle_root": merkle_root(frame_digests).hex(),
        "merkle_rule": "pairwise-sha256-odd-promoted",
        "frame_sha256": [digest.hex() for digest in frame_digests],
        "shards": shards,
        "members": scanner.members,
        "part_size": part_size,
        "parts": part_state["parts"],
        "sha256sums_parts": "".join(lines),
        "peak_tracked_bytes": budget.peak,
        "max_ram": max_ram,
    }
    text = json.dumps(manifest, indent=2, sort_keys=True) + "\n"
    (out_dir / "manifest.json").write_text(text, encoding="utf-8")
    return manifest


def reconstruct(manifest_path: Path, out_path: Path) -> dict:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    folder = manifest_path.parent
    hasher = hashlib.sha256()
    size = 0
    with out_path.open("wb") as dst:
        for shard in manifest["shards"]:
            for raw in iter_frames(folder / shard["name"]):
                dst.write(raw)
                hasher.update(raw)
                size += len(raw)
    digest = hasher.hexdigest()
    if digest != manifest["tar_sha256"] or size != manifest["tar_size"]:
        fail("reconstructed tar does not match the manifest")
    got_frames = []
    for shard in manifest["shards"]:
        with (folder / shard["name"]).open("rb") as handle:
            if handle.read(4) != NSZ_MAGIC:
                fail("shard magic")
            handle.read(4)
            while True:
                magic = handle.read(4)
                if magic == b"":
                    break
                if magic != FRAME_MAGIC:
                    fail("frame magic during audit")
                fields = handle.read(12)
                digest_b = handle.read(32)
                _codec, _b, _h, _raw, comp_len = struct.unpack(">BBHII", fields)
                if len(handle.read(comp_len)) != comp_len:
                    fail("truncated compressed frame")
                got_frames.append(digest_b)
    if merkle_root(got_frames).hex() != manifest["merkle_root"]:
        fail("merkle root mismatch")
    if [item.hex() for item in got_frames] != manifest["frame_sha256"]:
        fail("frame hash list mismatch")
    return manifest


def write_split_parts(tar_path: Path, part_size: int, out_dir: Path) -> str:
    out_dir.mkdir(parents=True, exist_ok=True)
    lines = []
    index = 0
    with tar_path.open("rb") as src:
        while True:
            blob = src.read(part_size)
            if not blob:
                break
            name = f"alpha1.tar.part{index:02d}"
            (out_dir / name).write_bytes(blob)
            lines.append(f"{sha256_hex(blob)}  {name}\n")
            index += 1
    text = "".join(lines)
    (out_dir / "SHA256SUMS.parts").write_text(text, encoding="utf-8")
    return text


def _build_tar(members: list[tuple[str, bytes]]) -> bytes:
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode="w", format=tarfile.PAX_FORMAT) as archive:
        for name, payload in members:
            info = tarfile.TarInfo(name)
            info.size = len(payload)
            info.mtime = 0
            info.uid = 0
            info.gid = 0
            info.uname = "root"
            info.gname = "root"
            info.mode = 0o644
            info.type = tarfile.REGTYPE
            archive.addfile(info, io.BytesIO(payload))
        directory = tarfile.TarInfo("alpha1/count/ports")
        directory.type = tarfile.DIRTYPE
        directory.mode = 0o755
        directory.mtime = 0
        directory.uid = 0
        directory.gid = 0
        directory.uname = "root"
        directory.gname = "root"
        archive.addfile(directory)
    return buffer.getvalue()


def _whole_files(root: Path) -> list[Path]:
    """Whole members whose bytes match the published SHA256SUMS list."""
    files_root = root / "real_hf" / "files"
    sums_path = root / "real_hf" / "SHA256SUMS"
    found = []
    if not files_root.is_dir() or not sums_path.is_file():
        return found
    expected = {}
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        expected[name] = digest
    for path in sorted(files_root.rglob("*")):
        if not path.is_file() or "prefix_members" in path.parts:
            continue
        size = path.stat().st_size
        rel = path.relative_to(files_root).as_posix()
        if size == 0:
            digest = sha256_hex(path.read_bytes())
            if rel in expected and expected[rel] != digest:
                fail(
                    "zero-byte %s digest %s does not match published checksum %s"
                    % (rel, digest, expected[rel])
                )
            refuse_stale_empty(rel, size, digest)
            continue
        if size > 6_000_000:
            continue
        digest = sha256_hex(path.read_bytes())
        if rel in expected and expected[rel] != digest:
            fail("checksum mismatch for %s" % rel)
        if expected.get(rel) == digest:
            found.append(path)
    return found


def _ustar_block(name: str, size_field: bytes, typeflag: bytes) -> bytes:
    block = bytearray(512)
    raw = name.encode("utf-8")
    if len(raw) > 100:
        fail("fixture name longer than 100 bytes")
    if len(size_field) != 12:
        fail("size field width")
    block[0:len(raw)] = raw
    block[100:108] = b"0000644\0"
    block[108:116] = b"0000000\0"
    block[116:124] = b"0000000\0"
    block[124:136] = size_field
    block[136:148] = b"00000000000\0"
    block[156:157] = typeflag
    block[257:262] = b"ustar"
    block[263:265] = b"00"
    total = sum(block[:148]) + sum(block[156:]) + 8 * 32
    text = ("%06o\0 " % total).encode("ascii")
    if len(text) != 8:
        fail("checksum width")
    block[148:156] = text
    return bytes(block)


def _test_live_header_receipt() -> None:
    blob = base64.b64decode(HOLD_HEADER_B64)
    check(len(blob) == 1536, "receipt length")
    check(hashlib.sha256(blob).hexdigest() == HOLD_HEADER_SHA256, "receipt hash")
    check(b"19 size=8709620354\n" in blob, "pax size record")
    check(b"00000000000\x00" in blob, "ustar size field is zero")
    scanner = TarMemberScanner()
    scanner.feed(blob)
    check(scanner.current is not None, "member not open")
    check(scanner.current["name"] == "alpha1/count/hold_splines.npz", "receipt name")
    check(int(scanner.current["size"]) == HOLD_SPLINES_SIZE, "receipt size collapsed")
    check(scanner.members == [], "receipt finished the member without its payload")
    check(scanner.mode == "copy", "receipt should still be reading the payload")


def _test_pax_zero_ustar() -> None:
    payload = bytes(range(100))
    body = b"12 size=100\n"
    check(len(body) == 12, "pax body length")
    pax_header = _ustar_block("././@PaxHeader", ("%011o\0" % len(body)).encode("ascii"), b"x")
    file_header = _ustar_block("alpha1/count/demo.bin", b"00000000000\0", b"0")
    padded = payload + (b"\0" * (512 - (len(payload) % 512)))
    blob = pax_header + body + (b"\0" * (512 - len(body))) + file_header + padded + (b"\0" * 1024)
    scanner = TarMemberScanner()
    scanner.feed(blob)
    check(len(scanner.members) == 1, "pax member count")
    check(scanner.members[0]["size"] == 100, "pax size stayed at the ustar zero")
    check(scanner.members[0]["sha256"] == sha256_hex(payload), "pax payload hash")
    check(scanner.members[0]["sha256"] != EMPTY_SHA256, "pax payload hashed as empty")


def _test_base256_size() -> None:
    payload = b"xyz" * 10
    field = bytes([0x80]) + len(payload).to_bytes(11, "big")
    header = _ustar_block("alpha1/count/holds/11_0_7.npz", field, b"0")
    padded = payload + (b"\0" * (512 - (len(payload) % 512)))
    scanner = TarMemberScanner()
    scanner.feed(header + padded + (b"\0" * 1024))
    check(len(scanner.members) == 1, "base256 member count")
    check(scanner.members[0]["size"] == len(payload), "base256 size")
    check(scanner.members[0]["sha256"] == sha256_hex(payload), "base256 hash")


def _test_refuse_empty(tmp: Path) -> None:
    try:
        refuse_stale_empty("alpha1/count/hold_splines.npz", 0, EMPTY_SHA256)
    except RuntimeError as exc:
        check("hold_splines.npz" in str(exc), "refusal omitted the member name")
    else:
        fail("empty hold_splines.npz was accepted")
    root = tmp / "tree"
    files = root / "real_hf" / "files" / "count"
    files.mkdir(parents=True)
    (files / "hold_splines.npz").write_bytes(b"")
    (root / "real_hf" / "SHA256SUMS").write_text(
        "%s  count/hold_splines.npz\n" % HOLD_SPLINES_SHA256,
        encoding="utf-8",
    )
    try:
        _whole_files(root)
    except RuntimeError as exc:
        check("hold_splines.npz" in str(exc), "zero-byte fixture was not refused")
    else:
        fail("zero-byte hold_splines.npz matched the published checksum")


def _test_gnu_metadata_names() -> None:
    for kind in ("directory", "link"):
        buffer = io.BytesIO()
        with tarfile.open(fileobj=buffer, mode="w", format=tarfile.GNU_FORMAT) as archive:
            special = tarfile.TarInfo("d" * 150 if kind == "directory" else "link")
            special.type = tarfile.DIRTYPE if kind == "directory" else tarfile.SYMTYPE
            if kind == "link":
                special.linkname = "t" * 150
            archive.addfile(special)
            actual = tarfile.TarInfo("real.npz")
            actual.size = 3
            archive.addfile(actual, io.BytesIO(b"abc"))
        scanner = TarMemberScanner()
        scanner.feed(buffer.getvalue())
        check(len(scanner.members) == 1 and scanner.members[0]["name"] == "real.npz",
              "GNU metadata changed next regular member")


def run_self_test() -> dict:
    _test_gnu_metadata_names()
    _test_live_header_receipt()
    _test_pax_zero_ustar()
    _test_base256_size()
    with tempfile.TemporaryDirectory(prefix="nsz-empty-") as empty_dir:
        _test_refuse_empty(Path(empty_dir))
    root = Path(__file__).resolve().parent
    whole = _whole_files(root)
    members: list[tuple[str, bytes]] = []
    real_records = []
    for path in whole:
        rel = path.relative_to(root / "real_hf" / "files").as_posix()
        payload = path.read_bytes()
        members.append(("alpha1/" + rel, payload))
        real_records.append({"name": "alpha1/" + rel, "sha256": sha256_hex(payload), "size": len(payload)})
    synthetic = bytes((index * 17 + 3) % 251 for index in range(65536))
    members.append(("alpha1/synthetic/pattern.bin", synthetic))
    first = _build_tar(members)
    second = _build_tar(members)
    check(first == second, "tar construction is not deterministic")
    codecs = ["zlib"]
    if zstd_path() is not None:
        codecs.append("zstd")
    summaries = []
    with tempfile.TemporaryDirectory(prefix="nsz-e2e-") as tmp:
        tmp_path = Path(tmp)
        tar_path = tmp_path / "alpha1.tar"
        tar_path.write_bytes(first)
        part_size = 1_000_003
        parts_dir = tmp_path / "parts"
        sums = write_split_parts(tar_path, part_size, parts_dir)
        part_paths = sorted(parts_dir.glob("alpha1.tar.part*"))
        part_blobs = [path.read_bytes() for path in part_paths]
        part_sizes = [len(blob) for blob in part_blobs]

        def fetch(index: int, start: int, end: int) -> bytes:
            return part_blobs[index][start:end + 1]

        via_callback = CallbackSplitStream(part_sizes, fetch)
        echoed = bytearray()
        while True:
            chunk = via_callback.read(100_000)
            if not chunk:
                break
            echoed += chunk
        check(bytes(echoed) == first, "range callback stream is not the original tar")

        for codec in codecs:
            out_dir = tmp_path / codec
            stream = LocalSplitStream(part_paths)
            manifest = repack_stream(
                stream,
                out_dir,
                frame_bytes=250_000,
                shard_uncompressed=700_000,
                codec=codec,
                part_size=part_size,
                max_ram=8_000_000,
            )
            check(manifest["tar_sha256"] == sha256_hex(first), "manifest tar hash")
            check(manifest["sha256sums_parts"] == sums, "manifest SHA256SUMS.parts")
            check(manifest["peak_tracked_bytes"] <= 8_000_000, "peak tracked RAM")
            check(manifest["peak_tracked_bytes"] < RAM_CEILING, "peak under 512 MiB")
            by_name = {item["name"]: item["sha256"] for item in manifest["members"]}
            for record in real_records:
                check(by_name.get(record["name"]) == record["sha256"], "member hash " + record["name"])
            rebuilt = tmp_path / f"rebuilt-{codec}.tar"
            reconstruct(out_dir / "manifest.json", rebuilt)
            check(rebuilt.read_bytes() == first, "reconstructed bytes differ")
            sums_again = write_split_parts(rebuilt, part_size, tmp_path / f"parts-{codec}")
            check(sums_again == sums, "reconstructed SHA256SUMS.parts differ")
            summaries.append({
                "codec": codec,
                "tar_bytes": manifest["tar_size"],
                "frames": len(manifest["frame_sha256"]),
                "shards": len(manifest["shards"]),
                "parts": len(manifest["parts"]),
                "members": len(manifest["members"]),
                "peak_tracked_bytes": manifest["peak_tracked_bytes"],
                "merkle_root": manifest["merkle_root"],
                "tar_sha256": manifest["tar_sha256"],
            })
        # A too-large frame must be rejected before any I/O of consequence.
        try:
            configuration_ok(200 * 1024 * 1024, RAM_CEILING)
            rejected = False
        except RuntimeError:
            rejected = True
        check(rejected, "oversized frame was accepted")
    return {
        "result": "PASS",
        "real_members": real_records,
        "codecs": summaries,
        "synthetic_member": "alpha1/synthetic/pattern.bin",
        "synthetic_bytes": len(synthetic),
        "hold_splines_size": HOLD_SPLINES_SIZE,
        "hold_splines_sha256": HOLD_SPLINES_SHA256,
        "empty_sha256_rejected": True,
        "header_receipt_sha256": HOLD_HEADER_SHA256,
        "header_receipt_bytes": 1536,
    }


def main() -> None:
    report = run_self_test()
    sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
