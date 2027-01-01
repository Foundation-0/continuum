# Read one certificate file without the whole archive

This package reads the Navier-Stokes blowup certificate one member at a time. The public archive is a single tar, `alpha1.tar`, of 1,362,896,250,880 bytes (about 1.363 TB), split into seven parts. A laptop with less than 4 GB of RAM and a small download budget can inspect a member. It does not have to store 1.36 TB.

The dataset is [tristanbuckmaster/navier-stokes-certificate](https://huggingface.co/datasets/tristanbuckmaster/navier-stokes-certificate). The host accepts byte ranges and answers with status 206.

## Header budget

Each member starts with a 512-byte tar header. For 80,670 members, those headers are 80,670 times 512 bytes, which is 41,303,040 bytes (41.3 MB), before any extended header. The reader skips file bodies unless you ask for one member.

`count/hold_splines.npz` does not fit in the 12-byte ustar size field, so that field is zero. The pax record in front of it is `19 size=8709620354`. The published SHA-256 is `3e4fa5930dc53be93b52b785d02acfc65f2e943042b602da7d33513dc2c6f60b`. The empty-file SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` is not this member. The tools refuse a zero-byte copy of it.

A live check downloaded 2,048 bytes in total. The hold-splines header range came back as HTTP/2 206 with `Content-Range: bytes 30942720-30944255/195000000000`. Part 00 is 195,000,000,000 bytes. The Python client uses HTTP/1.1 in the standard library and the same byte-range rule; HTTP/2 refers only to the recorded external check. The self-test does not contact the network. It replays that 1,536-byte header.

## Archived census observations (not recomputed)

The original report attributes the counts below to the published `SHA256SUMS` names and to integer arithmetic on the grid `H0 = 40960`. A cell is interior when its far corner satisfies `rho^2 + z^2 <= 165^2`. It is strict exterior when its near corner satisfies `rho^2 + z^2 > 165^2`. A corner on the circle is not strict exterior. No cell corner of this mesh is reported to land on the circle. The underlying census inputs and generator are not included and these counts are not verified by the self-test.

| group | interior | meets the disk | strict exterior |
| --- | ---: | ---: | ---: |
| count/models (2,548 cells) | 1,334 | 32 | 1,182 |
| count/ports (75,799 files) | 75,022 (98.97%) | 210 | 567 (0.75%) |

`count/models` has one file per cell, so it follows the cell split. `count/holds` has 1,334 files, and every one of them sits on an interior cell. `count/ports` is 75,799 of the 80,670 names (93.96%). Of those port files, 75,022 are interior and 567 are strict exterior.

1,155 of the 1,182 strict exterior cells have no port file. The other 27 exterior cells hold all 567 exterior port files. The exterior share of cells is 1,182 / 2,548 (46.39%). That figure is a cell count. It is not the share of port files, and it is not a share of the archive bytes.

## Archived port-stack observation (not recomputed)

The archived report describes a quadtree: 2,548 leaves, 3,397 nodes, at most four children, depth at most 15. Order the children so the heavy child goes first. The reported walk keeps 125 port slots live; the tree inputs and calculation are not shipped. The same tree with every port open at once would hold 75,799 files.

The heaviest cell has 119 port files, and 867 cells have at least one. The slots are a count of open files, not a measured byte total. The files stay addressable by `(level, i, j)`, so a check can fetch the cell it is on.

## Lossless frames

`streaming_repacker.py` writes the original tar as a sequence of compressed frames (`.nsz`). Each frame is a slice of the tar, and the rebuild writes those bytes back unchanged. The self-test checks the SHA-256 of the rebuilt tar. This does not drop exterior cells, and it does not claim that the archive shrinks by the exterior cell share.

## Tail levels

`mech_a_j_relaxation.patch` is intended for commit `04d6f97` of `tristanbuckmaster/navier-stokes`. The patch has not been applied or executed in this checkout. A certificate with one tail level keeps the old checks. With two or more levels, a cell that is not strict exterior must use the highest zone.

On the dyadic grid the test is integer arithmetic. Negative or unordered boxes are refused; off that grid it squares a downward midpoint of each stored coordinate as an exact rational, so a binary64 product cannot call a boundary cell exterior.

## Run

```bash
python3 -I -B ns_cert_stream.py
python3 -I -B streaming_repacker.py
python3 -I -B verify_ns_cert_stream.py
```

Each command is a self-test. New indexes store the raw `header_size_field`; rebuild old PAX indexes or pass `--header-size-field 0` for a known raw-zero explicit-offset entry. `ns_cert_stream.py` also has `build_index`, `query_index`, `extract`, and `probe` for a local part or a remote range. `probe` stops at the byte budget you pass.
