"""In-memory fault injection against the adjacent verifier, no file edits."""
from pathlib import Path

SOURCE = Path(__file__).with_name("verify_phi_keystone.py").read_text(encoding="utf-8")
# Each fault must trip its intended gate. Crashes and unrelated errors fail the test.
FAULTS = (
    ("self.b*d, self.a*d", "2*self.b*d, self.a*d", "arithmetic", "unit m1"),
    ("t.m+1 == t+", "t.m+2 == t+", "arithmetic", "metallic digit overflow"),
    ("2, 3, 7, 13, 17, 23", "2, 3, 7, 13, 17, 19", "arithmetic", "prime splitting"),
    ("a, b = b, (a+t.m*b) % q", "a, b = b, (a-t.m*b) % q", "periods", "oriented companion"),
    ("q*index)", "q)", "suborders", "suborder period correction"),
    ("PHI*x+d", "PHI*x-d-1", "expansions", "addition rejected"),
    ("(-1)**n, u[n]*u[n-1]", "(-1)**k, u[n]*u[n-1]", "ladders", "ladder sign"),
    ("if k == 1 else -1", "if k == 2 else -1", "ladders", "error edge"),
    ("1+r/(1+r)", "1+1/r", "ladders", "ladder two-step cell"),
    ("6*int(k == 0)-", "5*int(k == 0)-", "schur", "cleared S10"),
    ("y = (3*root-1)/4", "y = (3*root-1)/2", "schur", "V120 nonintegral covering trace"),
    ("F(2, 15)", "F(1, 7)", "geometry", "sharp degree"),
    ("F(133, 4096)", "F(132, 4096)", "geometry", "sharp degree"),
    ("d = backlog+a-1", "d = backlog+a", "queue", "sign fiber"),
    ("F(i+1, n)-a", "F(i, n)-a", "rotations", "CDF endpoint replay"),
)


def audit():
    for before, after, function, target in FAULTS:
        if SOURCE.count(before) != 1:
            raise ValueError("mutation site changed " + before)
        namespace = {"__name__": "fault_probe"}
        exec(compile(SOURCE.replace(before, after), "<fault>", "exec"), namespace)
        args = (namespace["radices"](),) if function == "rotations" else ()
        try:
            namespace[function](*args)
        except ArithmeticError as exc:
            if str(exc) != target:
                raise
            print("rejected", before, "->", after, "by", target)
        else:
            raise ValueError("survived " + before)
    print("PASS", len(FAULTS))


if __name__ == "__main__":
    audit()
