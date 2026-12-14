"""Exact Python verification of the certificates. Optionally rerun the searches."""
from pathlib import Path
import subprocess as sp
import sys
import tempfile

# (k, denominator, leading coefficient, additive constant, correction terms, D)
rows = [
    (9, 511, 3072, -93008, {0: -468, 2: 2, 58: 10}, 388),
    (10, 23, 1236, -13378, {108: -5, 110: -5, 119: -6, 120: 973, 121: -1, 175: 9, 176: -5}, 769),
    (11, 37, 1364, 26476, {163: -1, 209: -5, 355: 1629, 357: 3, 358: 15, 359: 3,
                          360: 6, 361: 6, 362: -2, 363: 4, 364: 5, 365: 2, 366: -17,
                          367: -3, 368: -5, 369: 9, 371: -5, 372: -1}, 1500),
    (14, 16383, 7061504, -96234173, {1053: 1, 797: -1, 3271: -1, 3266: -1,
                                   3265: -1, 3260: -1, 3255: 1, 3250: 1, 3245: -1}, 11260),
    (15, 167, 9988, -364404, {583: -1, 3421: 1, 3426: 1, 3427: 1, 3425: -1,
                              6548: -1, 6547: 1, 6543: -1, 6538: 1}, 22208),
    (14, 83, 42268, -102931, {1385: 2}, 11180),
    (11, 37, 1364, 26476, {163: -88, 359: 2, 356: -3, 355: -1,
                          357: -1, 358: -1, 167: -2, 168: 2, 389: -2}, 1475),
    (9, 511, 3072, -93008, {0: -468, 59: 4, 57: -1}, 388),
]


def root(k, d, a, r, changes):
    b = 2**k
    length = (b+3)//5
    start, rem = divmod(a*b**(length-1)+r, d)
    if rem:
        raise ValueError("nonintegral seed")
    return start + d*d*sum(t*b**i for i, t in changes)


def exact(k, n):
    b = 2**k
    if not 0 < n < b**((b-2)//5+1):
        raise ValueError("root out of range")
    labels = set()
    lengths = []
    for x in [n**2, n**3]:
        width = 0
        while x:
            x, digit = divmod(x, b)
            labels.add(digit)
            width += 1
        lengths.append(width)
    if sum(lengths) != b:
        raise ValueError("length failure")
    return lengths[0], lengths[1], len(labels)


def verify():
    print("row k lengths D surplus")
    for i, (k, d, a, r, terms, target) in enumerate(rows):
        n = root(k, d, a, r, terms.items())
        s, c, count = exact(k, n)
        print(i, k, s, c, count, count - 3*2**(k-2), flush=True)
        if count != target or (k <= 10 and 4*count < 3*2**k):
            raise ValueError("failed row")


def replay():
    source = Path(__file__).resolve().with_name("search.cpp")
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "search"
        sp.run(["g++", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-O3",
                "-march=native", source, "-o", exe, "-lgmpxx", "-lgmp"], check=True)
        for i, (k, d, a, r, terms, target) in enumerate(rows[:-1]):
            out = sp.check_output([exe, str(i)], text=True)
            for line in out.splitlines():
                exponent, result, *path = line.split()
                edits = [tuple(map(int, term.split(":"))) for term in path]
                n = root(k, d, a, r, edits)
                if int(exponent) != k or exact(k, n)[2] != int(result):
                    raise ValueError(f"bad intermediate result {line}")
            if int(result) != target or n != root(k, d, a, r, terms.items()):
                raise ValueError(f"search output differs for row {i}")
            print("replayed", i, out.splitlines()[-1], flush=True)


if __name__ == "__main__":
    verify()
    if sys.argv[1:] == ["--search"]:
        replay()
