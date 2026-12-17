"""Compare one trace-dependent test with three weaker observations."""

from itertools import product
from pathlib import Path
import runpy


oracle = runpy.run_path(str(Path(__file__).resolve().with_name("compare.py")))
shape, evaluate = oracle["shape"], oracle["evaluate"]
TAGS = (0, 1, 7, 255)
ALPHABET = ((1, -2), (0, -1), (3, 0), (0, 1), (1, 2))


def observe(trace, tag, fuel, top, data):
    result = evaluate(trace, tag, fuel, top, data)
    if result is None:
        return None
    remaining, final, buf, _ = result
    first = buf[0] if buf else None
    last = buf[-1] if buf else None
    return remaining, final, first, last


def compare_pair(xs, ys, tag, profile):
    fuel, _, low, high = profile
    cap = high - low
    marker = 2 if tag == 1 else 1
    buf = bytes([marker]) * cap
    a = observe(xs, tag, fuel, -low, buf)
    b = observe(ys, tag, fuel, -low, buf)
    assert a is not None
    both = a == b
    first = b is not None and a[:3] == b[:3]
    last = b is not None and a[:2] == b[:2] and a[3] == b[3]
    zero = observe(xs, tag, fuel, -low, bytes(cap)) == observe(ys, tag, fuel, -low, bytes(cap))
    return both, first, last, zero


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    words = [w for n in range(4) for w in product(ALPHABET, repeat=n)]
    profiles = {w: shape(w) for w in words}
    errors = {tag: [0] * 4 for tag in TAGS}
    rows = matches = 0
    with open("expected-sentinel.txt", "w", encoding="ascii") as output:
        for xs, ys in product(words, repeat=2):
            same = profiles[xs] == profiles[ys]
            for tag in TAGS:
                bits = compare_pair(xs, ys, tag, profiles[xs])
                assert bits[0] == same and (not same or all(bits)), (xs, ys, tag, bits)
                if not same:
                    for column, match in enumerate(bits):
                        errors[tag][column] += int(match)
                rows += 1
                matches += int(same)
                print("".join(str(int(bit)) for bit in bits), file=output)
    assert (len(words), rows, matches) == (156, 97344, 1592)
    assert errors == {tag: [0, 30, 30, 68 if tag == 0 else 34] for tag in TAGS}
    print("sentinel rows, equal profiles:", rows, matches)
    print("false positives by tag [both, first, last, zero-filled]:", errors)


if __name__ == "__main__":
    main()
