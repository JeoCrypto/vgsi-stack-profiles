"""Reproduce the two-cell example from the paper using the Python interpreter."""
from pathlib import Path
import runpy

evaluate = runpy.run_path(str(Path(__file__).with_name("compare.py")))["evaluate"]
traces = [(-1, 2, -1), (1, -1), (-1, 1)]
expected = [([7, 0], [7, 0]), ([0, 0], [1, 0]), ([7, 0], [7, 1])]

if __name__ == "__main__":
    print("moves | output from [0,0] | output from [1,1]")
    for moves, target in zip(traces, expected):
        events = [(0, move) for move in moves]
        observed = []
        for marker in (0, 1):
            result = evaluate(events, 7, 0, 1, bytes([marker, marker]))
            if result is None or result[:2] != (0, 1):
                raise RuntimeError(f"Unexpected result for {moves}")
            observed.append(list(result[2]))
        if tuple(observed) != target:
            raise RuntimeError(f"Mismatch for {moves}: {observed}")
        print(moves, *observed, sep=" | ")
