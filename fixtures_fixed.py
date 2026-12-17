"""LIFO arena and independent prefix oracle. Uses only Python's standard library."""
from itertools import product, accumulate
from pathlib import Path
from random import Random
import sys

ALPHABET = [(1,-2),(0,-1),(3,0),(0,1),(1,2)]
CONFIGS = [(0,0,0,0),(1,0,3,255),(3,2,4,9),(4,2,6,127),
           (6,3,20,0),(9,4,20,201),(2,3,8,7)]


def initial(cap, top):
    return bytearray(((i + 1) % 256 if i < top else 0) for i in range(cap))


def arena(es, cap, top, fuel, tag):
    """Fixed length. Pop wipes bytes. No intermediate slices or resizes."""
    if not 0 <= top <= cap:
        return None
    data = initial(cap, top)
    for ticks, change in es:
        end = top + change
        if fuel < ticks or not 0 <= end <= cap:
            return None
        for i in range(top,end):
            data[i] = tag
        for i in range(end,top):
            data[i] = 0
        fuel -= ticks
        top = end
    return fuel, top, bytes(data)


def oracle(es, cap, top, fuel, tag):
    history = list(accumulate((d for _, d in es), initial=top))
    remaining = fuel - sum(t for t, _ in es)
    low, last = min(history), history[-1]
    if remaining < 0 or low < 0 or max(history) > cap:
        return None
    return remaining, last, bytes(initial(low,low)) + bytes([tag])*(last-low) + bytes(cap-last)


def encode(r):
    if r is None:
        return 'X'
    t,x,a = r
    return f"{t}:{x}:" + ','.join(map(str,a))


def main():
    rows = Path(sys.argv[1]).read_text().splitlines() if len(sys.argv)>1 else None
    count = passed = 0
    for n in range(6):
        for es in product(ALPHABET,repeat=n):
            for cfg in CONFIGS:
                result = arena(es,*cfg)
                assert result == oracle(es,*cfg), (es,cfg)
                if rows is not None:
                    assert encode(result) == rows[count], (count,es,cfg,rows[count],result)
                count += 1
                passed += result is not None
    if rows is not None:
        assert len(rows)==count
        print('Lean/Python differential:',count,'matches')
    print('exhaustive:',count,'success:',passed,'rejected:',count-passed)
    rng=Random(1701)
    for i in range(5000):
        cap=rng.randrange(1,1025)
        x=rng.randrange(cap+1)
        pos=x
        es=[]
        for _ in range(rng.randrange(1,40)):
            end=rng.randrange(cap+1)
            es.append((rng.getrandbits(80),end-pos))
            pos=end
        fuel=sum(t for t,_ in es)
        if i%3==1:
            fuel-=1
        elif i%3==2:
            es.append((0,2**100 if i%2 else -(2**100)))
        cfg=(cap,x,fuel,rng.randrange(256))
        assert arena(es,*cfg)==oracle(es,*cfg), (i,cfg)
    print('random Python vs oracle: 5000 PASS')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    main()
