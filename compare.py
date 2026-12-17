"""Recompute the trusted archived corpus and all ordered pairs from primitive events."""
import gzip
from collections import Counter
from itertools import product, accumulate
from pathlib import Path
import runpy
import sys


def shape(xs):
    p = list(accumulate((d for _, d in xs), initial=0))
    return sum(k for k,_ in xs), p[-1], min(p), max(p)


def evaluate(xs, v, fuel, top, data):
    arr = bytearray(data)
    if top > len(arr):
        return None
    writes = 0
    for cost, d in xs:
        end = top+d
        if cost > fuel or not 0 <= end <= len(arr):
            return None
        for i in range(min(top,end), max(top,end)):
            arr[i] = v if d > 0 else 0
            writes += 1
        top = end
        fuel -= cost
    return (fuel,top,bytes(arr),writes)


def replay(src):
    inputs, traces, profiles = set(),set(),set()
    ok = dirty = restored = four = 0
    groups = Counter()
    with gzip.open(src,'rt') as raw,open('in.txt','w') as inp,open('expected.txt','w') as out:
        next(raw)
        for row,line in enumerate(raw,1):
            idx,g,s,T,D,L,U,direct,decode,run = line.rstrip('\n').split('\t')
            assert int(idx)==row
            v,t,x,c,*rest = map(int,s.split())
            data = bytes(rest[:c])
            assert len(data)==c and (len(rest)-c)%2==0 and 0<=v<=255 and min(t,x,c)>=0
            es=tuple(zip(rest[c::2],rest[c+1::2]))
            assert all(k>=0 for k,_ in es)
            p=shape(es)
            assert p==tuple(map(int,(T,D,L,U)))
            inputs.add(s)
            traces.add(es)
            profiles.add(p)
            a=evaluate(es,v,t,x,data)
            groups[g,a is not None]+=1
            if a is None:
                assert direct==decode==run=='X'
            else:
                ok+=1
                fuel,f,buf,w=a
                assert w==sum(abs(d) for _,d in es)
                assert direct==decode==f'{fuel}:{f}'
                assert run==direct+':'+','.join(map(str,buf))
                low,high=x+p[2],x+p[3]
                assert buf==data[:low]+bytes([v])*(f-low)+bytes(high-f)+data[high:]
                assert any(buf[f:])==any(data[high:])
                four+=int(0<low<f<high<c)
                if any(data[x:]):
                    dirty+=1
                    restored+=int(not any(buf[f:]))
            print(s,file=inp)
            print(f'{T},{D},{L},{U}|{direct}|{decode}|{run}',file=out)
    stats=(row,len(inputs),len(traces),len(profiles),ok,dirty,restored,four)
    assert stats==(79386,79364,9186,5543,20556,8926,2800,3007),stats
    print('rows, unique inputs, traces, profiles, successes, dirty, restored, four nonempty:',stats)
    print(sorted(groups.items()))


def probe(xs,ys):
    t,_,lo,hi=shape(xs)
    a=evaluate(xs,7,t,-lo,bytes(hi-lo))
    b=evaluate(ys,7,t,-lo,bytes(hi-lo))
    assert a is not None
    return ''.join('1' if b is not None and a[:i]==b[:i] else '0' for i in (2,3,4))


def pairs():
    alphabet=[(1,-2),(0,-1),(3,0),(0,1),(1,2)]
    seq=[w for n in range(4) for w in product(alphabet,repeat=n)]
    counts=Counter()
    with open('expected-pairs.txt','w') as out:
        for x,y in product(seq,repeat=2):
            a,b=probe(x,y),probe(y,x)
            same=shape(x)==shape(y)
            assert (a[0]==b[0]=='1')==same==(a[1]==b[1]=='1')
            counts[a+b]+=1
            print(a+b,file=out)
    assert sum(counts.values())==24336 and counts['111111']==374 and counts['110110']==24
    print('ordered pairs, projections/full/counted in both directions:',sorted(counts.items()))
    outcomes=Counter()
    with open('expected-mutations.txt','w') as stream:
        for xs in seq:
            _,_,lo,hi=shape(xs)
            for cap in range(1,7):
                data=bytes([42])*cap
                for top in range(cap+1):
                    a=evaluate(xs,7,9,top,data)
                    for j in range(cap):
                        b=evaluate(xs,7,9,top,data[:j]+bytes([99])+data[j+1:])
                        assert (a is None)==(b is None)
                        if a is not None:
                            assert (a==b)==(top+lo<=j<top+hi)
                        k='X' if a is None else 'E' if a==b else 'D'
                        outcomes[k]+=1
                        print(k,file=stream)
    print('one-byte perturbations',sum(outcomes.values()),sorted(outcomes.items()))


def fixtures(path):
    ns=runpy.run_path(path)
    configs=[(n,n,0,9) for n in (255,256,257,510,511,512,1024)]+ns['CONFIGS']
    with open('expected-fixtures.txt','w') as out:
        for cfg in configs:
            print(ns['encode'](ns['arena']([],*cfg)),file=out)
    assert ns['initial'](256,256)[255]==0 and 255%255+1==1


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    root=Path(sys.argv[1])
    replay(root/'observations.tsv.gz')
    pairs()
    fixtures(root/'fixtures_fixed.py')
