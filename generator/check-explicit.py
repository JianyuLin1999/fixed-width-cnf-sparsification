#!/usr/bin/env python3
"""Exhaustive small-field checks; choose s independently to exercise the structural lemmas."""
from itertools import combinations, product
from math import comb
from fractions import Fraction
import argparse
import io
import json
from explicit_dimacs import emit, hole

if not __debug__:
    raise RuntimeError("Oracle assertions are required. Run Python without -O or PYTHONOPTIMIZE.")


def check(p, s, k, blocks=0):
    r = k - 1
    cols = range(s)
    Ilist = list(combinations(cols,r))
    seeds = list(product(range(p), repeat=k))
    def value(f,x):
        a=0
        for c in reversed(f):
            a=(a*x+c)%p
        return a
    def rootpoly(I):
        a=[1]
        for x in I:
            a=[((a[j-1] if j else 0)-x*(a[j] if j<len(a) else 0))%p for j in range(len(a)+1)]
        return a
    dirs = [rootpoly(I) for I in Ilist]
    for I,d in zip(Ilist,dirs):
        assert all(value(d,x)==0 for x in I)
    spec = {f:sum(sum(a*b for a,b in zip(f,v))%p==0 for v in dirs)
            for f in seeds if any(f)}
    assert Fraction(max(spec.values()),len(dirs))==Fraction(r,s)
    # Enumerate graph-generated unblocked edges without using the interpolation classifier.
    loc=lambda x,y: x*p+y
    allowed=set()
    for f in seeds:
        if f[-1]<p//2:
            Z=[loc(x,value(f,x)) for x in cols]
            allowed.update(combinations(Z,k))
    actual=0
    for e in combinations(range(p*s),k):
        produced=not hole(e,p)
        assert produced==(e in allowed)
        actual+=not produced
    assert 2*actual>=comb(p*s,k)
    report=dict(p=p,s=s,k=k,polynomials=len(seeds),edges=actual,candidate_edges=comb(p*s,k),
        all_membership_queries_agree=True,nonconstant_characters_checked=len(spec),
        max_nonconstant_eigenvalue=str(Fraction(max(spec.values()),len(dirs))))
    if blocks:
        # Parse the printed bytes independently, including headers, sign, number of
        # copies, variable labels, within-clause order, and the terminating zero.
        out=io.StringIO()
        emit(p,s,k,blocks,out)
        out.seek(0)
        assert out.readline().split()==['p','cnf',str(blocks*s*p),str(blocks*actual)]
        expected={e for e in combinations(range(p*s),k) if e not in allowed}
        seen=[set() for _ in range(blocks)]
        for line in out:
            nums=list(map(int,line.split()))
            assert len(nums)==k+1 and nums[-1]==0
            assert all(a>0 for a in nums[:-1]) and nums[:-1]==sorted(set(nums[:-1]))
            coords=[divmod(a-1,s*p) for a in nums[:-1]]
            j=coords[0][0]
            assert 0<=j<blocks and all(b==j for b,_ in coords)
            row=tuple(a for _,a in coords)
            assert row not in seen[j]
            seen[j].add(row)
        assert all(rows==expected for rows in seen)
        report.update(blocks=blocks,dimacs_variables=blocks*s*p,
                      dimacs_clauses=blocks*actual,dimacs_roundtrip=True)
    return report

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dimacs', action='store_true', help='also verify every printed clause of a two-block DIMACS instance')
    args=parser.parse_args()
    print(json.dumps([check(*params,blocks=2 if args.dimacs else 0)
                      for params in ((11,4,2),(11,5,3),(7,5,4))],indent=2))
