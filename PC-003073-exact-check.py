#!/usr/bin/env python3
"""Exact integer audits for the periodic AKLT tower witness.
No external packages. These finite checks supplement, not replace, the proof.
"""
from itertools import combinations, product
from math import comb
from collections import defaultdict

def coefficient(S, m):
    """Raw coefficient of the spin configuration in the VBS polynomial.
    All normalized-basis factors are common to the tower preimages tested.
    """
    ans = 0
    for initial in range(S + 1):
        t, weight = initial, 1
        for mi in m:
            t -= mi
            if not 0 <= t <= S:
                weight = 0
                break
            weight *= (-1)**t * comb(S, t)
        if t == initial:
            ans += weight
    return ans

def witness_sites(L, k):
    h = L // 2
    if k == 1:
        return [0, 2]
    if k == h:
        return list(range(L))
    seed = {0, 1, h, h + 1}
    pairs = []
    for p in (0, 1):
        seq = [i for i in range(L) if i not in seed and i % 2 == p]
        pairs.extend(zip(seq[::2], seq[1::2]))
    assert len(pairs) >= k - 2
    return sorted(seed | {x for pair in pairs[:k-2] for x in pair})

def amplitude_audit(S, L, k):
    P = witness_sites(L, k)
    total, nonzero = 0, 0
    for flips in combinations(P, k):
        m = [0] * L
        for j in P:
            m[j] = S
        for j in flips:
            m[j] = -S
        value = coefficient(S, m)
        nonzero += bool(value)
        total += (-1)**sum(flips) * value
    assert nonzero == 2
    # The common normalization and k! [(2S)!]^k are omitted.
    expected = 0 if k == L//2 and (L//2) % 2 else 2
    assert abs(total) == expected, (S, L, k, total)

def main():
    nblocks = nsets = ncoeff = ndirect = 0
    for L in range(4, 202, 2):
        h = L // 2
        seed = {0, 1, h, h + 1}
        for j in range(L):
            block = {(j+t) % L for t in range(h)}
            assert len(seed - block) == 2
            nblocks += 1
        for k in range(2, h):
            P = witness_sites(L, k)
            assert len(P) == 2*k and sum(P) % 2 == 0
            assert seed.issubset(P)
            nsets += 1
    for S in range(1, 9):
        for L in range(4, 18, 2):
            for k in range(1, L//2 + 1):
                amplitude_audit(S, L, k)
                ncoeff += 1
    # Independent brute-force expansion of the polynomial bond variables.
    for S, L in [(1,4), (1,6), (1,8), (2,4), (2,6), (3,4)]:
        result = defaultdict(int)
        for t in product(range(S+1), repeat=L):
            m = tuple(t[j-1]-t[j] for j in range(L))
            weight = 1
            for b in t:
                weight *= (-1)**b * comb(S,b)
            result[m] += weight
        for m, value in result.items():
            assert coefficient(S,m) == value
            ndirect += 1
    print(f"Half-chain blocks checked: {nblocks}")
    print(f"Witness sets checked: {nsets}")
    print(f"Exact spin/length/level coefficient checks: {ncoeff}")
    print(f"Independent polynomial expansion checks: {ndirect}")
    print("All exact audits passed.")

if __name__ == "__main__":
    main()
