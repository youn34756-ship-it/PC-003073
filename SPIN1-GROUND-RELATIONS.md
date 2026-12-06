# Direct spin-one ground-space characterization (Lean-oriented alternative)

This mathematical supplement avoids the full polynomial UFD/Clebsch-Gordan formalization for spin one. It is not yet kernel-checked.

Let L>=4 be even. Positivity of each bond projector implies that akltParent G=0 forces each bond projector to annihilate G. Indeed, its quadratic form is the sum over outside configurations and the five spin-two components of squared absolute values of the component sums divided by their positive norms squared. Thus the five local relations, with the outside configuration held fixed, are

    g(-,-)=g(+,+)=0,
    g(-,0)=-g(0,-),
    g(+,0)=-g(0,+),
    g(-,+)+2g(0,0)+g(+,-)=0.

For P(w) the set of extremal sites of w, write F(w)=(-1)^(sum_{i in P(w)} i)G(w). An adjacent swap of zero and an extremal sign changes both factors by -1, including across the seam since L is even. Therefore F is invariant under such swaps.

If two distinct successive extremal signs in cyclic order agree, slide one through the intervening zeros until they are adjacent. The first relation makes its amplitude zero. Reversing swaps gives G(w)=0. In particular an odd number >=3 of signs cannot be nonzero. If there is only one extremal sign, replace two adjacent zero sites by either opposite-sign pair. Both resulting three-sign words have a forbidden pair; the last relation then makes the original amplitude zero.

For an alternating two-sign word, slide the signs until they are adjacent at j,j+1. Move the second sign around the other L-2 sites through zeros, move the first sign into the second's original site, then the second sign across the remaining bond into the first's original site. These L sign-zero swaps reverse the two signs on the same occupied pair while preserving F. Hence their original amplitudes are equal. The last relation then gives each amplitude as -G(all-zero). The phase of adjacent sites is -1, so F(w)=G(all-zero), and zero-swaps preserve this on every two-sign alternating word.

For 2k>=4 alternating signs, slide a consecutive opposite pair until adjacent. In the last relation the reversed pair has a forbidden pair with the preceding or following sign, so its amplitude vanishes. Erasing the pair leaves an alternating word w' with 2(k-1) signs. The relation gives G(w)=-2G(w'), and their phase ratio is -1. Therefore F(w)=2F(w'). Induction proves

    G(w)=(-1)^(sum_{i in P(w)} i) 2^(k-1) G(all-zero)

for every alternating word with 2k extremal sites, k>=1. All other non-all-zero configurations have zero amplitude. G!=0 forces G(all-zero)!=0. This gives magnetization zero, uniqueness and the witness amplitudes required by PROOF.md from the exact spin-one local equations. The general spin-S proof remains in PROOF.md.

## Formalization interfaces

1. Extract local bond relations from positivity of the actual parent.
2. Formalize cyclic zero-swap invariance, forbidden strings and deletion induction.
3. Expand raising powers into distinct-site flips; construct even-sum antipodal witnesses.
4. Show commutators preserve the official cyclic block decomposition; use the abstract affine-spectrum witness theorem.
5. Merge exact definitions and completed lemmas into submission/Solution.lean and run comparator.
