# Exact half-chain locality threshold for AKLT scar spectra

Research note for Physics Commons PC-3073 (PC-003073). Analytic proof, not yet Lean-verified. The registered spin-1 theorem is a consequence of Theorem 1 below. The extensions are analytical results, not registered checker targets.

## 1. Main result

Let S be any positive integer and L >= 4 be even. The periodic spin-S AKLT parent is the sum over bonds of the projectors onto pair total spins J=S+1,...,2S. Let G be a nonzero vector in its kernel, and define
\[
Q=\sum_{j=0}^{L-1}(-1)^j(S_j^+)^{2S},\qquad \psi_n=Q^nG.
\]
Suppose a Hermitian H is a sum of operators supported on cyclic intervals of at most r sites and every nonzero \(\psi_n\) is an eigenvector of H, of energy \(E_n\).

**Theorem 1.** If \(r\le L/2\), then every nonzero tower state has
\[
E_n=E_0+n(E_1-E_0).
\]
For every such L and S there is a Hamiltonian of range \(L/2+1\) with nonlinear tower energies. Hence the minimum possible range of a non-affine scar spectrum (counted as the number of sites in a contiguous interval) is exactly \(L/2+1\).

## 2. AKLT ground state and a coefficient selection rule

Represent spin S at site j by homogeneous polynomials of degree 2S in \(x_j,y_j\), using the orthonormal monomial basis
\[
|m\rangle\longleftrightarrow
\frac{x_j^{S+m}y_j^{S-m}}{\sqrt{(S+m)!(S-m)!}},\qquad -S\le m\le S.
\]
The spin raising operator corresponds to \(x_j\partial_{y_j}\). Put
\[
D_j=x_jy_{j+1}-y_jx_{j+1}
\]
with periodic indices. Multiplication by \(D_j^S\) is an injective SU(2)-equivariant map from degree-S polynomials on each of the two sites to degree-2S polynomials. By Clebsch–Gordan, its image has exactly total spin J=0,...,S, each once; it is precisely the kernel of the forbidden high-spin projector on that bond. For a many-site polynomial the same divisibility condition applies coefficientwise in the other variables.

All projectors are positive. Thus any ground state in the kernel of their sum is divisible by every \(D_j^S\). The determinants are distinct nonassociate irreducibles in the polynomial UFD (each is primitive and linear in \(x_j\) over the remaining variables). Their product therefore divides the ground polynomial. Since this product already has degree 2S at every site, the quotient is constant. Conversely the product belongs to every local kernel. Consequently
\[
G\ \leftrightarrow\ c\prod_{j=0}^{L-1} D_j^S,\qquad c\ne0 .
\]
This proves the requisite ground-space uniqueness, including the spin-1 projectors in the official package. The total magnetization of G is zero.

Expand the product, writing \(t_j\in\{0,\ldots,S\}\) for the exponent of the second monomial in \(D_j^S\). A bond choice contributes \((-1)^{t_j}\binom S{t_j}\). The magnetic quantum number at j must satisfy
\[
m_j=t_{j-1}-t_j.
\]
In particular, \(m_j=S\) forces \((t_{j-1},t_j)=(S,0)\); \(m_j=-S\) forces \((0,S)\); \(m_j=0\) forces \(t_{j-1}=t_j\).

**Selection rule.** A cyclic configuration containing two \(+S\) values with only zeros between them along an arc has zero ground-state amplitude, regardless of the other sites. The first \(+S\) forces the intervening bond values to 0, whereas the second needs the incoming value S. The same holds with \(-S\).

For a configuration with nonzero entries only in \(\{S,-S\}\), and at least one such entry, the coefficient is nonzero if and only if the nonzero entries alternate in cyclic order. In that case all \(t_j\) are fixed at 0 or S and the raw polynomial coefficient is \(\pm c\). Inverting all signs replaces \(t_j\) by \(S-t_j\). Since L is even the sign ratio is \((-1)^{SL-2\sum_jt_j}=1\); the orthonormal-basis normalization factors also agree. Thus the two alternating configurations on the same set of extremal sites have equal nonzero physical amplitudes.

## 3. Exact tower witnesses and the top-level exception

Let \(P\) be a set of \(2k\) sites and \(w_P\) the configuration that is \(+S\) on P and zero elsewhere. Because \((S^+)^{2S}=(2S)!|S\rangle\langle-S|\), its amplitude in \(\psi_k\) comes from flipping exactly k distinct sites in P from \(-S\) to \(+S\), with common factor \(k![(2S)!]^k\). By the selection rule, exactly two input configurations can have nonzero ground amplitudes: the alternating sign assignments on P. Their ground amplitudes are equal and their staggered raising phases differ by the factor \((-1)^{\sum_{j\in P}j}\). Hence
\[
\sum_{j\in P}j\ \mathrm{even}\quad\Longrightarrow\quad
\langle w_P|\psi_k\rangle\ne0.
\]

Write \(h=L/2\). For \(k=1\) take \(P=\{0,2\}\). For \(2\le k<h\), require
\[
P\supseteq P_0=\{0,1,h,h+1\}.
\]
The four sites have even index sum and occupy two antipodal pairs. The remaining sites comprise \(h-2\) even and \(h-2\) odd indices. They contain \(2\lfloor(h-2)/2\rfloor\ge h-3\) disjoint same-parity pairs, enough to select \(k-2\) pairs. This gives \(|P|=2k\) with even sum. For \(k=h\) take the entire chain. Its sum is \(h(2h-1)\), even iff h is even. Since \(\psi_h\) has maximal magnetization SL, the all-up configuration is the only possible basis component. Thus \(\psi_h\ne0\) iff h is even, and \(\psi_k=0\) for k>h by magnetization. All levels \(0\le k<h\) are nonzero. In particular levels 0,1,2 exist for every even L>=4.

## 4. Locality forces vanishing finite differences

Let \(C_0=H\), \(C_{k+1}=[C_k,Q]\). Binomial expansion gives
\[
C_kG=\sum_{j=0}^k(-1)^{k-j}\binom{k}{j}Q^{k-j}H Q^jG
     =d_k\psi_k,\qquad
d_k=\sum_{j=0}^k(-1)^{k-j}\binom{k}{j}E_j.
\]
The eigenvalue equation is trivially valid when a tower vector vanishes. Every individual commutator with Q preserves the original support of each term: only on-site raises in that support can contribute. Thus all \(C_k\) are sums of terms on the original intervals.

For any nonzero level k>=2 choose the witness from Section 3. A cyclic interval of length at most h contains at most one vertex from each of the two antipodal pairs in \(P_0\). Its complement is a contiguous arc containing at least two marked sites. Along that arc the witness consists only of \(+S\) and zeros. Two successive marked sites in this arc therefore exhibit the forbidden string. Every input configuration that can contribute to the matrix element of an operator on the interval agrees with the witness off that interval. Its ground amplitude is consequently zero.

It follows term by term that \(\langle w_P|C_kG\rangle=0\). The witness amplitude in \(\psi_k\) is nonzero; hence \(d_k=0\) at every nonzero level k>=2. The nonzero levels form an initial interval, also because \(Q^kG=0\) implies \(Q^{k+1}G=0\). Newton binomial inversion gives
\[
E_n=\sum_{k=0}^n\binom nk d_k=E_0+n(E_1-E_0).
\]
No Hermiticity was needed for the algebraic implication; Hermiticity ensures real energies.

For the official spin-1 statement, choose \(L_0=\max(4,2r)\), including r=0. The polynomial proof of uniqueness applies to any nonzero G annihilated by the original parent. The proof uses precisely the official raising matrix and its cyclic-block support condition. This establishes the analytic content of `periodicAkltScarEqualSpacing` without weakening its assumptions or conclusion.

## 5. Sharpness

Let \(M=\sum_j S_j^z\) and \(H_*=(M/(2S))^2\). Since \(M\psi_n=2Sn\psi_n\), its tower energies are \(n^2\), non-affine because 0,1,2 are nonzero levels. Expanding \(M^2\) gives on-site and two-site terms. Every pair of sites on the even ring lies in an interval of at most h+1 sites. Thus \(H_*\) has a decomposition of range h+1, while Theorem 1 rules out every decomposition of range h or smaller. This proves the exact minimum.

## 6. Universal dynamics and entanglement

Let \(\mathcal K=\mathrm{span}\{\psi_n\ne0\}\) and \(\Delta=E_1-E_0\). On this invariant subspace,
\[
H|_{\mathcal K}=(E_0I+\Delta M/(2S))|_{\mathcal K}.
\]
Therefore for any initial state supported on the tower, the evolution equals (on vectors, up to the scalar phase)
\[
e^{-itE_0}\bigotimes_j e^{-it\Delta S_j^z/(2S)}.
\]
Every bipartition reduced density matrix changes only by conjugation with a product unitary on that subsystem; its full spectrum is constant. Thus all Rényi and von Neumann entropies and all bipartite local-unitary-invariant entanglement measures are frozen. Any initial density operator supported on the tower obeys the corresponding product-unitary conjugation. If \(\Delta\ne0\), the pure-state ray and all density matrices recur at \(2\pi/|\Delta|\); if \(\Delta=0\), the state is stationary. These are implications of the established rigidity; the general equal-spacing-to-freezing mechanism was already discussed in the literature.

## 7. Sparse non-geometric interactions

The proof also applies if there exist two disjoint nearest-neighbor bonds A,B such that no term in the decomposition of H intersects both. For k>=2 replace \(P_0\) by their four vertices; their sum is even because each bond has one even and one odd endpoint, including the wrap bond. Use exactly the same witness construction. Every local commutator term misses one of the bonds entirely, so that the witness has an untouched \(+S,+S\) forbidden pair.

In particular, if every term acts on at most r sites (not necessarily adjacent) and each site is incident to at most D terms, this condition holds whenever \(L>4+4Dr\): fix A and let U be its vertices and the union of all supports intersecting A. Then \(|U|\le2+2Dr\). At most \(2|U|\) bonds intersect U, so there exists a bond B disjoint from U. The same affine law follows. This is an explicit sufficient condition, not a characterization of all possible sparse support families.

## 8. Positive bond-weight VBS deformations

Replace the uniform polynomial by
\[
G_\lambda\ \leftrightarrow\ c\prod_j(x_jy_{j+1}-\lambda_jy_jx_{j+1})^S,\qquad \lambda_j>0.
\]
This is a specified class of weighted VBS states, not a claim about every convention for q-deformed AKLT models. The coefficient constraints and forbidden strings are unchanged. The two alternating preimages of an extremal witness need not have the same magnitude but have the same sign relative to c, since their sign ratio is still \((-1)^{SL}=1\). The factors \(\lambda_j^{t_j}\) are strictly positive. For k<h the witnesses have equal raising phases and cannot cancel. At k=h, the only possible output is all-up, so whenever this top state is nonzero it is itself the witness, regardless of parity. The proof of the exact half-chain threshold and the sparse-support criterion therefore applies to this entire class of weighted states. Their magnetization remains zero, and the quadratic counterexample and the frozen-entanglement conclusion still hold.

## 9. Additional quasilocal result (fixed tower index)

Suppose H still has the exact tower as eigenvectors but is now a sum \(\sum_{j,m}h_{j,m}\) of cyclic-interval terms of width m with \(\|h_{j,m}\|\le J e^{-\mu m}\), uniformly in j,m,L, with S,J,mu fixed. For every fixed k>=2,
\[
|d_k|\le C_{S,k,J,\mu}L^{k+1}e^{-\mu L/2}
\]
for sufficiently large even L. For every fixed n>=2 the deviation from the affine law is therefore bounded by \(C_{S,n,J,\mu}'L^{n+1}e^{-\mu L/2}\). This statement does not address tower indices growing with L or approximate tower eigenvectors.

Proof: normalize G and choose k disjoint bonds whose mutual intervening arcs all grow linearly with L, including the bonds (0,1) and (h,h+1). Let \(P=\prod_\ell P_\ell\) project onto \(+S,+S\) on each of these bonds. Each \(P_\ell G=0\). Any term of \(Q^k\) contributing to \(P Q^kG\) must raise at least one site on each bond, hence exactly one site on every bond. Write \(Q_\ell\) for the sum of the two on-site raises on that bond. Then
\[
P Q^kG=k!\prod_\ell(P_\ell Q_\ell)G.
\]
Its norm is bounded below by a positive constant independent of L at fixed S,k, as follows from the following explicit transfer-matrix argument.

Define matrices indexed by a,b=0,...,S:
\[
(A^m)_{ab}=\sqrt{(S+m)!(S-m)!}\;(-1)^b\binom Sb\,\mathbf1_{a-b=m}.
\]
Their trace-product amplitudes give exactly the unnormalized VBS polynomial in the orthonormal basis. Let \(\mathcal T(X)=\sum_m A^m X A^{m\dagger}\). Products \(A^{i-S}A^S A^{-j}\) are nonzero multiples of the matrix units \(|i\rangle\langle j|\), so the length-three products span all matrices. Consequently \(\mathcal T^3\) sends every nonzero positive semidefinite matrix to a positive definite matrix. The finite-dimensional Perron–Frobenius theorem for primitive positive maps gives a simple leading eigenvalue \(\rho>0\) and strictly positive left and right eigenmatrices \(\ell,R\), normalized by \(\operatorname{tr}(\ell R)=1\), with \(\rho^{-g}\mathcal T^g\to (X\mapsto R\operatorname{tr}(\ell X))\).

The two-site projected raising insertion replaces the bond's two matrices by (up to an overall staggered sign)
\[
B=(2S)!(A^{-S}A^S-A^S A^{-S})\ne0.
\]
The inequality follows since \(A^S\) and \(A^{-S}\) are the two opposite extremal matrix units with nonzero coefficients. If \(\mathcal B(X)=BXB^\dagger\) and \(g_i\) are the intervening arc lengths, the norm squared of the projected tower vector is
\[
(k!)^2\frac{\operatorname{Tr}_{\mathrm{op}}(\mathcal B\mathcal T^{g_1}\cdots\mathcal B\mathcal T^{g_k})}{\operatorname{Tr}_{\mathrm{op}}(\mathcal T^L)}
 \longrightarrow (k!)^2[\rho^{-2}\operatorname{tr}(\ell B R B^\dagger)]^k>0.
\]
Here \(\operatorname{Tr}_{\mathrm{op}}\) is the trace on the finite-dimensional matrix space and \(\sum g_i=L-2k\). This gives the lower bound.

Terms of width m<=h-1 cannot touch both chosen opposite bonds, so their iterated commutators have zero projection P when acting on G. For the remaining terms,
\[
\|C_k(h_{j,m})\|\le [2m(2S)!]^k\|h_{j,m}\|.
\]
Using \(C_k(H)G=d_k\psi_k\), the lower bound on \(\|P\psi_k\|\), and the triangle inequality,
\[
|d_k|\|P\psi_k\|\le LJ[2(2S)!]^k\sum_{m\ge h}m^k e^{-\mu m}
=O(L^{k+1}e^{-\mu L/2}).
\]
Newton inversion yields the stated fixed-n estimate. The primitive-transfer argument is for the uniform AKLT state; no uniform quasilocal estimate for all weighted deformations is claimed.

## 10. Reproducibility and literature

`PC-003073-exact-check.py` contains standard-library integer checks of the geometric witnesses and their raw coefficients. All tests passed: 10,098 half-chain block checks, 4,851 witness constructions, 280 spin/length/level coefficient checks for S=1,...,8 and L=4,...,16, and 1,238 independent polynomial-expansion comparisons. These are checks of the proof ingredients, not replacements for the analytic proof.

Relevant opened sources:
- S. Moudgalya and O. I. Motrunich, *Exhaustive Characterization of Quantum Many-Body Scars Using Commutant Algebras*, Phys. Rev. X 14, 041069 (2024), https://arxiv.org/abs/2209.03377, https://doi.org/10.1103/PhysRevX.14.041069. The AKLT-specific equal-spacing question is in Section V.C.5.
- N. O'Dea, L. Gioia, S. Moudgalya, O. I. Motrunich, *Locality forces equal energy spacing of quantum many-body scar towers*, https://arxiv.org/html/2601.14206v1, especially Sections V.3–V.4; explicitly leaves the correlated AKLT case and quasilocal extension for future work.
- S. Moudgalya, S. Rachel, B. A. Bernevig, N. Regnault, *Exact Excited States of Non-Integrable Models*, Phys. Rev. B 98, 235155 (2018), https://arxiv.org/abs/1708.05021. Integer-spin AKLT towers are known; their universal spacing under arbitrary local Hamiltonians is the question here.
- D. K. Mark, C.-J. Lin, O. I. Motrunich, *Unified structure for exact towers of scar states in the AKLT and other models*, https://arxiv.org/abs/2001.03839.
- K. Omiya, *Any local Hamiltonian with ferromagnetic quantum many-body scars has a generalized Shiraishi-Mori form*, https://arxiv.org/html/2601.11806v2, Section 8 discusses limitations of the fully symmetric-sector hypothesis for AKLT.
- Official supplied task PC-003073, https://openrsi.foundation/openrsi-physics/#commons/p/PC-3073.

Public searches and the official issue search did not reveal a competing solution at the time of this investigation (2026-12-07). This is not a guarantee of priority or journal acceptance. Subsequent verification update: the complete registered spin-one theorem was compiled in Lean and independently accepted by the comparator in GitHub Actions run 47690713257, with only the three permitted standard axioms. The stronger analytic results in this note are not part of that formal target. The note is publicly archived in this repository; official Physics Commons intake and its separate Python-wrapper verdict remain pending.
