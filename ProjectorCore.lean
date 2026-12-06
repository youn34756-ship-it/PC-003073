import GroundCore
import LocalCore

set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped BigOperators Matrix
open PhysicsCommons.AKLT

noncomputable section
namespace PC3073.Projector

open PC3073.Local PC3073.Ground

theorem moment_formula (v : Spin × Spin → ℂ) :
    moment 0 v = v (0, 0) ∧
    moment 1 v = v (0, 1) + v (1, 0) ∧
    moment 2 v = v (0, 2) + 2 * v (1, 1) + v (2, 0) ∧
    moment 3 v = v (1, 2) + v (2, 1) ∧
    moment 4 v = v (2, 2) := by
  classical
  simp only [moment, component_real, Fintype.sum_prod_type, Fin.sum_univ_succ]
  norm_num [spinTwoComponent] <;> ring

theorem relations_of_local_parent_zero (v : Spin × Spin → ℂ)
    (h : spinTwoProjector.mulVec v = 0) : BondRelations v := by
  classical
  have h0 := congrFun h (0, 0)
  have h1 := congrFun h (0, 1)
  have h2 := congrFun h (0, 2)
  have h3 := congrFun h (1, 2)
  have h4 := congrFun h (2, 2)
  simp only [spinTwo_mulVec, Pi.zero_apply, Fin.sum_univ_succ] at h0 h1 h2 h3 h4
  norm_num [spinTwoComponent, spinTwoNormSq] at h0 h1 h2 h3 h4
  rcases moment_formula v with ⟨m0,m1,m2,m3,m4⟩
  rw [m0] at h0
  rw [m1] at h1
  rw [m2] at h2
  rw [m3] at h3
  rw [m4] at h4
  exact ⟨h0,h1,h2,h3,h4⟩

theorem component_orthogonality (m n : Fin 5) :
    (∑ a : Spin × Spin, star (spinTwoComponent m a) * spinTwoComponent n a) =
      if m = n then spinTwoNormSq m else 0 := by
  classical
  simp only [component_real]
  fin_cases m <;> fin_cases n <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ,
      spinTwoComponent, spinTwoNormSq]

theorem normSq_ne_zero (m : Fin 5) : spinTwoNormSq m ≠ 0 := by
  intro h
  have hh := normSq_pos m
  rw [h] at hh
  norm_num at hh

theorem projector_hermitian : spinTwoProjectorᴴ = spinTwoProjector := by
  classical
  ext a b
  rcases a with ⟨a₁,a₂⟩
  rcases b with ⟨b₁,b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    norm_num [Matrix.conjTranspose_apply, spinTwoProjector, Fin.sum_univ_succ,
      component_real, spinTwoComponent, spinTwoNormSq, map_ofNat]

theorem projector_idempotent : spinTwoProjector * spinTwoProjector = spinTwoProjector := by
  classical
  ext a b
  change (∑ c, spinTwoProjector a c * spinTwoProjector c b) = _
  calc
    _ = ∑ c : Spin × Spin, ∑ m : Fin 5, ∑ n : Fin 5,
      (spinTwoComponent m a * star (spinTwoComponent m c) / spinTwoNormSq m) *
      (spinTwoComponent n c * star (spinTwoComponent n b) / spinTwoNormSq n) := by
      apply Finset.sum_congr rfl
      intro c _
      unfold spinTwoProjector
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.mul_sum]
    _ = ∑ m : Fin 5, ∑ n : Fin 5,
      (spinTwoComponent m a / spinTwoNormSq m) *
      (star (spinTwoComponent n b) / spinTwoNormSq n) *
      (∑ c : Spin × Spin, star (spinTwoComponent m c) * spinTwoComponent n c) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = spinTwoProjector a b := by
      simp_rw [component_orthogonality]
      unfold spinTwoProjector
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_eq_single m]
      · rw [if_pos rfl]
        field_simp [normSq_ne_zero m]
        <;> ring
      · intro n _ hn
        simp [Ne.symm hn]
      · simp

variable {L : ℕ}

theorem next_ne (j : Fin L) (hL : 2 ≤ L) : advance j 1 ≠ j := by
  intro h
  have hv := congrArg (fun i : Fin L => i.val) h
  change (j.val + 1) % L = j.val at hv
  by_cases hh : j.val + 1 < L
  · rw [Nat.mod_eq_of_lt hh] at hv
    omega
  · have he : j.val + 1 = L := by omega
    rw [he, Nat.mod_self] at hv
    omega

def pairEquiv (j k : Fin L) (h : j ≠ k) :
    (↥({j,k} : Finset (Fin L)) → Spin) ≃ Spin × Spin where
  toFun w := (w ⟨j, by simp⟩, w ⟨k, by simp⟩)
  invFun p i := if i.val = j then p.1 else p.2
  left_inv := by
    intro w
    funext i
    have hi : i.val = j ∨ i.val = k := by
      rcases Finset.mem_insert.mp i.property with hi | hi
      · exact Or.inl hi
      · exact Or.inr (Finset.mem_singleton.mp hi)
    rcases hi with hi | hi
    · have he : i = ⟨j, by simp⟩ := Subtype.ext hi
      subst i
      simp
    · have he : i = ⟨k, by simp⟩ := Subtype.ext hi
      subst i
      simp [Ne.symm h]
  right_inv := by
    intro p
    ext <;> simp [Ne.symm h]

def pairMatrix (j k : Fin L) (h : j ≠ k) :
    Matrix (↥({j,k} : Finset (Fin L)) → Spin) (↥({j,k} : Finset (Fin L)) → Spin) ℂ :=
  fun u v => spinTwoProjector (pairEquiv j k h u) (pairEquiv j k h v)

theorem pairMatrix_hermitian (j k : Fin L) (h : j ≠ k) :
    (pairMatrix j k h)ᴴ = pairMatrix j k h := by
  ext u v
  exact congrFun (congrFun projector_hermitian (pairEquiv j k h u)) (pairEquiv j k h v)

theorem pairMatrix_idempotent (j k : Fin L) (h : j ≠ k) :
    pairMatrix j k h * pairMatrix j k h = pairMatrix j k h := by
  classical
  ext u v
  let e := pairEquiv j k h
  change (∑ w, spinTwoProjector (e u) (e w) * spinTwoProjector (e w) (e v)) =
    spinTwoProjector (e u) (e v)
  rw [Equiv.sum_comp e (fun w => spinTwoProjector (e u) w * spinTwoProjector w (e v))]
  exact congrFun (congrFun projector_idempotent (e u)) (e v)

theorem bond_eq (j : Fin L) (hL : 2 ≤ L) :
    akltBond j = extendLocal {j, advance j 1}
      (pairMatrix j (advance j 1) (Ne.symm (next_ne j hL))) := rfl

theorem bond_hermitian (j : Fin L) (hL : 2 ≤ L) :
    (akltBond j)ᴴ = akltBond j := by
  rw [bond_eq j hL, extend_conjTranspose, pairMatrix_hermitian]

theorem bond_idempotent (j : Fin L) (hL : 2 ≤ L) :
    akltBond j * akltBond j = akltBond j := by
  rw [bond_eq j hL, extend_mul, pairMatrix_idempotent]

/-- Finite-coordinate squared norm of a state. -/
def normSquare (G : State L) : ℝ := ∑ a, Complex.normSq (G a)

theorem normSquare_nonneg (G : State L) : 0 ≤ normSquare G := by
  exact Finset.sum_nonneg (fun a _ => Complex.normSq_nonneg _)

theorem normSquare_eq_zero (G : State L) (h : normSquare G = 0) : G = 0 := by
  classical
  funext a
  have he : Complex.normSq (G a) ≤ normSquare G :=
    Finset.single_le_sum (fun b _ => Complex.normSq_nonneg (G b)) (Finset.mem_univ a)
  rw [h] at he
  have hz := le_antisymm he (Complex.normSq_nonneg _)
  exact Complex.normSq_eq_zero.mp hz

def inner (G F : State L) : ℂ := ∑ a, star (G a) * F a

theorem inner_adjoint (A : Operator L) (G F : State L) :
    inner G (A.mulVec F) = inner ((Aᴴ).mulVec G) F := by
  classical
  unfold inner
  have hstar (S : Finset (Config L)) (f : Config L → ℂ) :
      star (∑ i ∈ S, f i) = ∑ i ∈ S, star (f i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih => simp [Finset.sum_insert ha, star_add, ih]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hstar, star_mul, Matrix.conjTranspose_apply, star_star, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem inner_self_re (G : State L) : (inner G G).re = normSquare G := by
  classical
  unfold inner normSquare
  let S : Finset (Config L) := Finset.univ
  change (∑ a ∈ S, star (G a) * G a).re = ∑ a ∈ S, Complex.normSq (G a)
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      simp only [Finset.sum_insert ha, Complex.add_re, ih]
      congr 1
      simp [Complex.normSq, Complex.mul_re, Complex.star_def] <;> ring

theorem bond_positive (j : Fin L) (hL : 2 ≤ L) (G : State L) :
    (inner G ((akltBond j).mulVec G)).re =
      normSquare ((akltBond j).mulVec G) := by
  have h := inner_adjoint (akltBond j) G ((akltBond j).mulVec G)
  rw [Matrix.mulVec_mulVec, bond_idempotent j hL, bond_hermitian j hL] at h
  rw [h, inner_self_re]

theorem individual_bond_zero (hL : 2 ≤ L) (G : State L)
    (hG : (akltParent L).mulVec G = 0) (j : Fin L) :
    (akltBond j).mulVec G = 0 := by
  classical
  have hsum : (∑ i : Fin L, (akltBond i).mulVec G) = 0 := by
    rw [← hG, akltParent]
    funext a
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
    rw [Finset.sum_comm]
  have hinner : (∑ i : Fin L, inner G ((akltBond i).mulVec G)) = 0 := by
    unfold inner
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    rw [← Finset.mul_sum]
    have ha := congrFun hsum a
    simp only [Finset.sum_apply, Pi.zero_apply] at ha
    rw [ha, mul_zero]
  have hre : (∑ i : Fin L, (inner G ((akltBond i).mulVec G)).re) = 0 := by
    have hRe (S : Finset (Fin L)) :
        (∑ i ∈ S, inner G ((akltBond i).mulVec G)).re =
          ∑ i ∈ S, (inner G ((akltBond i).mulVec G)).re := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih => simp [Finset.sum_insert hi, Complex.add_re, ih]
    rw [← hRe Finset.univ, hinner]
    rfl
  simp_rw [bond_positive _ hL G] at hre
  apply normSquare_eq_zero
  have he : normSquare ((akltBond j).mulVec G) ≤
      ∑ i : Fin L, normSquare ((akltBond i).mulVec G) :=
    Finset.single_le_sum (f := fun i : Fin L => normSquare ((akltBond i).mulVec G))
      (fun i _ => normSquare_nonneg _) (Finset.mem_univ j)
  rw [hre] at he
  exact le_antisymm he (normSquare_nonneg _)

def pairState (j k : Fin L) (h : j ≠ k) (G : State L) (u : Config L) :
    Spin × Spin → ℂ :=
  fun p => G (patch {j,k} u ((pairEquiv j k h).symm p))

/-- The five exact local constraints follow from the official parent kernel. -/
theorem ground_pair_relations (hL : 2 ≤ L) (G : State L)
    (hG : (akltParent L).mulVec G = 0) (j : Fin L) (u : Config L) :
    BondRelations (pairState j (advance j 1) (Ne.symm (next_ne j hL)) G u) := by
  classical
  let k := advance j 1
  let h : j ≠ k := Ne.symm (next_ne j hL)
  let e := pairEquiv j k h
  apply relations_of_local_parent_zero
  funext p
  have hz := congrFun (individual_bond_zero hL G hG j) (patch {j,k} u (e.symm p))
  have hb : akltBond j = extendLocal {j,k} (pairMatrix j k h) := rfl
  rw [hb, extend_mulVec] at hz
  simp only [restrict_patch, Pi.zero_apply] at hz
  change (∑ w, spinTwoProjector (e (e.symm p)) (e w) *
    G (patch {j,k} (patch {j,k} u (e.symm p)) w)) = 0 at hz
  have hpatch (w : ↥({j,k} : Finset (Fin L)) → Spin) :
      patch {j,k} (patch {j,k} u (e.symm p)) w = patch {j,k} u w := by
    funext i
    by_cases hi : i ∈ ({j,k} : Finset (Fin L)) <;> simp [patch, hi]
  simp only [e.apply_symm_apply, hpatch] at hz
  have heq : (∑ w, spinTwoProjector p (e w) * G (patch {j,k} u w)) =
      ∑ v : Spin × Spin, spinTwoProjector p v * G (patch {j,k} u (e.symm v)) := by
    rw [← Equiv.sum_comp e (fun v => spinTwoProjector p v * G (patch {j,k} u (e.symm v)))]
    simp only [e.symm_apply_apply]
  rw [heq] at hz
  exact hz

end PC3073.Projector

#print axioms PC3073.Projector.relations_of_local_parent_zero
#print axioms PC3073.Projector.projector_idempotent
#print axioms PC3073.Projector.bond_idempotent
#print axioms PC3073.Projector.individual_bond_zero
#print axioms PC3073.Projector.ground_pair_relations
