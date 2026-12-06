import LocalCore
import AlgebraCore

set_option autoImplicit false
open scoped BigOperators Matrix
open PhysicsCommons.AKLT

noncomputable section
namespace PC3073.Commutator

open PC3073.Local

variable {L : ℕ}

theorem disjoint_entry (S T : Finset (Fin L)) (hd : Disjoint S T)
    (A : Matrix (↥S → Spin) (↥S → Spin) ℂ)
    (B : Matrix (↥T → Spin) (↥T → Spin) ℂ) (u v : Config L) :
    (extendLocal S A * extendLocal T B) u v =
      if ∀ i : Fin L, i ∉ S ∪ T → u i = v i then
        A (restrict S u) (restrict S v) * B (restrict T u) (restrict T v)
      else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases h : ∀ i : Fin L, i ∉ S ∪ T → u i = v i
  · rw [if_pos h]
    let w := patch S u (restrict S v)
    have hS : ∀ i : Fin L, i ∉ S → u i = w i :=
      fun i hi => (patch_out S u _ i hi).symm
    have hT : ∀ i : Fin L, i ∉ T → w i = v i := by
      intro i hi
      by_cases hiS : i ∈ S
      · simp [w, patch, restrict, hiS]
      · rw [show w i = u i from patch_out S u _ i hiS]
        exact h i (by simp [hiS, hi])
    rw [Finset.sum_eq_single w]
    · have hwT : restrict T w = restrict T u := by
        funext i
        have hi : i.val ∉ S := fun his => (Finset.disjoint_left.mp hd) his i.property
        exact patch_out S u _ i.val hi
      rw [extend_apply, extend_apply, if_pos hS, if_pos hT]
      rw [show restrict S w = restrict S v from restrict_patch S u _, hwT]
    · intro z _ hzw
      by_cases hzS : ∀ i : Fin L, i ∉ S → u i = z i
      · have hzT : ¬ ∀ i : Fin L, i ∉ T → z i = v i := by
          intro hzT
          apply hzw
          funext i
          by_cases hiS : i ∈ S
          · have hiT : i ∉ T := fun hit => (Finset.disjoint_left.mp hd) hiS hit
            rw [hzT i hiT]
            simp [w, patch, restrict, hiS]
          · rw [← hzS i hiS, show w i = u i from patch_out S u _ i hiS]
        rw [extend_apply T B z v, if_neg hzT, mul_zero]
      · rw [extend_apply S A u z, if_neg hzS, zero_mul]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hzS : ∀ i : Fin L, i ∉ S → u i = z i
    · have hzT : ¬ ∀ i : Fin L, i ∉ T → z i = v i := by
        intro hzT
        apply h
        intro i hi
        have hiS : i ∉ S := fun hh => hi (Finset.mem_union_left _ hh)
        have hiT : i ∉ T := fun hh => hi (Finset.mem_union_right _ hh)
        exact (hzS i hiS).trans (hzT i hiT)
      rw [extend_apply T B z v, if_neg hzT, mul_zero]
    · rw [extend_apply S A u z, if_neg hzS, zero_mul]

theorem disjoint_commute (S T : Finset (Fin L)) (hd : Disjoint S T)
    (A : Matrix (↥S → Spin) (↥S → Spin) ℂ)
    (B : Matrix (↥T → Spin) (↥T → Spin) ℂ) :
    extendLocal S A * extendLocal T B = extendLocal T B * extendLocal S A := by
  classical
  ext u v
  rw [disjoint_entry S T hd A B u v, disjoint_entry T S hd.symm B A u v,
    Finset.union_comm T S, mul_comm]

def localRaise (j : Fin L) :
    Matrix (↥({j} : Finset (Fin L)) → Spin) (↥({j} : Finset (Fin L)) → Spin) ℂ :=
  fun a b => if a ⟨j, by simp⟩ = 2 ∧ b ⟨j, by simp⟩ = 0 then 2 else 0

theorem squaredRaising_eq (j : Fin L) :
    squaredRaising j = extendLocal {j} (localRaise j) := rfl

def localTower (S : Finset (Fin L)) :
    Matrix (↥S → Spin) (↥S → Spin) ℂ :=
  ∑ i ∈ S.attach, ((-1 : ℂ) ^ i.val.val) •
    widen (show ({i.val} : Finset (Fin L)) ⊆ S from by simpa using i.property) (localRaise i.val)

theorem comm_local_raise (S : Finset (Fin L))
    (A : Matrix (↥S → Spin) (↥S → Spin) ℂ) (j : Fin L) :
    extendLocal S A * squaredRaising j - squaredRaising j * extendLocal S A =
      if h : j ∈ S then
        extendLocal S (A * widen (show ({j} : Finset (Fin L)) ⊆ S from by simpa using h) (localRaise j)
          - widen (show ({j} : Finset (Fin L)) ⊆ S from by simpa using h) (localRaise j) * A)
      else 0 := by
  classical
  by_cases hj : j ∈ S
  · let B := widen (show ({j} : Finset (Fin L)) ⊆ S from by simpa using hj) (localRaise j)
    have he : squaredRaising j = extendLocal S B := by
      rw [squaredRaising_eq, show extendLocal S B = extendLocal {j} (localRaise j) from extend_widen _ _]
    rw [dif_pos hj, he, extend_mul, extend_mul, extend_sub]
  · rw [dif_neg hj, squaredRaising_eq]
    have hd : Disjoint S ({j} : Finset (Fin L)) := by
      rw [Finset.disjoint_singleton_right]
      exact hj
    rw [disjoint_commute S {j} hd A (localRaise j), sub_self]

/-- The commutator with the tower's raising operator preserves a local support. -/
theorem comm_local (S : Finset (Fin L))
    (A : Matrix (↥S → Spin) (↥S → Spin) ℂ) :
    ∃ B : Matrix (↥S → Spin) (↥S → Spin) ℂ,
      extendLocal S A * towerRaising L - towerRaising L * extendLocal S A =
        extendLocal S B := by
  classical
  let B (j : Fin L) : Matrix (↥S → Spin) (↥S → Spin) ℂ :=
    if h : j ∈ S then
      ((-1 : ℂ) ^ j.val) •
        (A * widen (show ({j} : Finset (Fin L)) ⊆ S from by simpa using h) (localRaise j)
          - widen (show ({j} : Finset (Fin L)) ⊆ S from by simpa using h) (localRaise j) * A)
    else 0
  refine ⟨∑ j, B j, ?_⟩
  rw [towerRaising, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, extend_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, comm_local_raise]
  by_cases hj : j ∈ S
  · simp only [B, dif_pos hj, extend_smul]
  · simp only [B, dif_neg hj, smul_zero, extend_zero]

def comm (H Q : Operator L) : Operator L := H * Q - Q * H

theorem range_comm (r : ℕ) (H : Operator L) (hH : IsRangeLocal r H) :
    IsRangeLocal r (comm H (towerRaising L)) := by
  classical
  obtain ⟨A, hA⟩ := hH
  choose B hB using fun j : Fin L => comm_local (cyclicBlock j r) (A j)
  refine ⟨B, ?_⟩
  rw [comm, hA, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => hB j)

def iter (H : Operator L) : ℕ → Operator L
  | 0 => H
  | n + 1 => comm (iter H n) (towerRaising L)

theorem range_iter (r : ℕ) (H : Operator L) (hH : IsRangeLocal r H) (n : ℕ) :
    IsRangeLocal r (iter H n) := by
  induction n with
  | zero => exact hH
  | succ n ih => exact range_comm r (iter H n) ih

def asLinear (A : Operator L) : State L →ₗ[ℂ] State L where
  toFun := A.mulVec
  map_add' := by
    intro u v
    funext a
    change (∑ b, A a b * (u b + v b)) =
      (∑ b, A a b * u b) + ∑ b, A a b * v b
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c u
    funext a
    change (∑ b, A a b * (c * u b)) = c * ∑ b, A a b * u b
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring

@[simp] theorem asLinear_apply (A : Operator L) (u : State L) : asLinear A u = A.mulVec u := rfl

theorem asLinear_mul (A B : Operator L) :
    asLinear (A * B) = (asLinear A).comp (asLinear B) := by
  apply LinearMap.ext
  intro u
  funext a
  change ((A * B).mulVec u) a = (A.mulVec (B.mulVec u)) a
  rw [Matrix.mulVec_mulVec]

theorem asLinear_sub (A B : Operator L) :
    asLinear (A - B) = asLinear A - asLinear B := by
  apply LinearMap.ext
  intro u
  funext a
  change (∑ b, (A a b - B a b) * u b) =
    (∑ b, A a b * u b) - ∑ b, B a b * u b
  simp [sub_mul, Finset.sum_sub_distrib]

theorem asLinear_iter (H : Operator L) (n : ℕ) :
    asLinear (iter H n) = PC3073.Algebra.commIter (asLinear H) (asLinear (towerRaising L)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iter, comm, asLinear_sub, asLinear_mul, asLinear_mul, ih]
      rfl

theorem asLinear_tower (G : State L) (n : ℕ) :
    PC3073.Algebra.tower (asLinear (towerRaising L)) G n = towerState G n := by
  induction n with
  | zero =>
      simp [PC3073.Algebra.tower, towerState]
  | succ n ih =>
      rw [PC3073.Algebra.tower, ih]
      change (towerRaising L).mulVec ((towerRaising L ^ n).mulVec G) =
        (towerRaising L ^ (n + 1)).mulVec G
      rw [Matrix.mulVec_mulVec, pow_succ']

end PC3073.Commutator

#print axioms PC3073.Commutator.disjoint_commute
#print axioms PC3073.Commutator.range_iter
#print axioms PC3073.Commutator.asLinear_iter
#print axioms PC3073.Commutator.asLinear_tower
