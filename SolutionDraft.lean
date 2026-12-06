import Mathlib

set_option autoImplicit false

open scoped BigOperators

noncomputable section

namespace PhysicsCommons.AKLT

/-- Single-site spin labels in order of increasing magnetic quantum number. -/
abbrev Spin := Fin 3
abbrev Config (L : ℕ) := Fin L → Spin
abbrev State (L : ℕ) := Config L → ℂ
abbrev Operator (L : ℕ) := Matrix (Config L) (Config L) ℂ

/-- Move forward by an offset on the periodic chain. -/
def advance {L : ℕ} (j : Fin L) (offset : ℕ) : Fin L :=
  ⟨(j.val + offset) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

def cyclicBlock {L : ℕ} (j : Fin L) (r : ℕ) : Finset (Fin L) :=
  (Finset.range r).image (advance j)

/-- Tensor a matrix on the chosen sites with the identity on their complement. -/
def extendLocal {L : ℕ} (sites : Finset (Fin L))
    (A : Matrix (↥sites → Spin) (↥sites → Spin) ℂ) : Operator L :=
  fun a b =>
    if ∀ j : Fin L, j ∉ sites → a j = b j then
      A (fun j => a j.val) (fun j => b j.val)
    else 0

/-- Independent local terms on cyclic blocks of width at most r. -/
def IsRangeLocal {L : ℕ} (r : ℕ) (H : Operator L) : Prop :=
  ∃ terms : (j : Fin L) → Matrix (↥(cyclicBlock j r) → Spin) (↥(cyclicBlock j r) → Spin) ℂ,
    H = ∑ j : Fin L, extendLocal (cyclicBlock j r) (terms j)

/-- Amplitude of an unnormalized two-spin state of total spin 2.
`m` is the total magnetic quantum number shifted up by two. -/
def spinTwoComponent (m : Fin 5) (a : Spin × Spin) : ℂ :=
  if a.1.val + a.2.val = m.val then
    if a = (1, 1) then 2 else 1
  else 0

def spinTwoNormSq (m : Fin 5) : ℂ :=
  if m = 2 then 6 else if m = 1 ∨ m = 3 then 2 else 1

def spinTwoProjector : Matrix (Spin × Spin) (Spin × Spin) ℂ :=
  fun a b => ∑ m : Fin 5, spinTwoComponent m a * star (spinTwoComponent m b) / spinTwoNormSq m

def akltBond {L : ℕ} (j : Fin L) : Operator L :=
  let k := advance j 1
  extendLocal {j, k} fun a b =>
    let left : ↥({j, k} : Finset (Fin L)) := ⟨j, by simp⟩
    let right : ↥({j, k} : Finset (Fin L)) := ⟨k, by simp⟩
    spinTwoProjector (a left, a right) (b left, b right)

def akltParent (L : ℕ) : Operator L :=
  ∑ j : Fin L, akltBond j

/-- In units where ℏ = 1, the squared spin-1 raising matrix takes |-1⟩ to 2|+1⟩. -/
def squaredRaising {L : ℕ} (j : Fin L) : Operator L :=
  extendLocal {j} fun a b =>
    let site : ↥({j} : Finset (Fin L)) := ⟨j, by simp⟩
    if a site = 2 ∧ b site = 0 then 2 else 0

def towerRaising (L : ℕ) : Operator L :=
  ∑ j : Fin L, ((-1 : ℂ) ^ j.val) • squaredRaising j

def towerState {L : ℕ} (G : State L) (n : ℕ) : State L :=
  (towerRaising L ^ n).mulVec G

end PhysicsCommons.AKLT


set_option maxRecDepth 4096

-- Module AlgebraCore.lean

set_option autoImplicit false
open scoped BigOperators

noncomputable section
namespace PC3073.Algebra

def difference (E : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => E n
  | k + 1, n => difference E k (n + 1) - difference E k n

theorem difference_sub (E F : ℕ → ℝ) (k n : ℕ) :
    difference (fun j => E j - F j) k n = difference E k n - difference F k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      simp only [difference, ih]
      ring

theorem difference_affine_one (a b : ℝ) (n : ℕ) :
    difference (fun j => a + (j : ℝ) * b) 1 n = b := by
  simp only [difference, Nat.cast_add, Nat.cast_one]
  ring

theorem difference_affine_high (a b : ℝ) (k n : ℕ) :
    difference (fun j => a + (j : ℝ) * b) (k + 2) n = 0 := by
  induction k generalizing n with
  | zero =>
      change difference (fun j => a + (j : ℝ) * b) 1 (n + 1) -
        difference (fun j => a + (j : ℝ) * b) 1 n = 0
      rw [difference_affine_one, difference_affine_one, sub_self]
  | succ k ih =>
      have hk : k + 1 + 2 = (k + 2) + 1 := by omega
      change difference (fun j => a + (j : ℝ) * b) (k + 1 + 2) n = 0
      rw [hk, difference, ih (n + 1), ih n, sub_self]

theorem difference_last (E : ℕ → ℝ) (k n : ℕ)
    (h : ∀ j < k, E (n + j) = 0) :
    difference E k n = E (n + k) := by
  induction k generalizing n with
  | zero => simp [difference]
  | succ k ih =>
      have h₁ : ∀ j < k, E ((n + 1) + j) = 0 := by
        intro j hj
        have hh := h (j + 1) (by omega)
        rwa [show n + (j + 1) = n + 1 + j by omega] at hh
      have h₂ : ∀ j < k, E (n + j) = 0 := by
        intro j hj
        exact h j (by omega)
      rw [difference, ih (n + 1) h₁, ih n h₂, h k (by omega), sub_zero]
      congr 1 <;> omega

theorem affine_of_differences (E : ℕ → ℝ) (N : ℕ)
    (h : ∀ k, 2 ≤ k → k ≤ N → difference E k 0 = 0) :
    ∀ n ≤ N, E n = E 0 + (n : ℝ) * (E 1 - E 0) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h₂ : 2 ≤ n
      · let F : ℕ → ℝ := fun j => E j - (E 0 + (j : ℝ) * (E 1 - E 0))
        have hp : ∀ j < n, F (0 + j) = 0 := by
          intro j hj
          have he := ih j hj (le_trans (Nat.le_of_lt hj) hn)
          simp only [Nat.zero_add, F, he, sub_self]
        have hlast := difference_last F n 0 hp
        have hlin := difference_affine_high (E 0) (E 1 - E 0) (n - 2) 0
        rw [show n - 2 + 2 = n by omega] at hlin
        have hz : difference F n 0 = 0 := by
          dsimp only [F]
          rw [difference_sub, h n h₂ hn, hlin, sub_zero]
        rw [hz, Nat.zero_add] at hlast
        change 0 = E n - (E 0 + (n : ℝ) * (E 1 - E 0)) at hlast
        linarith
      · have hsmall : n = 0 ∨ n = 1 := by omega
        rcases hsmall with hsmall | hsmall
        · subst n
          simp
        · subst n
          simp <;> ring

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def tower (Q : V →ₗ[ℂ] V) (G : V) : ℕ → V
  | 0 => G
  | n + 1 => Q (tower Q G n)

def commIter (H Q : V →ₗ[ℂ] V) : ℕ → V →ₗ[ℂ] V
  | 0 => H
  | k + 1 => (commIter H Q k).comp Q - Q.comp (commIter H Q k)

theorem tower_zero_add (Q : V →ₗ[ℂ] V) (G : V) (k j : ℕ)
    (h : tower Q G k = 0) : tower Q G (k + j) = 0 := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
      rw [Nat.add_succ, tower, ih, map_zero]

theorem commIter_action (H Q : V →ₗ[ℂ] V) (G : V) (E : ℕ → ℝ)
    (h : ∀ n, H (tower Q G n) = (E n : ℂ) • tower Q G n)
    (k n : ℕ) :
    commIter H Q k (tower Q G n) = (difference E k n : ℂ) • tower Q G (n + k) := by
  induction k generalizing n with
  | zero => simpa [commIter, difference] using h n
  | succ k ih =>
      simp only [commIter, LinearMap.sub_apply, LinearMap.comp_apply]
      change commIter H Q k (tower Q G (n + 1)) -
        Q (commIter H Q k (tower Q G n)) = _
      rw [ih (n + 1), ih n, map_smul]
      have h₁ : n + 1 + k = n + (k + 1) := by omega
      have h₂ : n + k + 1 = n + (k + 1) := by omega
      rw [h₁]
      change (difference E k (n + 1) : ℂ) • tower Q G (n + (k + 1)) -
        (difference E k n : ℂ) • tower Q G (n + k + 1) = _
      rw [h₂, ← sub_smul]
      simp only [difference, Complex.ofReal_sub]

theorem affine_of_witnesses (H Q : V →ₗ[ℂ] V) (G : V) (E : ℕ → ℝ)
    (h : ∀ n, tower Q G n ≠ 0 → H (tower Q G n) = (E n : ℂ) • tower Q G n)
    (hw : ∀ k, 2 ≤ k → tower Q G k ≠ 0 →
      ∃ f : V →ₗ[ℂ] ℂ, f (commIter H Q k G) = 0 ∧ f (tower Q G k) ≠ 0) :
    ∀ n, tower Q G n ≠ 0 → E n = E 0 + (n : ℝ) * (E 1 - E 0) := by
  have hall : ∀ n, H (tower Q G n) = (E n : ℂ) • tower Q G n := by
    intro n
    by_cases hz : tower Q G n = 0
    · simp [hz]
    · exact h n hz
  have hd : ∀ k, 2 ≤ k → tower Q G k ≠ 0 → difference E k 0 = 0 := by
    intro k hk hn
    obtain ⟨f, hf, hne⟩ := hw k hk hn
    have he := commIter_action H Q G E hall k 0
    simp only [tower, Nat.zero_add] at he
    have hh := congrArg (fun v : V => f v) he
    rw [hf, map_smul] at hh
    have hmul : (difference E k 0 : ℂ) * f (tower Q G k) = 0 := by
      simpa only [smul_eq_mul] using hh.symm
    have hz : (difference E k 0 : ℂ) = 0 := (mul_eq_zero.mp hmul).resolve_right hne
    exact_mod_cast hz
  intro n hn
  apply affine_of_differences E n _ n le_rfl
  intro k hk hkn
  apply hd k hk
  intro hz
  have hh := tower_zero_add Q G k (n - k) hz
  rw [Nat.add_sub_of_le hkn] at hh
  exact hn hh

end PC3073.Algebra

#print axioms PC3073.Algebra.difference_last
#print axioms PC3073.Algebra.affine_of_differences
#print axioms PC3073.Algebra.commIter_action
#print axioms PC3073.Algebra.affine_of_witnesses


-- Module GeometryCore.lean

set_option autoImplicit false
open scoped BigOperators
open PhysicsCommons.AKLT

noncomputable section
namespace PC3073.Geometry

theorem advance_val_cases {L : ℕ} (j : Fin L) (p : ℕ) (hp : p < L) :
    (advance j p).val = j.val + p ∨ (advance j p).val + L = j.val + p := by
  by_cases h : j.val + p < L
  · left
    exact Nat.mod_eq_of_lt h
  · right
    have hle : L ≤ j.val + p := by omega
    have hlt : j.val + p - L < L := by omega
    change (j.val + p) % L + L = j.val + p
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt]
    omega

theorem antipodal_not_both {L r h : ℕ} (hL : L = 2 * h) (hr : r ≤ h)
    (j a b : Fin L) (hab : b.val = a.val + h) :
    ¬ (a ∈ cyclicBlock j r ∧ b ∈ cyclicBlock j r) := by
  classical
  rintro ⟨ha, hb⟩
  obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, hqb⟩ := Finset.mem_image.mp hb
  have hp' := Finset.mem_range.mp hp
  have hq' := Finset.mem_range.mp hq
  have hap := congrArg (fun i : Fin L => i.val) hpa
  have hbq := congrArg (fun i : Fin L => i.val) hqb
  rcases advance_val_cases j p (by omega) with h₁ | h₁ <;>
    rcases advance_val_cases j q (by omega) with h₂ | h₂ <;> omega

theorem antipodal_one_outside {L r h : ℕ} (hL : L = 2 * h) (hr : r ≤ h)
    (j a b : Fin L) (hab : b.val = a.val + h) :
    a ∉ cyclicBlock j r ∨ b ∉ cyclicBlock j r := by
  classical
  by_cases ha : a ∈ cyclicBlock j r
  · exact Or.inr (fun hb => antipodal_not_both hL hr j a b hab ⟨ha, hb⟩)
  · exact Or.inl ha

theorem extendLocal_zero_at {L : ℕ} (sites : Finset (Fin L))
    (A : Matrix (↥sites → Spin) (↥sites → Spin) ℂ) (G : State L) (a : Config L)
    (hz : ∀ b : Config L, (∀ j : Fin L, j ∉ sites → a j = b j) → G b = 0) :
    (extendLocal sites A).mulVec G a = 0 := by
  classical
  change (∑ b, extendLocal sites A a b * G b) = 0
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : ∀ j : Fin L, j ∉ sites → a j = b j
  · simp only [extendLocal, if_pos hb, hz b hb, mul_zero]
  · simp only [extendLocal, if_neg hb, zero_mul]

theorem rangeLocal_zero_at {L r : ℕ} (H : Operator L) (hH : IsRangeLocal r H)
    (G : State L) (a : Config L)
    (hz : ∀ j : Fin L, ∀ b : Config L,
      (∀ i : Fin L, i ∉ cyclicBlock j r → a i = b i) → G b = 0) :
    H.mulVec G a = 0 := by
  classical
  obtain ⟨terms, hterms⟩ := hH
  rw [hterms]
  change (∑ b, (∑ j : Fin L, extendLocal (cyclicBlock j r) (terms j)) a b * G b) = 0
  simp only [Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  exact extendLocal_zero_at (cyclicBlock j r) (terms j) G a (hz j)

theorem cutoff_bounds (r L : ℕ) (h : max 4 (2 * r) ≤ L) :
    max 4 r ≤ L ∧ 2 * r ≤ L := by
  have h₁ : 4 ≤ L := le_trans (le_max_left _ _) h
  have h₂ : 2 * r ≤ L := le_trans (le_max_right _ _) h
  exact ⟨max_le h₁ (by omega), h₂⟩

end PC3073.Geometry

#print axioms PC3073.Geometry.antipodal_not_both
#print axioms PC3073.Geometry.rangeLocal_zero_at
#print axioms PC3073.Geometry.cutoff_bounds


-- Module GroundCore.lean

set_option autoImplicit false
open scoped BigOperators
open PhysicsCommons.AKLT

noncomputable section
namespace PC3073.Ground

def moment (m : Fin 5) (v : Spin × Spin → ℂ) : ℂ :=
  ∑ b, star (spinTwoComponent m b) * v b

theorem spinTwo_mulVec (v : Spin × Spin → ℂ) (a : Spin × Spin) :
    spinTwoProjector.mulVec v a =
      ∑ m : Fin 5, (spinTwoComponent m a / spinTwoNormSq m) * moment m v := by
  classical
  change (∑ b, (∑ m : Fin 5, spinTwoComponent m a * star (spinTwoComponent m b) /
    spinTwoNormSq m) * v b) = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  unfold moment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem normSq_pos (m : Fin 5) : 0 < (spinTwoNormSq m).re := by
  fin_cases m <;> norm_num [spinTwoNormSq]

theorem component_real (m : Fin 5) (a : Spin × Spin) :
    star (spinTwoComponent m a) = spinTwoComponent m a := by
  classical
  unfold spinTwoComponent
  split_ifs <;> simp

def BondRelations (v : Spin × Spin → ℂ) : Prop :=
  v (0, 0) = 0 ∧
  v (0, 1) + v (1, 0) = 0 ∧
  v (0, 2) + 2 * v (1, 1) + v (2, 0) = 0 ∧
  v (1, 2) + v (2, 1) = 0 ∧
  v (2, 2) = 0

theorem moment_zero_of_relation (v : Spin × Spin → ℂ) (h : BondRelations v) :
    ∀ m : Fin 5, moment m v = 0 := by
  classical
  rcases h with ⟨h₀, h₁, h₂, h₃, h₄⟩
  intro m
  fin_cases m <;>
    simp [moment, Fintype.sum_prod_type, Fin.sum_univ_succ,
      spinTwoComponent, map_ofNat] <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃ | exact h₄ | linear_combination h₀ | linear_combination h₁ | linear_combination h₂ | linear_combination h₃ | linear_combination h₄

theorem local_parent_zero_of_relations (v : Spin × Spin → ℂ) (h : BondRelations v) :
    spinTwoProjector.mulVec v = 0 := by
  classical
  funext a
  rw [spinTwo_mulVec]
  simp only [moment_zero_of_relation v h, mul_zero, Finset.sum_const_zero, Pi.zero_apply]

end PC3073.Ground

#print axioms PC3073.Ground.spinTwo_mulVec
#print axioms PC3073.Ground.normSq_pos
#print axioms PC3073.Ground.local_parent_zero_of_relations


-- Module LocalCore.lean

set_option autoImplicit false
open scoped BigOperators Matrix
open PhysicsCommons.AKLT

noncomputable section
namespace PC3073.Local

variable {L : ℕ}

def restrict (S : Finset (Fin L)) (u : Config L) : ↥S → Spin :=
  fun i => u i.val

def patch (S : Finset (Fin L)) (u : Config L) (w : ↥S → Spin) : Config L :=
  fun i => if h : i ∈ S then w ⟨i, h⟩ else u i

@[simp] theorem restrict_patch (S : Finset (Fin L)) (u : Config L)
    (w : ↥S → Spin) : restrict S (patch S u w) = w := by
  funext i
  simp [restrict, patch, i.property]

theorem patch_out (S : Finset (Fin L)) (u : Config L) (w : ↥S → Spin)
    (i : Fin L) (hi : i ∉ S) : patch S u w i = u i := by
  simp [patch, hi]

theorem patch_recover (S : Finset (Fin L)) (u v : Config L)
    (h : ∀ i : Fin L, i ∉ S → u i = v i) :
    patch S u (restrict S v) = v := by
  funext i
  by_cases hi : i ∈ S
  · simp [patch, restrict, hi]
  · rw [patch_out S u _ i hi, h i hi]

theorem patch_injective (S : Finset (Fin L)) (u : Config L) :
    Function.Injective (patch S u) := by
  intro w v h
  have hh := congrArg (restrict S) h
  simpa using hh

theorem sum_patch (S : Finset (Fin L)) (u : Config L) (f : Config L → ℂ) :
    (∑ w : ↥S → Spin, f (patch S u w)) =
      ∑ v ∈ Finset.univ.filter (fun v : Config L => ∀ i : Fin L, i ∉ S → u i = v i), f v := by
  classical
  refine Finset.sum_bij (fun w _ => patch S u w) ?_ ?_ ?_ ?_
  · intro w _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    exact (patch_out S u w i hi).symm
  · intro w _ v _ hh
    exact patch_injective S u hh
  · intro v hv
    exact ⟨restrict S v, Finset.mem_univ _, patch_recover S u v (Finset.mem_filter.mp hv).2⟩
  · intros
    rfl

theorem extend_apply (S : Finset (Fin L))
    (A : Matrix (↥S → Spin) (↥S → Spin) ℂ) (u v : Config L) :
    extendLocal S A u v =
      if ∀ i : Fin L, i ∉ S → u i = v i then A (restrict S u) (restrict S v) else 0 := rfl

theorem extend_zero (S : Finset (Fin L)) :
    extendLocal S 0 = 0 := by
  classical
  ext u v
  rw [extend_apply]
  split_ifs <;> rfl

theorem extend_add (S : Finset (Fin L))
    (A B : Matrix (↥S → Spin) (↥S → Spin) ℂ) :
    extendLocal S (A + B) = extendLocal S A + extendLocal S B := by
  classical
  ext u v
  simp only [Matrix.add_apply, extend_apply]
  split_ifs <;> simp_all

theorem extend_sub (S : Finset (Fin L))
    (A B : Matrix (↥S → Spin) (↥S → Spin) ℂ) :
    extendLocal S (A - B) = extendLocal S A - extendLocal S B := by
  classical
  ext u v
  simp only [Matrix.sub_apply, extend_apply]
  split_ifs <;> simp_all

theorem extend_smul (S : Finset (Fin L)) (c : ℂ)
    (A : Matrix (↥S → Spin) (↥S → Spin) ℂ) :
    extendLocal S (c • A) = c • extendLocal S A := by
  classical
  ext u v
  simp only [Matrix.smul_apply, extend_apply]
  split_ifs <;> simp_all

theorem extend_sum {T : Type*} (F : Finset T) (S : Finset (Fin L))
    (A : T → Matrix (↥S → Spin) (↥S → Spin) ℂ) :
    extendLocal S (∑ t ∈ F, A t) = ∑ t ∈ F, extendLocal S (A t) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [extend_zero]
  | @insert a F ha ih =>
      simp only [Finset.sum_insert ha, extend_add, ih]

theorem extend_mul (S : Finset (Fin L))
    (A B : Matrix (↥S → Spin) (↥S → Spin) ℂ) :
    extendLocal S A * extendLocal S B = extendLocal S (A * B) := by
  classical
  ext u v
  rw [Matrix.mul_apply, extend_apply]
  by_cases h : ∀ i : Fin L, i ∉ S → u i = v i
  · rw [if_pos h]
    let f : Config L → ℂ := fun w => A (restrict S u) (restrict S w) *
      B (restrict S w) (restrict S v)
    calc
      (∑ w, extendLocal S A u w * extendLocal S B w v) =
          ∑ w ∈ Finset.univ.filter (fun w : Config L => ∀ i : Fin L, i ∉ S → u i = w i), f w := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : ∀ i : Fin L, i ∉ S → u i = w i
        · have hv : ∀ i : Fin L, i ∉ S → w i = v i := fun i hi => (hw i hi).symm.trans (h i hi)
          rw [extend_apply, extend_apply, if_pos hw, if_pos hv, if_pos hw]
        · rw [extend_apply, if_neg hw, zero_mul, if_neg hw]
      _ = ∑ x : ↥S → Spin, f (patch S u x) := (sum_patch S u f).symm
      _ = _ := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro x _
        simp only [f, restrict_patch]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : ∀ i : Fin L, i ∉ S → u i = w i
    · have hv : ¬ ∀ i : Fin L, i ∉ S → w i = v i := fun hv => h (fun i hi => (hw i hi).trans (hv i hi))
      rw [extend_apply S B w v, if_neg hv, mul_zero]
    · rw [extend_apply, if_neg hw, zero_mul]

/-- A support can be enlarged without changing the global operator. -/
def widen {S T : Finset (Fin L)} (h : S ⊆ T)
    (A : Matrix (↥S → Spin) (↥S → Spin) ℂ) :
    Matrix (↥T → Spin) (↥T → Spin) ℂ :=
  fun u v => if ∀ i : ↥T, i.val ∉ S → u i = v i then
    A (fun i => u ⟨i.val, h i.property⟩) (fun i => v ⟨i.val, h i.property⟩)
  else 0

theorem extend_widen {S T : Finset (Fin L)} (h : S ⊆ T)
    (A : Matrix (↥S → Spin) (↥S → Spin) ℂ) :
    extendLocal T (widen h A) = extendLocal S A := by
  classical
  ext u v
  rw [extend_apply, extend_apply]
  by_cases hs : ∀ i : Fin L, i ∉ S → u i = v i
  · have ht : ∀ i : Fin L, i ∉ T → u i = v i :=
      fun i hi => hs i (fun h' => hi (h h'))
    have ht' : ∀ i : ↥T, i.val ∉ S → restrict T u i = restrict T v i :=
      fun i hi => hs i.val hi
    rw [if_pos hs, if_pos ht]
    unfold widen
    rw [if_pos ht']
    rfl
  · rw [if_neg hs]
    by_cases ht : ∀ i : Fin L, i ∉ T → u i = v i
    · have ht' : ¬ ∀ i : ↥T, i.val ∉ S → restrict T u i = restrict T v i := by
        intro he
        apply hs
        intro i hi
        by_cases hiT : i ∈ T
        · exact he ⟨i, hiT⟩ hi
        · exact ht i hiT
      rw [if_pos ht]
      unfold widen
      rw [if_neg ht']
    · rw [if_neg ht]

theorem extend_mulVec (S : Finset (Fin L))
    (A : Matrix (↥S → Spin) (↥S → Spin) ℂ) (G : State L) (u : Config L) :
    (extendLocal S A).mulVec G u =
      ∑ w : ↥S → Spin, A (restrict S u) w * G (patch S u w) := by
  classical
  let f : Config L → ℂ := fun v => A (restrict S u) (restrict S v) * G v
  change (∑ v, extendLocal S A u v * G v) = _
  calc
    _ = ∑ v ∈ Finset.univ.filter (fun v : Config L => ∀ i : Fin L, i ∉ S → u i = v i), f v := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      rw [extend_apply]
      split_ifs <;> simp [f]
    _ = ∑ w : ↥S → Spin, f (patch S u w) := (sum_patch S u f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      simp only [f, restrict_patch]

theorem extend_conjTranspose (S : Finset (Fin L))
    (A : Matrix (↥S → Spin) (↥S → Spin) ℂ) :
    (extendLocal S A)ᴴ = extendLocal S Aᴴ := by
  classical
  ext u v
  change star (extendLocal S A v u) = extendLocal S Aᴴ u v
  rw [extend_apply, extend_apply]
  by_cases h : ∀ i : Fin L, i ∉ S → u i = v i
  · have h' : ∀ i : Fin L, i ∉ S → v i = u i := fun i hi => (h i hi).symm
    rw [if_pos h, if_pos h']
    rfl
  · have h' : ¬ ∀ i : Fin L, i ∉ S → v i = u i := fun h' => h (fun i hi => (h' i hi).symm)
    rw [if_neg h, if_neg h', star_zero]

end PC3073.Local

#print axioms PC3073.Local.extend_mul
#print axioms PC3073.Local.extend_widen
#print axioms PC3073.Local.extend_mulVec
#print axioms PC3073.Local.extend_conjTranspose


-- Module CommutatorCore.lean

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


-- Module ProjectorCore.lean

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


-- Module WordCore.lean

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
open PhysicsCommons.AKLT

noncomputable section
namespace PC3073.Words

/-- The gauge-transformed local spin-one relations, on finite words.
The seam relations encode the periodic boundary at even length. -/
structure Rules (F : List Spin → ℂ) : Prop where
  swapZero : ∀ (p q : List Spin) (a : Spin),
    F (p ++ 1 :: a :: q) = F (p ++ a :: 1 :: q)
  samePair : ∀ (p q : List Spin) (a : Spin), a ≠ 1 →
    F (p ++ a :: a :: q) = 0
  oppositePair : ∀ (p q : List Spin),
    F (p ++ 0 :: 2 :: q) + F (p ++ 2 :: 0 :: q) =
      2 * F (p ++ 1 :: 1 :: q)
  seamSwap : ∀ (a : Spin) (q : List Spin),
    F (a :: (q ++ [1])) = F (1 :: (q ++ [a]))
  seamSame : ∀ (a : Spin) (q : List Spin), a ≠ 1 →
    F (a :: (q ++ [a])) = 0

def zeros (n : ℕ) : List Spin := List.replicate n 1

def signs : List Spin → List Spin
  | [] => []
  | a :: w => if a = 1 then signs w else a :: signs w

def zcount : List Spin → ℕ
  | [] => 0
  | a :: w => if a = 1 then zcount w + 1 else zcount w

theorem sign_count (w : List Spin) : (signs w).length + zcount w = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      by_cases h : a = 1 <;> simp [signs, zcount, h] <;> omega

theorem signs_extremal (w : List Spin) : ∀ a ∈ signs w, a ≠ 1 := by
  induction w with
  | nil => simp [signs]
  | cons a w ih =>
      by_cases ha : a = 1
      · simpa [signs, ha] using ih
      · intro b hb
        simp only [signs, if_neg ha, List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact ha
        · exact ih b hb

theorem zeros_add (a b : ℕ) : zeros (a + b) = zeros a ++ zeros b := by
  simp only [zeros, List.replicate_add]

theorem zeros_succ (n : ℕ) : zeros (n + 1) = 1 :: zeros n := by
  simp [zeros, List.replicate_succ]

theorem zeros_succ_right (n : ℕ) : zeros (n + 1) = zeros n ++ [1] := by
  rw [zeros_add]
  rfl

variable {F : List Spin → ℂ}

theorem slideZero (R : Rules F) (p w q : List Spin) :
    F (p ++ 1 :: (w ++ q)) = F (p ++ w ++ 1 :: q) := by
  induction w generalizing p with
  | nil => simp
  | cons a w ih =>
      calc
        F (p ++ 1 :: ((a :: w) ++ q)) =
            F (p ++ a :: 1 :: (w ++ q)) := R.swapZero p (w ++ q) a
        _ = F (p ++ (a :: w) ++ 1 :: q) := by
          simpa [List.append_assoc] using ih (p ++ [a])

theorem slideZeros (R : Rules F) (p w q : List Spin) (z : ℕ) :
    F (p ++ zeros z ++ w ++ q) = F (p ++ w ++ zeros z ++ q) := by
  induction z generalizing p with
  | zero => simp [zeros]
  | succ z ih =>
      rw [zeros_succ]
      calc
        F (p ++ (1 :: zeros z) ++ w ++ q) =
            F ((p ++ [1]) ++ w ++ zeros z ++ q) := by
          calc
            F (p ++ (1 :: zeros z) ++ w ++ q) =
                F ((p ++ [1]) ++ zeros z ++ w ++ q) := by
              congr 1
              simp only [List.append_assoc] <;> rfl
            _ = _ := ih (p ++ [1])
        _ = F (p ++ w ++ (1 :: zeros z) ++ q) := by
          simpa [List.append_assoc] using slideZero R p w (zeros z ++ q)

theorem pack (R : Rules F) (p w q : List Spin) :
    F (p ++ w ++ q) = F (p ++ signs w ++ zeros (zcount w) ++ q) := by
  induction w generalizing p with
  | nil => simp [signs, zcount, zeros]
  | cons a w ih =>
      by_cases ha : a = 1
      · subst a
        calc
          F (p ++ (1 :: w) ++ q) = F ((p ++ [1]) ++ signs w ++ zeros (zcount w) ++ q) := by
            calc
              F (p ++ (1 :: w) ++ q) = F ((p ++ [1]) ++ w ++ q) := by
                congr 1
                simp only [List.append_assoc] <;> rfl
              _ = _ := ih (p ++ [1])
          _ = F (p ++ signs w ++ zeros (zcount (1 :: w)) ++ q) := by
            simp only [zcount, if_pos rfl, if_true]
            rw [zeros_succ]
            simpa [List.append_assoc] using slideZero R p (signs w) (zeros (zcount w) ++ q)
          _ = F (p ++ signs (1 :: w) ++ zeros (zcount (1 :: w)) ++ q) := by
            simp [signs]
      · simpa [signs, zcount, ha, List.append_assoc] using ih (p ++ [a])

theorem pack_full (R : Rules F) (w : List Spin) :
    F w = F (signs w ++ zeros (zcount w)) := by
  simpa using pack R [] w []

theorem same_ends (R : Rules F) (a : Spin) (q : List Spin) (z : ℕ) (ha : a ≠ 1) :
    F ((a :: (q ++ [a])) ++ zeros z) = 0 := by
  have hs := slideZeros R (a :: q) [a] [] z
  calc
    F ((a :: (q ++ [a])) ++ zeros z) =
        F (a :: (q ++ zeros z ++ [a])) := by
      simpa [List.append_assoc] using hs.symm
    _ = 0 := by
      simpa [List.append_assoc] using R.seamSame a (q ++ zeros z) ha

theorem rotatePacked (R : Rules F) (a : Spin) (q : List Spin) (z : ℕ) :
    F ((a :: q) ++ zeros (z + 1)) = F ((q ++ [a]) ++ zeros (z + 1)) := by
  rw [zeros_succ_right]
  calc
    F ((a :: q) ++ (zeros z ++ [1])) =
        F (1 :: ((q ++ zeros z) ++ [a])) := by
      simpa [List.append_assoc] using R.seamSwap a (q ++ zeros z)
    _ = F (q ++ zeros z ++ [a] ++ [1]) := by
      simpa [List.append_assoc] using slideZero R [] (q ++ zeros z ++ [a]) []
    _ = F ((q ++ [a]) ++ (zeros z ++ [1])) := by
      simpa [List.append_assoc] using slideZeros R q [a] [1] z

def opp (a : Spin) : Spin := if a = 0 then 2 else 0

theorem extremal_cases (a : Spin) (ha : a ≠ 1) : a = 0 ∨ a = 2 := by
  fin_cases a <;> simp_all

theorem opp_ne_one (a : Spin) : opp a ≠ 1 := by
  fin_cases a <;> decide

theorem opp_ne (a : Spin) (ha : a ≠ 1) : opp a ≠ a := by
  fin_cases a <;> simp_all [opp]

theorem opp_opp (a : Spin) (ha : a ≠ 1) : opp (opp a) = a := by
  fin_cases a <;> simp_all [opp]

theorem eq_opp (a b : Spin) (ha : a ≠ 1) (hb : b ≠ 1) (hne : b ≠ a) :
    b = opp a := by
  rcases extremal_cases a ha with rfl | rfl <;>
    rcases extremal_cases b hb with rfl | rfl <;> simp_all [opp]

def alt : Spin → ℕ → List Spin
  | _, 0 => []
  | a, n + 1 => a :: alt (opp a) n

theorem alt_length (a : Spin) (n : ℕ) : (alt a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [alt, ih]

theorem alt_two (a : Spin) (ha : a ≠ 1) (n : ℕ) :
    alt a (n + 2) = a :: opp a :: alt a n := by
  simp only [alt, opp_opp a ha]

theorem alt_odd_append (a : Spin) (ha : a ≠ 1) (k : ℕ) :
    alt a (2 * k + 1) = alt a (2 * k) ++ [a] := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
        show 2 * (k + 1) = 2 * k + 2 by omega, alt_two a ha, alt_two a ha, ih]
      rfl

theorem alt_of_nonzero (R : Rules F) (p q : List Spin) (a : Spin) (w : List Spin)
    (ha : a ≠ 1) (hw : ∀ b ∈ w, b ≠ 1)
    (h : F (p ++ a :: (w ++ q)) ≠ 0) :
    a :: w = alt a (w.length + 1) := by
  induction w generalizing p a with
  | nil => rfl
  | cons b w ih =>
      have hb : b ≠ 1 := hw b (by simp)
      have hab : b ≠ a := by
        intro he
        subst b
        exact h (R.samePair p (w ++ q) a ha)
      have hop := eq_opp a b ha hb hab
      have ht : b :: w = alt b (w.length + 1) :=
        ih (p ++ [a]) b hb (fun c hc => hw c (by simp [hc])) (by
          simpa [List.append_assoc] using h)
      change a :: b :: w = a :: alt (opp a) (w.length + 1)
      rw [← hop, ← ht]

theorem alt_odd_zero (R : Rules F) (a : Spin) (ha : a ≠ 1) (k z : ℕ) (hk : 0 < k) :
    F (alt a (2 * k + 1) ++ zeros z) = 0 := by
  rw [alt_odd_append a ha]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (j + 1) = 2 * j + 2 by omega, alt_two a ha]
  exact same_ends R a (opp a :: alt a (2*j)) z ha

theorem one_sign_zero (R : Rules F) (a : Spin) (ha : a ≠ 1) (z : ℕ) (hz : 2 ≤ z) :
    F ([a] ++ zeros z) = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, z = t + 2 := ⟨z - 2, by omega⟩
  have h0 : F ([a] ++ 0 :: 2 :: zeros t) = 0 := by
    rcases extremal_cases a ha with rfl | rfl
    · simpa using R.samePair [] (2 :: zeros t) (0 : Spin) (by decide)
    · simpa using same_ends R (2 : Spin) [0] t (by decide)
  have h2 : F ([a] ++ 2 :: 0 :: zeros t) = 0 := by
    rcases extremal_cases a ha with rfl | rfl
    · simpa using same_ends R (0 : Spin) [2] t (by decide)
    · simpa using R.samePair [] (0 :: zeros t) (2 : Spin) (by decide)
  have hp := R.oppositePair [a] (zeros t)
  rw [h0, h2, zero_add] at hp
  have he : F ([a] ++ 1 :: 1 :: zeros t) = 0 := by
    exact (mul_eq_zero.mp hp.symm).resolve_left (by norm_num)
  simpa [zeros_succ] using he

theorem opposite_relation (R : Rules F) (a : Spin) (ha : a ≠ 1) (q : List Spin) :
    F (a :: opp a :: q) + F (opp a :: a :: q) =
      2 * F (1 :: 1 :: q) := by
  rcases extremal_cases a ha with rfl | rfl
  · simpa [opp] using R.oppositePair [] q
  · simpa [opp, add_comm] using R.oppositePair [] q

theorem two_sign_value (R : Rules F) (a : Spin) (ha : a ≠ 1) (z : ℕ) (hz : 0 < z) :
    F ([a, opp a] ++ zeros z) = F (zeros (z + 2)) := by
  obtain ⟨t, rfl⟩ : ∃ t, z = t + 1 := ⟨z - 1, by omega⟩
  have hr : F ([a, opp a] ++ zeros (t + 1)) =
      F ([opp a, a] ++ zeros (t + 1)) := by
    simpa using rotatePacked R a [opp a] t
  have hp := opposite_relation R a ha (zeros (t + 1))
  change F ([a,opp a] ++ zeros (t + 1)) +
      F ([opp a,a] ++ zeros (t + 1)) = 2 * F (1 :: 1 :: zeros (t+1)) at hp
  rw [← hr] at hp
  have hq : F (1 :: 1 :: zeros (t+1)) = F (zeros (t+1+2)) := by simp [zeros_succ]
  rw [hq] at hp
  linear_combination (1/2 : ℂ) * hp

/-- Gauge-transformed amplitudes of alternating extremal words, without
assuming a particular AKLT ground state or a nonzero all-zero amplitude. -/
theorem alt_even_value (R : Rules F) (a : Spin) (ha : a ≠ 1) (k z : ℕ)
    (hL : 4 ≤ 2 * (k + 1) + z) :
    F (alt a (2 * (k + 1)) ++ zeros z) =
      (2 : ℂ)^k * F (zeros (2 * (k + 1) + z)) := by
  induction k generalizing z with
  | zero =>
      have hz : 0 < z := by omega
      have hp := two_sign_value R a ha z hz
      simpa [alt, Nat.add_comm] using hp
  | succ k ih =>
      let n := 2 * (k + 1)
      let t := alt a n
      have ht : t = a :: alt (opp a) (n - 1) := by
        have hn : n = (n - 1) + 1 := by dsimp [n]; omega
        conv_lhs => rw [show t = alt a n from rfl, hn, alt]
      have hrev : F (opp a :: a :: (t ++ zeros z)) = 0 := by
        rw [ht]
        simpa using R.samePair [opp a] (alt (opp a) (n - 1) ++ zeros z) a ha
      have hp := opposite_relation R a ha (t ++ zeros z)
      rw [hrev, add_zero] at hp
      have hs : F (1 :: 1 :: (t ++ zeros z)) = F (t ++ zeros (z + 2)) := by
        have hs := slideZeros R [] t (zeros z) 2
        rw [show z + 2 = 2 + z by omega, zeros_add]
        simpa only [zeros, List.append_assoc, List.nil_append, List.cons_append, List.replicate_succ, List.replicate_zero] using hs
      rw [hs] at hp
      have hsz : 4 ≤ 2 * (k + 1) + (z + 2) := by omega
      have hi := ih (z+2) hsz
      change F (t ++ zeros (z+2)) =
        (2 : ℂ)^k * F (zeros (2*(k+1)+(z+2))) at hi
      rw [hi] at hp
      have hn : 2 * (k + 1 + 1) = n + 2 := by dsimp [n]; omega
      rw [hn, alt_two a ha]
      change F (a :: opp a :: (t ++ zeros z)) = _
      rw [hp, pow_succ]
      rw [show 2*(k+1)+(z+2) = n+2+z by dsimp [n]; omega]
      ring

/-- A nonzero gauge-transformed state has a nonzero all-zero coefficient. -/
theorem all_zero_nonzero (R : Rules F) (w : List Spin)
    (hL : 4 ≤ w.length) (h : F w ≠ 0) :
    F (zeros w.length) ≠ 0 := by
  have hp := pack_full R w
  have hs := sign_count w
  have he := signs_extremal w
  let z := zcount w
  cases hw : signs w with
  | nil =>
      rw [hw] at hp hs
      simp only [List.nil_append, List.length_nil, zero_add] at hp hs
      rwa [← hs, ← hp]
  | cons a t =>
      rw [hw] at hp hs he
      have ha : a ≠ 1 := he a (by simp)
      have ht : ∀ b ∈ t, b ≠ 1 := fun b hb => he b (by simp [hb])
      have hn : F ((a :: t) ++ zeros z) ≠ 0 := by
        rw [← hp]
        exact h
      have halt : a :: t = alt a (t.length + 1) := by
        apply alt_of_nonzero R [] (zeros z) a t ha ht
        simpa using hn
      rw [halt] at hn
      have hlen : t.length + 1 + z = w.length := by simpa [z] using hs
      by_cases heven : Even (t.length + 1)
      · obtain ⟨m, hm⟩ := heven
        have hm' : t.length + 1 = 2 * m := by omega
        obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m-1, by omega⟩
        rw [hk] at hm'
        rw [hm'] at hn hlen
        have hv := alt_even_value R a ha k z (by omega)
        rw [hv, hlen] at hn
        intro hz
        exact hn (by simp [hz])
      · have hodd : ∃ k, t.length + 1 = 2*k + 1 :=
          ⟨t.length / 2, by
            have hn' : ¬ ∃ m, t.length + 1 = m + m := heven
            by_contra! he
            apply hn'
            exact ⟨(t.length+1)/2, by omega⟩⟩
        obtain ⟨k,hk⟩ := hodd
        rw [hk] at hn hlen
        by_cases hpos : 0 < k
        · exact False.elim (hn (alt_odd_zero R a ha k z hpos))
        · have hz : 2 ≤ z := by omega
          have h0 : k = 0 := by omega
          rw [h0] at hn
          exact False.elim (hn (by simpa [alt] using one_sign_zero R a ha z hz))

end PC3073.Words

#print axioms PC3073.Words.pack_full
#print axioms PC3073.Words.alt_of_nonzero
#print axioms PC3073.Words.alt_odd_zero
#print axioms PC3073.Words.alt_even_value
#print axioms PC3073.Words.all_zero_nonzero


-- Module GaugeCore.lean

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
open PhysicsCommons.AKLT
open PC3073.Local PC3073.Projector PC3073.Ground

noncomputable section
namespace PC3073.Gauge

variable {L : ℕ}

def weight (i : Fin L) (a : Spin) : ℂ :=
  if a = 1 then 1 else (-1) ^ i.val

def phase (u : Config L) : ℂ := ∏ i : Fin L, weight i (u i)

theorem weight_ne_zero (i : Fin L) (a : Spin) : weight i a ≠ 0 := by
  classical
  unfold weight
  split_ifs
  · exact one_ne_zero
  · exact pow_ne_zero _ (by norm_num)

theorem phase_ne_zero (u : Config L) : phase u ≠ 0 := by
  classical
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => weight_ne_zero i (u i))

theorem sign_next (j : Fin L) (hL : 2 ≤ L) (hEven : Even L) :
    (-1 : ℂ) ^ (advance j 1).val = -((-1 : ℂ) ^ j.val) := by
  have he : (-1 : ℂ)^L = 1 := by
    obtain ⟨m, hm⟩ := hEven
    rw [hm, ← two_mul, pow_mul]
    norm_num
  rcases PC3073.Geometry.advance_val_cases j 1 (by omega) with h | h
  · rw [h, pow_succ]
    ring
  · have hh : (advance j 1).val = 0 ∧ j.val + 1 = L := by omega
    rw [hh.1, pow_zero]
    have hx : (-1 : ℂ) ^ (j.val + 1) = 1 := by rw [hh.2, he]
    rw [pow_succ] at hx
    linear_combination -hx

theorem sign_square (n : ℕ) : ((-1 : ℂ)^n) * (-1)^n = 1 := by
  rw [← mul_pow]
  norm_num

theorem phase_patch (j k : Fin L) (h : j ≠ k) (u : Config L) (p : Spin × Spin) :
    phase (patch {j,k} u ((pairEquiv j k h).symm p)) =
      (∏ i ∈ (Finset.univ.erase j).erase k, weight i (u i)) *
        weight j p.1 * weight k p.2 := by
  classical
  let v := patch {j,k} u ((pairEquiv j k h).symm p)
  let f (i : Fin L) := weight i (v i)
  have hj : j ∈ (Finset.univ : Finset (Fin L)) := Finset.mem_univ j
  have hk : k ∈ (Finset.univ : Finset (Fin L)).erase j := by simp [Ne.symm h]
  have h1 := Finset.prod_erase_mul (s := (Finset.univ : Finset (Fin L))) f hj
  have h2 := Finset.prod_erase_mul (s := (Finset.univ : Finset (Fin L)).erase j) f hk
  have hjv : v j = p.1 := by simp [v, patch, pairEquiv]
  have hkv : v k = p.2 := by simp [v, patch, pairEquiv, Ne.symm h]
  change (∏ i : Fin L, f i) = _
  rw [← h1, ← h2]
  have houtside :
      (∏ i ∈ (Finset.univ.erase j).erase k, f i) =
        ∏ i ∈ (Finset.univ.erase j).erase k, weight i (u i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hi' : i ∉ ({j,k} : Finset (Fin L)) := by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      simp [hi.1, hi.2]
    simp only [f, v, patch_out _ _ _ _ hi']
  rw [houtside]
  simp only [f, hjv, hkv]
  ring

def dressed (G : State L) : State L := fun u => phase u * G u

theorem dressed_nonzero (G : State L) (h : G ≠ 0) : dressed G ≠ 0 := by
  intro he
  apply h
  funext u
  have hu := congrFun he u
  change phase u * G u = 0 at hu
  exact (mul_eq_zero.mp hu).resolve_left (phase_ne_zero u)

def setPair (u : Config L) (j k : Fin L) (a b : Spin) : Config L :=
  fun i => if i = j then a else if i = k then b else u i

theorem pairState_eq (j k : Fin L) (h : j ≠ k) (G : State L) (u : Config L)
    (a b : Spin) :
    pairState j k h G u (a,b) = G (setPair u j k a b) := by
  unfold pairState
  congr 1
  funext i
  by_cases hi : i = j
  · subst i
    simp [patch, setPair, pairEquiv]
  · by_cases hk : i = k
    · subst i
      simp [patch, setPair, pairEquiv, Ne.symm h]
    · simp [patch, setPair, hi, hk]

structure GaugeRelations (v : Spin × Spin → ℂ) : Prop where
  sameMinus : v (0,0) = 0
  swapMinus : v (0,1) = v (1,0)
  opposite : v (0,2) + v (2,0) = 2 * v (1,1)
  swapPlus : v (2,1) = v (1,2)
  samePlus : v (2,2) = 0

theorem dressed_pair_relations (hL : 2 ≤ L) (hEven : Even L)
    (G : State L) (hG : (akltParent L).mulVec G = 0) (j : Fin L) (u : Config L) :
    GaugeRelations (pairState j (advance j 1) (Ne.symm (next_ne j hL)) (dressed G) u) := by
  classical
  let k := advance j 1
  let h : j ≠ k := Ne.symm (next_ne j hL)
  let v := pairState j k h G u
  let D := pairState j k h (dressed G) u
  let c : ℂ := ∏ i ∈ (Finset.univ.erase j).erase k, weight i (u i)
  have hD (p : Spin × Spin) : D p = c * weight j p.1 * weight k p.2 * v p := by
    unfold D pairState dressed
    rw [phase_patch]
    rfl
  have he : (-1 : ℂ)^k.val = -((-1 : ℂ)^j.val) := sign_next j hL hEven
  have hs := sign_square j.val
  rcases ground_pair_relations hL G hG j u with ⟨h0,h1,h2,h3,h4⟩
  change GaugeRelations D
  constructor
  · rw [hD]
    change v (0,0) = 0 at h0
    rw [h0, mul_zero]
  · rw [hD, hD]
    change v (0,1) + v (1,0) = 0 at h1
    simp [weight, he]
    linear_combination (c * (-1:ℂ)^j.val) * h1
  · rw [hD, hD, hD]
    change v (0,2) + 2 * v (1,1) + v (2,0) = 0 at h2
    simp [weight, he]
    have hh : c * (-1:ℂ)^j.val * (-1:ℂ)^j.val = c := by
      rw [mul_assoc, hs, mul_one]
    rw [hh]
    linear_combination -c * h2
  · rw [hD, hD]
    change v (1,2) + v (2,1) = 0 at h3
    simp [weight, he]
    linear_combination (c * (-1:ℂ)^j.val) * h3
  · rw [hD]
    change v (2,2) = 0 at h4
    rw [h4, mul_zero]

theorem gauge_swap (v : Spin × Spin → ℂ) (R : GaugeRelations v) (a : Spin) :
    v (1,a) = v (a,1) := by
  fin_cases a
  · exact R.swapMinus.symm
  · rfl
  · exact R.swapPlus.symm

theorem gauge_same (v : Spin × Spin → ℂ) (R : GaugeRelations v) (a : Spin)
    (ha : a ≠ 1) : v (a,a) = 0 := by
  rcases PC3073.Words.extremal_cases a ha with rfl | rfl
  · exact R.sameMinus
  · exact R.samePlus

end PC3073.Gauge

#print axioms PC3073.Gauge.phase_patch
#print axioms PC3073.Gauge.dressed_pair_relations


-- Module NilpotentCore.lean

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
open PhysicsCommons.AKLT
open PC3073.Local PC3073.Commutator

noncomputable section
namespace PC3073.Nilpotent

variable {L : ℕ}

def LocalMat (S : Finset (Fin L)) := Matrix (↥S → Spin) (↥S → Spin) ℂ

def mag (S : Finset (Fin L)) (u : ↥S → Spin) : ℤ :=
  ∑ i, ((u i).val : ℤ)

theorem mag_nonneg (S : Finset (Fin L)) (u : ↥S → Spin) : 0 ≤ mag S u := by
  exact Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)

theorem mag_le (S : Finset (Fin L)) (u : ↥S → Spin) : mag S u ≤ 2 * (S.card : ℤ) := by
  unfold mag
  calc
    (∑ i : ↥S, ((u i).val : ℤ)) ≤ ∑ _i : ↥S, (2 : ℤ) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := (u i).isLt
      omega
    _ = _ := by simp [Fintype.card_coe, mul_comm]

def AtLeast (S : Finset (Fin L)) (A : Matrix (↥S → Spin) (↥S → Spin) ℂ) (t : ℤ) : Prop :=
  ∀ u v, mag S u - mag S v < t → A u v = 0

theorem atLeast_base (S : Finset (Fin L)) (A : Matrix (↥S → Spin) (↥S → Spin) ℂ) :
    AtLeast S A (-2 * (S.card : ℤ)) := by
  intro u v h
  have hu := mag_nonneg S u
  have hv := mag_le S v
  omega

theorem atLeast_mul (S : Finset (Fin L)) (A B : Matrix (↥S → Spin) (↥S → Spin) ℂ)
    (s t : ℤ) (ha : AtLeast S A s) (hb : AtLeast S B t) :
    AtLeast S (A * B) (s + t) := by
  classical
  intro u v huv
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro w _
  by_cases h : mag S u - mag S w < s
  · rw [ha u w h, zero_mul]
  · have h' : mag S w - mag S v < t := by omega
    rw [hb w v h', mul_zero]

theorem atLeast_sub (S : Finset (Fin L)) (A B : Matrix (↥S → Spin) (↥S → Spin) ℂ)
    (s : ℤ) (ha : AtLeast S A s) (hb : AtLeast S B s) :
    AtLeast S (A - B) s := by
  intro u v huv
  simp only [Matrix.sub_apply, ha u v huv, hb u v huv, sub_zero]

theorem atLeast_smul (S : Finset (Fin L)) (A : Matrix (↥S → Spin) (↥S → Spin) ℂ)
    (s : ℤ) (a : ℂ) (ha : AtLeast S A s) : AtLeast S (a • A) s := by
  intro u v huv
  simp only [Matrix.smul_apply, ha u v huv, smul_zero]

theorem atLeast_sum {T : Type*} (F : Finset T) (S : Finset (Fin L))
    (A : T → Matrix (↥S → Spin) (↥S → Spin) ℂ) (s : ℤ)
    (h : ∀ i ∈ F, AtLeast S (A i) s) :
    AtLeast S (∑ i ∈ F, A i) s := by
  intro u v huv
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero (fun i hi => h i hi u v huv)

def siteRaise (S : Finset (Fin L)) (j : Fin L) (hj : j ∈ S) :
    Matrix (↥S → Spin) (↥S → Spin) ℂ :=
  widen (show ({j} : Finset (Fin L)) ⊆ S from by simpa using hj) (localRaise j)

theorem siteRaise_atLeast (S : Finset (Fin L)) (j : Fin L) (hj : j ∈ S) :
    AtLeast S (siteRaise S j hj) 2 := by
  classical
  intro u v huv
  by_contra hne
  unfold siteRaise widen at hne
  split_ifs at hne with h
  · unfold localRaise at hne
    split_ifs at hne with h'
    · let i : ↥S := ⟨j, hj⟩
      have hu : u i = 2 := h'.1
      have hv : v i = 0 := h'.2
      have he : mag S u - mag S v = 2 := by
        unfold mag
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [hu, hv]
        · intro k _ hk
          have hk' : k.val ∉ ({j} : Finset (Fin L)) := by
            simp only [Finset.mem_singleton]
            intro he
            exact hk (Subtype.ext he)
          rw [h k hk', sub_self]
        · simp
      omega
    · exact hne rfl
  · exact hne rfl

def localComm (S : Finset (Fin L)) (A : Matrix (↥S → Spin) (↥S → Spin) ℂ) :
    Matrix (↥S → Spin) (↥S → Spin) ℂ :=
  ∑ j : Fin L, if h : j ∈ S then
    ((-1 : ℂ) ^ j.val) • (A * siteRaise S j h - siteRaise S j h * A)
  else 0

theorem localComm_eq (S : Finset (Fin L)) (A : Matrix (↥S → Spin) (↥S → Spin) ℂ) :
    comm (extendLocal S A) (towerRaising L) = extendLocal S (localComm S A) := by
  classical
  unfold PC3073.Commutator.comm
  rw [towerRaising, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, localComm, extend_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, comm_local_raise]
  by_cases hj : j ∈ S
  · simp only [dif_pos hj, extend_smul, siteRaise]
  · simp only [dif_neg hj, smul_zero, extend_zero]

theorem localComm_atLeast (S : Finset (Fin L)) (A : Matrix (↥S → Spin) (↥S → Spin) ℂ)
    (t : ℤ) (h : AtLeast S A t) : AtLeast S (localComm S A) (t + 2) := by
  classical
  unfold localComm
  apply atLeast_sum
  intro j _
  by_cases hj : j ∈ S
  · rw [dif_pos hj]
    apply atLeast_smul
    apply atLeast_sub
    · exact atLeast_mul S A _ t 2 h (siteRaise_atLeast S j hj)
    · simpa only [add_comm 2 t] using atLeast_mul S _ A 2 t (siteRaise_atLeast S j hj) h
  · rw [dif_neg hj]
    intro u v _
    rfl

def localIter (S : Finset (Fin L)) (A : Matrix (↥S → Spin) (↥S → Spin) ℂ) :
    ℕ → Matrix (↥S → Spin) (↥S → Spin) ℂ
  | 0 => A
  | n + 1 => localComm S (localIter S A n)

theorem localIter_atLeast (S : Finset (Fin L)) (A : Matrix (↥S → Spin) (↥S → Spin) ℂ)
    (n : ℕ) : AtLeast S (localIter S A n) (-2 * (S.card : ℤ) + 2 * (n : ℤ)) := by
  induction n with
  | zero => simpa [localIter] using atLeast_base S A
  | succ n ih =>
      change AtLeast S (localComm S (localIter S A n)) _
      have hh := localComm_atLeast S (localIter S A n) _ ih
      convert hh using 1 <;> push_cast <;> ring

theorem localIter_zero (S : Finset (Fin L)) (A : Matrix (↥S → Spin) (↥S → Spin) ℂ)
    (n : ℕ) (h : 2 * S.card < n) : localIter S A n = 0 := by
  ext u v
  have hu := mag_le S u
  have hv := mag_nonneg S v
  have hh : mag S u - mag S v < -2 * (S.card : ℤ) + 2 * (n : ℤ) := by omega
  exact localIter_atLeast S A n u v hh

theorem iter_sum_local (r : ℕ)
    (A : (j : Fin L) → Matrix (↥(cyclicBlock j r) → Spin) (↥(cyclicBlock j r) → Spin) ℂ)
    (n : ℕ) :
    iter (∑ j : Fin L, extendLocal (cyclicBlock j r) (A j)) n =
      ∑ j : Fin L, extendLocal (cyclicBlock j r) (localIter (cyclicBlock j r) (A j) n) := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iter, ih]
      unfold PC3073.Commutator.comm
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      exact localComm_eq (cyclicBlock j r) (localIter (cyclicBlock j r) (A j) n)

theorem high_commutator_zero (r : ℕ) (H : Operator L) (hH : IsRangeLocal r H)
    (n : ℕ) (hn : 2 * r < n) : iter H n = 0 := by
  classical
  obtain ⟨A,hA⟩ := hH
  rw [hA, iter_sum_local]
  apply Finset.sum_eq_zero
  intro j _
  have hs : (cyclicBlock j r).card ≤ r := by
    unfold cyclicBlock
    exact (Finset.card_image_le).trans (by simp)
  rw [localIter_zero _ _ n (by omega), extend_zero]

end PC3073.Nilpotent

#print axioms PC3073.Nilpotent.siteRaise_atLeast
#print axioms PC3073.Nilpotent.localIter_atLeast
#print axioms PC3073.Nilpotent.high_commutator_zero


-- Module PositiveRaiseCore.lean

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
open PhysicsCommons.AKLT
open PC3073.Local PC3073.Commutator

noncomputable section
namespace PC3073.PositiveRaise

variable {L : ℕ}

def EvenSupport (u : Config L) : Prop :=
  ∀ i : Fin L, ¬ Even i.val → u i = 1

def Ray (z x : ℂ) : Prop := ∃ t : ℝ, 0 ≤ t ∧ x = (t : ℂ) * z

theorem ray_zero (z : ℂ) : Ray z 0 := ⟨0, le_rfl, by simp⟩

theorem ray_scale (z x : ℂ) (c : ℝ) (hc : 0 ≤ c) (hx : Ray z x) :
    Ray z ((c : ℂ) * x) := by
  obtain ⟨t,ht,rfl⟩ := hx
  refine ⟨c*t, mul_nonneg hc ht, ?_⟩
  push_cast
  ring

theorem ray_sum {T : Type*} (S : Finset T) (z : ℂ) (f : T → ℂ)
    (h : ∀ i ∈ S, Ray z (f i)) : Ray z (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ray_zero z
  | @insert i S hi ih =>
      obtain ⟨a,ha,hea⟩ := h i (by simp)
      obtain ⟨b,hb,heb⟩ := ih (fun j hj => h j (by simp [hj]))
      refine ⟨a+b, add_nonneg ha hb, ?_⟩
      rw [Finset.sum_insert hi, hea, heb]
      push_cast
      ring

theorem ray_sum_ne_zero {T : Type*} (S : Finset T) (z : ℂ) (f : T → ℂ)
    (hz : z ≠ 0) (h : ∀ i ∈ S, Ray z (f i))
    (j : T) (hj : j ∈ S) (hfj : f j ≠ 0) : (∑ i ∈ S, f i) ≠ 0 := by
  classical
  let t (i : T) : ℝ := if hi : i ∈ S then Classical.choose (h i hi) else 0
  have ht (i : T) (hi : i ∈ S) : 0 ≤ t i ∧ f i = (t i : ℂ) * z := by
    simpa only [t, dif_pos hi] using Classical.choose_spec (h i hi)
  have hp : 0 < t j := by
    have hne : t j ≠ 0 := by
      intro h0
      apply hfj
      rw [(ht j hj).2, h0]
      simp
    exact lt_of_le_of_ne (ht j hj).1 (Ne.symm hne)
  have hsum : 0 < ∑ i ∈ S, t i :=
    lt_of_lt_of_le hp (Finset.single_le_sum (fun i hi => (ht i hi).1) hj)
  have he : (∑ i ∈ S, f i) = ((∑ i ∈ S, t i : ℝ) : ℂ) * z := by
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i hi => (ht i hi).2)
  rw [he]
  apply mul_ne_zero _ hz
  exact_mod_cast (ne_of_gt hsum)

def lower (u : Config L) (j : Fin L) : Config L :=
  Function.update u j 0

theorem lower_even (u : Config L) (hu : EvenSupport u) (j : Fin L) (hj : u j = 2) :
    EvenSupport (lower u j) := by
  intro i hi
  have hne : i ≠ j := by
    intro he
    subst i
    have h := hu j hi
    rw [hj] at h
    exact (by decide : (2 : Spin) ≠ 1) h
  simp [lower, Function.update_of_ne hne, hu i hi]

theorem even_of_plus (u : Config L) (hu : EvenSupport u) (i : Fin L) (hi : u i = 2) :
    Even i.val := by
  by_contra h
  have hh := hu i h
  rw [hi] at hh
  exact (by decide : (2 : Spin) ≠ 1) hh

theorem phase_even (i : Fin L) (h : Even i.val) : (-1 : ℂ)^i.val = 1 := by
  obtain ⟨m,hm⟩ := h
  rw [hm, ← two_mul, pow_mul]
  norm_num

theorem squared_apply (G : State L) (u : Config L) (j : Fin L) :
    (squaredRaising j).mulVec G u =
      if u j = 2 then 2 * G (lower u j) else 0 := by
  classical
  rw [squaredRaising_eq, extend_mulVec]
  let w₀ : ↥({j} : Finset (Fin L)) → Spin := fun _ => 0
  by_cases h : u j = 2
  · rw [if_pos h, Finset.sum_eq_single w₀]
    · have he : patch {j} u w₀ = lower u j := by
        funext i
        by_cases hi : i = j
        · subst i
          simp [patch, w₀, lower]
        · simp [patch, hi, lower, Function.update_of_ne hi]
      simp [localRaise, restrict, w₀, h, he]
    · intro w _ hne
      have hv : w ⟨j, by simp⟩ ≠ 0 := by
        intro hz
        apply hne
        funext i
        have hi : i = ⟨j, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp i.property)
        rw [hi, hz]
      simp [localRaise, restrict, h, hv]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro w _
    simp [localRaise, restrict, h]

theorem tower_succ (G : State L) (n : ℕ) :
    towerState G (n + 1) = (towerRaising L).mulVec (towerState G n) := by
  rw [← asLinear_tower, ← asLinear_tower]
  rfl

theorem tower_apply (G : State L) (n : ℕ) (u : Config L) :
    towerState G (n+1) u =
      ∑ j : Fin L, if u j = 2 then
        (2 * (-1 : ℂ)^j.val) * towerState G n (lower u j) else 0 := by
  classical
  rw [tower_succ, towerRaising]
  let F := towerState G n
  change (∑ v, (∑ j : Fin L, ((-1 : ℂ)^j.val) • squaredRaising j) u v * F v) = _
  simp only [Matrix.sum_apply, Finset.sum_mul, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑ v, ((-1 : ℂ)^j.val * squaredRaising j u v) * F v) =
        (-1 : ℂ)^j.val * (squaredRaising j).mulVec F u := by
      change _ = (-1 : ℂ)^j.val * ∑ v, squaredRaising j u v * F v
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := by
      rw [squared_apply]
      by_cases h : u j = 2 <;> simp [h, F] <;> ring

theorem tower_ray (G : State L) (z : ℂ)
    (hG : ∀ u : Config L, EvenSupport u → Ray z (G u))
    (n : ℕ) (u : Config L) (hu : EvenSupport u) :
    Ray z (towerState G n u) := by
  induction n generalizing u with
  | zero =>
      simpa [towerState] using hG u hu
  | succ n ih =>
      classical
      rw [tower_apply]
      apply ray_sum
      intro j _
      by_cases hj : u j = 2
      · rw [if_pos hj, phase_even j (even_of_plus u hu j hj), mul_one]
        simpa using ray_scale z _ 2 (by norm_num) (ih (lower u j) (lower_even u hu j hj))
      · rw [if_neg hj]
        exact ray_zero z

theorem raise_nonzero_step (G : State L) (z : ℂ) (hz : z ≠ 0)
    (hG : ∀ u : Config L, EvenSupport u → Ray z (G u))
    (n : ℕ) (u : Config L) (hu : EvenSupport u) (j : Fin L) (hj : u j = 2)
    (hn : towerState G n (lower u j) ≠ 0) :
    towerState G (n + 1) u ≠ 0 := by
  classical
  rw [tower_apply]
  refine ray_sum_ne_zero Finset.univ z _ hz (fun i _ => ?_) j (Finset.mem_univ j) ?_
  ·
    by_cases hi : u i = 2
    · rw [if_pos hi, phase_even i (even_of_plus u hu i hi), mul_one]
      simpa using ray_scale z _ 2 (by norm_num)
        (tower_ray G z hG n (lower u i) (lower_even u hu i hi))
    · rw [if_neg hi]
      exact ray_zero z
  · rw [if_pos hj, phase_even j (even_of_plus u hu j hj), mul_one]
    exact mul_ne_zero (by norm_num) hn

def raiseSet (u : Config L) (S : Finset (Fin L)) : Config L :=
  fun i => if i ∈ S then 2 else u i

theorem raiseSet_even (u : Config L) (hu : EvenSupport u) (S : Finset (Fin L))
    (h : ∀ i ∈ S, u i = 0) : EvenSupport (raiseSet u S) := by
  intro i hi
  have hnot : i ∉ S := by
    intro hs
    have he := h i hs
    rw [hu i hi] at he
    exact (by decide : (1 : Spin) ≠ 0) he
  simp [raiseSet, hnot, hu i hi]

theorem raise_set_nonzero (G : State L) (z : ℂ) (hz : z ≠ 0)
    (hG : ∀ u : Config L, EvenSupport u → Ray z (G u))
    (u : Config L) (hu : EvenSupport u) (hnu : G u ≠ 0)
    (S : Finset (Fin L)) (hS : ∀ i ∈ S, u i = 0) :
    towerState G S.card (raiseSet u S) ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have he : raiseSet u ∅ = u := by
        funext i
        simp [raiseSet]
      simpa [he, towerState] using hnu
  | @insert j S hj ih =>
      have hsub : ∀ i ∈ S, u i = 0 := fun i hi => hS i (by simp [hi])
      have hh := ih hsub
      rw [Finset.card_insert_of_notMem hj]
      apply raise_nonzero_step G z hz hG _ _ (raiseSet_even u hu _ hS) j
      · simp [raiseSet]
      · have he : lower (raiseSet u (insert j S)) j = raiseSet u S := by
          funext i
          by_cases hi : i = j
          · subst i
            simp [lower, raiseSet, hj, hS j (by simp)]
          · simp [lower, Function.update_of_ne hi, raiseSet, hi]
        rwa [he]

end PC3073.PositiveRaise

#print axioms PC3073.PositiveRaise.squared_apply
#print axioms PC3073.PositiveRaise.tower_ray
#print axioms PC3073.PositiveRaise.raise_set_nonzero


-- Module WordBridge.lean

set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped BigOperators
open PhysicsCommons.AKLT
open PC3073.Local PC3073.Projector PC3073.Gauge PC3073.Words PC3073.PositiveRaise

noncomputable section
namespace PC3073.WordBridge

variable {L : ℕ}

def fromWord (w : List Spin) : Config L := fun i => (w[i.val]?).getD 1

def amp (G : State L) (w : List Spin) : ℂ :=
  if w.length = L then dressed G (fromWord w) else 0

theorem fromWord_ofFn (u : Config L) : fromWord (List.ofFn u) = u := by
  funext i
  simp [fromWord, List.getElem?_ofFn, i.isLt]

theorem amp_ofFn (G : State L) (u : Config L) : amp G (List.ofFn u) = dressed G u := by
  simp [amp, fromWord_ofFn]

theorem fromWord_zeros : fromWord (L := L) (zeros L) = fun _ => 1 := by
  funext i
  simp [fromWord, zeros, List.getElem?_replicate, i.isLt]

theorem amp_zeros (G : State L) : amp G (zeros L) = G (fun _ => 1) := by
  rw [amp, if_pos (by simp [zeros]), fromWord_zeros]
  simp [dressed, phase, weight]

/-- On a linear adjacent pair, changing the two letters changes only those sites. -/
theorem fromWord_pair (p q : List Spin) (a b : Spin)
    (h : p.length + 2 + q.length = L) :
    let j : Fin L := ⟨p.length, by omega⟩
    let k : Fin L := advance j 1
    fromWord (p ++ a :: b :: q) =
      setPair (fromWord (p ++ 1 :: 1 :: q)) j k a b := by
  dsimp only
  let j : Fin L := ⟨p.length, by omega⟩
  let k := advance j 1
  have hj : j.val = p.length := rfl
  have hk : k.val = p.length + 1 := by
    exact Nat.mod_eq_of_lt (by omega)
  change fromWord (p ++ a :: b :: q) =
    setPair (fromWord (p ++ 1 :: 1 :: q)) j k a b
  funext i
  by_cases hpre : i.val < p.length
  · have hi : i ≠ j := fun he => by have hv := congrArg Fin.val he; omega
    have hi' : i ≠ k := fun he => by have hv := congrArg Fin.val he; omega
    simp [setPair, fromWord, hi, hi', List.getElem?_append, hpre]
  · by_cases he : i.val = p.length
    · have hi : i = j := Fin.ext he
      subst i
      simp [setPair, fromWord, List.getElem?_append, hj]
    · by_cases he' : i.val = p.length + 1
      · have hi : i = k := Fin.ext (he'.trans hk.symm)
        subst i
        have hne : k ≠ j := by intro hh; have hv := congrArg Fin.val hh; omega
        have hpre' : ¬ k.val < p.length := by omega
        have hsub : k.val - p.length = 1 := by omega
        simp [setPair, fromWord, hne, List.getElem?_append, hpre', hsub]
      · have hi : i ≠ j := fun hh => by have hv := congrArg Fin.val hh; omega
        have hi' : i ≠ k := fun hh => by have hv := congrArg Fin.val hh; omega
        have hsub : i.val - p.length = (i.val - p.length - 2) + 2 := by omega
        simp only [setPair, if_neg hi, if_neg hi', fromWord, List.getElem?_append, if_neg hpre]
        rw [hsub]
        rfl

theorem fromWord_seam (q : List Spin) (a b : Spin)
    (h : q.length + 2 = L) :
    let j : Fin L := ⟨L-1, by omega⟩
    let k : Fin L := advance j 1
    fromWord (a :: (q ++ [b])) =
      setPair (fromWord (1 :: (q ++ [1]))) j k b a := by
  dsimp only
  let j : Fin L := ⟨L-1, by omega⟩
  let k := advance j 1
  have hj : j.val = L - 1 := rfl
  have hk : k.val = 0 := by
    change (L - 1 + 1) % L = 0
    rw [show L - 1 + 1 = L by omega, Nat.mod_self]
  change fromWord (a :: (q ++ [b])) =
      setPair (fromWord (1 :: (q ++ [1]))) j k b a
  funext i
  by_cases hi : i.val = 0
  · have he : i = k := Fin.ext (hi.trans hk.symm)
    subst i
    have hne : k ≠ j := by intro hh; have hv := congrArg Fin.val hh; omega
    simp [setPair, fromWord, hne, hk]
  · by_cases hi' : i.val = L - 1
    · have he : i = j := Fin.ext hi'
      subst i
      have hval : j.val = q.length + 1 := by omega
      simp [setPair, fromWord, hval, List.getElem?_append]
    · have hne : i ≠ j := fun hh => by have hv := congrArg Fin.val hh; omega
      have hne' : i ≠ k := fun hh => by have hv := congrArg Fin.val hh; omega
      have hh : i.val = (i.val-1)+1 := by omega
      have hq : i.val-1 < q.length := by omega
      simp only [setPair, if_neg hne, if_neg hne', fromWord]
      rw [hh]
      simp [List.getElem?_append, hq]

theorem amp_pair (G : State L) (p q : List Spin) (a b : Spin)
    (h : p.length + 2 + q.length = L) :
    let j : Fin L := ⟨p.length, by omega⟩
    let k := advance j 1
    amp G (p ++ a :: b :: q) =
      pairState j k (Ne.symm (next_ne j (by omega))) (dressed G)
        (fromWord (p ++ 1 :: 1 :: q)) (a,b) := by
  dsimp only
  have he : (p ++ a :: b :: q).length = L := by simp; omega
  rw [amp, if_pos he, pairState_eq]
  rw [fromWord_pair p q a b h]

theorem amp_seam (G : State L) (q : List Spin) (a b : Spin)
    (h : q.length + 2 = L) :
    let j : Fin L := ⟨L-1, by omega⟩
    let k := advance j 1
    amp G (a :: (q ++ [b])) =
      pairState j k (Ne.symm (next_ne j (by omega))) (dressed G)
        (fromWord (1 :: (q ++ [1]))) (b,a) := by
  dsimp only
  have he : (a :: (q ++ [b])).length = L := by simp; omega
  rw [amp, if_pos he, pairState_eq]
  rw [fromWord_seam q a b h]

/-- The abstract word relations are a consequence of the exact official AKLT parent. -/
theorem amp_rules (hL : 4 ≤ L) (hEven : Even L) (G : State L)
    (hG : (akltParent L).mulVec G = 0) : Rules (amp G) := by
  classical
  constructor
  · intro p q a
    by_cases h : p.length + 2 + q.length = L
    · rw [amp_pair G p q 1 a h, amp_pair G p q a 1 h]
      apply gauge_swap
      exact dressed_pair_relations (by omega) hEven G hG _ _
    · have hlen (x y : Spin) : (p ++ x :: y :: q).length ≠ L := by
        simp
        omega
      rw [amp, if_neg (hlen 1 a), amp, if_neg (hlen a 1)]
  · intro p q a ha
    by_cases h : p.length + 2 + q.length = L
    · rw [amp_pair G p q a a h]
      apply gauge_same _ _ a ha
      exact dressed_pair_relations (by omega) hEven G hG _ _
    · have hn : (p ++ a :: a :: q).length ≠ L := by simp; omega
      rw [amp, if_neg hn]
  · intro p q
    by_cases h : p.length + 2 + q.length = L
    · rw [amp_pair G p q 0 2 h, amp_pair G p q 2 0 h, amp_pair G p q 1 1 h]
      exact (dressed_pair_relations (by omega) hEven G hG _ _).opposite
    · have hlen (x y : Spin) : (p ++ x :: y :: q).length ≠ L := by simp; omega
      simp only [amp, if_neg (hlen 0 2), if_neg (hlen 2 0), if_neg (hlen 1 1), add_zero, mul_zero]
  · intro a q
    by_cases h : q.length + 2 = L
    · rw [amp_seam G q a 1 h, amp_seam G q 1 a h]
      apply gauge_swap
      exact dressed_pair_relations (by omega) hEven G hG _ _
    · have hlen (x y : Spin) : (x :: (q ++ [y])).length ≠ L := by simp; omega
      rw [amp, if_neg (hlen a 1), amp, if_neg (hlen 1 a)]
  · intro a q ha
    by_cases h : q.length + 2 = L
    · rw [amp_seam G q a a h]
      apply gauge_same _ _ a ha
      exact dressed_pair_relations (by omega) hEven G hG _ _
    · have hn : (a :: (q ++ [a])).length ≠ L := by simp; omega
      rw [amp, if_neg hn]

theorem ground_zero_word_nonzero (hL : 4 ≤ L) (hEven : Even L)
    (G : State L) (hG : (akltParent L).mulVec G = 0) (hne : G ≠ 0) :
    G (fun _ => 1) ≠ 0 := by
  classical
  have hd := dressed_nonzero G hne
  obtain ⟨u,hu⟩ : ∃ u, dressed G u ≠ 0 := by
    by_contra! hh
    apply hd
    funext u
    exact hh u
  have hw : amp G (List.ofFn u) ≠ 0 := by rwa [amp_ofFn]
  have h := all_zero_nonzero (amp_rules hL hEven G hG) (List.ofFn u) (by simpa) hw
  simpa [List.length_ofFn, amp_zeros] using h

theorem phase_of_even_support (u : Config L) (hu : EvenSupport u) : phase u = 1 := by
  classical
  unfold phase
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : u i = 1
  · simp [weight, hi]
  · have he : Even i.val := by
      by_contra h
      exact hi (hu i h)
    simp [weight, hi, phase_even i he]

/-- Each ground amplitude supported on even sites has the same nonnegative ray. -/
theorem ground_ray_even (hL : 4 ≤ L) (hEven : Even L)
    (G : State L) (hG : (akltParent L).mulVec G = 0) :
    ∀ u : Config L, EvenSupport u → Ray (G (fun _ => 1)) (G u) := by
  classical
  intro u hu
  by_cases hz : G u = 0
  · rw [hz]
    exact ray_zero _
  let w := List.ofFn u
  let z := zcount w
  have R := amp_rules hL hEven G hG
  have hw : amp G w = G u := by
    simp [w, amp_ofFn, dressed, phase_of_even_support u hu]
  have hwne : amp G w ≠ 0 := by rwa [hw]
  have hp : amp G w = amp G (signs w ++ zeros z) := pack_full R w
  have hs := sign_count w
  have he := signs_extremal w
  cases hsig : signs w with
  | nil =>
      rw [hsig] at hp hs
      simp only [List.nil_append, List.length_nil, zero_add] at hp hs
      have heq : z = L := by simpa [w,z] using hs
      rw [heq, amp_zeros] at hp
      refine ⟨1, by norm_num, ?_⟩
      simpa [hw] using hp
  | cons a t =>
      rw [hsig] at hp hs he
      have ha : a ≠ 1 := he a (by simp)
      have ht : ∀ b ∈ t, b ≠ 1 := fun b hb => he b (by simp [hb])
      have hn : amp G ((a :: t) ++ zeros z) ≠ 0 := by rw [← hp]; exact hwne
      have halt : a :: t = alt a (t.length + 1) := by
        apply alt_of_nonzero R [] (zeros z) a t ha ht
        simpa using hn
      rw [halt] at hp hn
      have hlen : t.length + 1 + z = L := by simpa [w,z] using hs
      by_cases hpar : Even (t.length + 1)
      · obtain ⟨m,hm⟩ := hpar
        obtain ⟨k,hk⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
        have hm' : t.length + 1 = 2 * (k+1) := by omega
        rw [hm'] at hp hlen
        rw [alt_even_value R a ha k z (by omega), hlen] at hp
        refine ⟨(2:ℝ)^k, by positivity, ?_⟩
        rw [hw, amp_zeros] at hp
        exact_mod_cast hp
      · have hodd : ∃ k, t.length + 1 = 2*k + 1 :=
          ⟨t.length / 2, by
            have hn' : ¬ ∃ m, t.length + 1 = m + m := hpar
            by_contra! he
            apply hn'
            exact ⟨(t.length+1)/2, by omega⟩⟩
        obtain ⟨k,hk⟩ := hodd
        rw [hk] at hn hlen
        by_cases hpos : 0 < k
        · exact False.elim (hn (alt_odd_zero R a ha k z hpos))
        · have hz' : 2 ≤ z := by omega
          rw [show k=0 by omega] at hn
          exact False.elim (hn (by simpa [alt] using one_sign_zero R a ha z hz'))

end PC3073.WordBridge

#print axioms PC3073.WordBridge.amp_rules
#print axioms PC3073.WordBridge.ground_zero_word_nonzero
#print axioms PC3073.WordBridge.ground_ray_even


-- Module WitnessCore.lean

set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped BigOperators
open PhysicsCommons.AKLT
open PC3073.Local PC3073.Projector PC3073.Gauge PC3073.Words PC3073.PositiveRaise
open PC3073.WordBridge PC3073.Geometry PC3073.Commutator PC3073.Nilpotent

noncomputable section
namespace PC3073.Witness

/-- A minus/plus pair separated by zeros, with both extremal sites even. -/
def tile : ℕ → List Spin
  | 0 => []
  | n+1 => [0,1,2,1] ++ tile n

def tileLabel (i : ℕ) : Spin :=
  if i % 4 = 0 then 0 else if i % 4 = 2 then 2 else 1

theorem tile_length (n : ℕ) : (tile n).length = 4*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tile, ih]; omega

theorem tile_get (n i : ℕ) (hi : i < 4*n) : (tile n)[i]? = some (tileLabel i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      rw [tile]
      by_cases h : i < 4
      · interval_cases i <;> norm_num [List.getElem?_append, tileLabel]
      · rw [List.getElem?_append]
        simp only [List.length_cons, List.length_nil]
        rw [if_neg (by omega : ¬ i < 4)]
        rw [ih (i-4) (by omega)]
        unfold tileLabel
        rw [← Nat.mod_eq_sub_mod (show 4 ≤ i by omega)]

theorem signs_append (a b : List Spin) : signs (a++b) = signs a ++ signs b := by
  induction a with
  | nil => rfl
  | cons a t ih => by_cases h : a = 1 <;> simp [signs, h, ih]

theorem signs_zeros (n : ℕ) : signs (zeros n) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [zeros_succ]; simp [signs, ih]

theorem signs_tile (n : ℕ) : signs (tile n) = alt 0 (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [tile, signs_append, ih, show 2*(n+1) = 2*n+2 by omega, alt_two 0 (by decide)]
      rfl

def word (L m k : ℕ) : List Spin :=
  tile 1 ++ zeros (m-4) ++ tile (k-1) ++ zeros (L - (m + 4*(k-1)))

theorem word_length (L m k : ℕ) (hm : 4 ≤ m) (hk : 1 ≤ k)
    (h : m + 4*(k-1) ≤ L) : (word L m k).length = L := by
  simp [word, tile_length, zeros]
  omega

theorem word_signs (L m k : ℕ) (hk : 1 ≤ k) :
    signs (word L m k) = alt 0 (2*k) := by
  unfold word
  simp only [signs_append, signs_tile, signs_zeros, List.append_nil, List.nil_append]
  rw [show 2*k = 2*(k-1)+2 by omega, alt_two 0 (by decide)]
  rfl

theorem zeros_get (n i : ℕ) (hi : i < n) : (zeros n)[i]? = some 1 := by
  simp [zeros, List.getElem?_replicate, hi]

variable {L : ℕ}

theorem word_value (m k : ℕ) (hm : 4 ≤ m) (hk : 1 ≤ k)
    (hlen : m+4*(k-1) ≤ L) (i : Fin L) :
    fromWord (word L m k) i =
      if i.val < 4 then tileLabel i.val
      else if m ≤ i.val ∧ i.val < m+4*(k-1) then tileLabel (i.val-m)
      else 1 := by
  classical
  have hlen₁ : (tile 1 ++ zeros (m-4)).length = m := by
    simp [tile_length, zeros]; omega
  have hlen₂ : (tile 1 ++ zeros (m-4) ++ tile (k-1)).length = m+4*(k-1) := by
    rw [List.length_append, hlen₁, tile_length]
  unfold fromWord word
  rw [List.getElem?_append]
  by_cases h₂ : i.val < m+4*(k-1)
  · rw [if_pos (by rw [hlen₂]; exact h₂)]
    rw [List.getElem?_append]
    by_cases h₁ : i.val < m
    · rw [if_pos (by rw [hlen₁]; exact h₁)]
      rw [List.getElem?_append]
      by_cases h₀ : i.val < 4
      · rw [if_pos (by rw [tile_length]; simpa), if_pos h₀, tile_get 1 i.val (by omega)]
        rfl
      · rw [if_neg (by rw [tile_length]; omega), if_neg h₀,
          if_neg (by omega : ¬ (m ≤ i.val ∧ i.val < m+4*(k-1)))]
        rw [tile_length, zeros_get _ _ (by omega)]
        rfl
    · rw [if_neg (by rw [hlen₁]; exact h₁), hlen₁,
        if_neg (by omega : ¬ i.val < 4), if_pos (by omega : m ≤ i.val ∧ i.val < m+4*(k-1)),
        tile_get _ _ (by omega)]
      rfl
  · rw [if_neg (by rw [hlen₂]; exact h₂), hlen₂,
      if_neg (by omega : ¬ i.val < 4),
      if_neg (by omega : ¬ (m ≤ i.val ∧ i.val < m+4*(k-1))),
      zeros_get _ _ (by have hi := i.isLt; omega)]
    rfl

theorem tileLabel_odd (i : ℕ) (h : ¬ Even i) : tileLabel i = 1 := by
  have h0 : i % 4 ≠ 0 := by
    intro he
    apply h
    exact ⟨i/2, by omega⟩
  have h2 : i % 4 ≠ 2 := by
    intro he
    apply h
    exact ⟨i/2, by omega⟩
  simp [tileLabel,h0,h2]

theorem word_even (m k : ℕ) (hm : 4 ≤ m) (hk : 1 ≤ k)
    (hlen : m+4*(k-1) ≤ L) (heven : Even m) :
    EvenSupport (fromWord (L := L) (word L m k)) := by
  intro i hi
  rw [word_value m k hm hk hlen]
  split_ifs
  · exact tileLabel_odd i.val hi
  · apply tileLabel_odd
    intro h
    obtain ⟨a,ha⟩ := heven
    obtain ⟨b,hb⟩ := h
    apply hi
    exact ⟨a+b, by omega⟩
  · rfl

theorem word_ground_nonzero (hL : 4 ≤ L) (hEven : Even L) (G : State L)
    (hG : (akltParent L).mulVec G = 0) (hne : G ≠ 0)
    (m k : ℕ) (hm : 4 ≤ m) (hk : 1 ≤ k) (hlen : m+4*(k-1) ≤ L) :
    G (fromWord (word L m k)) ≠ 0 := by
  let W := word L m k
  have hwlen : W.length = L := word_length L m k hm hk hlen
  have R := amp_rules hL hEven G hG
  have hp := pack_full R W
  rw [show signs W = alt 0 (2*k) from word_signs L m k hk] at hp
  have hz := sign_count W
  rw [show signs W = alt 0 (2*k) from word_signs L m k hk, alt_length, hwlen] at hz
  obtain ⟨j,hj⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  rw [hj] at hp hz
  rw [alt_even_value R 0 (by decide) j (zcount W) (by omega), hz, amp_zeros] at hp
  have h0 := ground_zero_word_nonzero hL hEven G hG hne
  have hpos : amp G W ≠ 0 := by
    rw [hp]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h0
  intro h
  change G (fromWord W) = 0 at h
  apply hpos
  rw [amp, if_pos hwlen]
  change phase (fromWord W) * G (fromWord W) = 0
  rw [h, mul_zero]

def negIndex (m i : ℕ) : ℕ := if i = 0 then 0 else m+4*(i-1)

def negEmbedding (m k : ℕ) (hm : 4 ≤ m) (hk : 1 ≤ k)
    (hlen : m+4*(k-1) ≤ L) : Fin k ↪ Fin L where
  toFun i := ⟨negIndex m i.val, by
    unfold negIndex
    split_ifs <;> have hi:=i.isLt <;> omega⟩
  inj' := by
    intro i j h
    have he := congrArg (fun x : Fin L => x.val) h
    change negIndex m i.val = negIndex m j.val at he
    unfold negIndex at he
    split_ifs at he <;> apply Fin.ext <;> omega

def negSet (m k : ℕ) (hm : 4 ≤ m) (hk : 1 ≤ k)
    (hlen : m+4*(k-1) ≤ L) : Finset (Fin L) :=
  Finset.univ.map (negEmbedding m k hm hk hlen)

theorem negSet_card (m k : ℕ) (hm : 4 ≤ m) (hk : 1 ≤ k) (hlen : m+4*(k-1) ≤ L) :
    (negSet m k hm hk hlen).card = k := by simp [negSet]

theorem negSet_lower (m k : ℕ) (hm : 4 ≤ m) (hk : 1 ≤ k) (hlen : m+4*(k-1) ≤ L)
    (i : Fin L) (hi : i∈negSet m k hm hk hlen) :
    fromWord (word L m k) i = 0 := by
  classical
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  rw [word_value m k hm hk hlen]
  have he : (negEmbedding m k hm hk hlen j).val = negIndex m j.val := rfl
  rw [he]
  by_cases hj : j.val = 0
  · simp [negIndex,hj,tileLabel]
  · have hji:=j.isLt
    simp only [negIndex,if_neg hj]
    rw [if_neg (by omega : ¬ m+4*(j.val-1) < 4),
      if_pos (by omega : m ≤ m+4*(j.val-1) ∧ m+4*(j.val-1) < m+4*(k-1)),
      show m+4*(j.val-1)-m = 4*(j.val-1) by omega]
    simp [tileLabel, Nat.mul_mod]

theorem negSet_first (m k : ℕ) (hm : 4 ≤ m) (hk : 2 ≤ k) (hlen : m+4*(k-1) ≤ L) :
    (⟨0,by omega⟩ : Fin L) ∈ negSet m k hm (by omega) hlen := by
  apply Finset.mem_map.mpr
  exact ⟨⟨0,by omega⟩,Finset.mem_univ _,Fin.ext (by simp [negEmbedding,negIndex])⟩

theorem negSet_second (m k : ℕ) (hm : 4 ≤ m) (hk : 2 ≤ k) (hlen : m+4*(k-1) ≤ L) :
    (⟨m,by omega⟩ : Fin L) ∈ negSet m k hm (by omega) hlen := by
  apply Finset.mem_map.mpr
  exact ⟨⟨1,by omega⟩,Finset.mem_univ _,Fin.ext (by simp [negEmbedding,negIndex])⟩

/-- Two separate +,0,+ triples cannot be hit by one sufficiently short cyclic interval. -/
theorem separated_not_both {r : ℕ} (hrL : r ≤ L) (j a b : Fin L)
    (hab : a.val+r ≤ b.val) (hba : b.val+r ≤ a.val+L) :
    ¬ (a∈cyclicBlock j r ∧ b∈cyclicBlock j r) := by
  classical
  rintro ⟨ha,hb⟩
  obtain ⟨p,hp,hpa⟩ := Finset.mem_image.mp ha
  obtain ⟨q,hq,hqb⟩ := Finset.mem_image.mp hb
  have hp' := Finset.mem_range.mp hp
  have hq' := Finset.mem_range.mp hq
  have hap := congrArg (fun i : Fin L => i.val) hpa
  have hbq := congrArg (fun i : Fin L => i.val) hqb
  rcases advance_val_cases j p (by omega) with h₁|h₁ <;>
    rcases advance_val_cases j q (by omega) with h₂|h₂ <;> omega

theorem setPair_self (u : Config L) (j k : Fin L) :
    setPair u j k (u j) (u k) = u := by
  funext i
  by_cases h : i = j
  · subst i; simp [setPair]
  · by_cases h' : i = k
    · subst i; simp [setPair,h]
    · simp [setPair,h,h']

theorem forbidden_triple (hL : 4 ≤ L) (hEven : Even L) (G : State L)
    (hG : (akltParent L).mulVec G = 0) (u : Config L)
    (a : ℕ) (ha : a+2 < L)
    (hu₀ : u ⟨a,by omega⟩=2) (hu₁ : u ⟨a+1,by omega⟩=1)
    (hu₂ : u ⟨a+2,ha⟩=2) : G u = 0 := by
  let j : Fin L := ⟨a,by omega⟩
  let k : Fin L := ⟨a+1,by omega⟩
  let l : Fin L := ⟨a+2,ha⟩
  have hjk : advance j 1 = k := Fin.ext (Nat.mod_eq_of_lt (by dsimp [j]; omega))
  have hkl : advance k 1 = l := Fin.ext (Nat.mod_eq_of_lt (by dsimp [k]; omega))
  have hn : j ≠ k := by intro h; have hv:=congrArg (fun i : Fin L=>i.val) h; dsimp [j,k] at hv; omega
  have hn' : k ≠ l := by intro h; have hv:=congrArg (fun i : Fin L=>i.val) h; dsimp [k,l] at hv; omega
  have hlj : l ≠ j := by intro h; have hv:=congrArg (fun i : Fin L=>i.val) h; dsimp [j,l] at hv; omega
  let D := dressed G
  let v := setPair u j k 1 2
  have h1 := (dressed_pair_relations (by omega) hEven G hG j u).swapPlus
  rw [pairState_eq, pairState_eq, hjk] at h1
  change D (setPair u j k 2 1) = D v at h1
  have he : setPair u j k 2 1 = u := by
    rw [← hu₀,← hu₁]
    exact setPair_self u j k
  rw [he] at h1
  have hvk : v k = 2 := by simp [v,setPair,Ne.symm hn]
  have hvl : v l = 2 := by
    simp only [v, setPair, if_neg hlj, if_neg (Ne.symm hn')]
    exact hu₂
  have h2 := (dressed_pair_relations (by omega) hEven G hG k v).samePlus
  rw [pairState_eq,hkl] at h2
  change D (setPair v k l 2 2) = 0 at h2
  have he' : setPair v k l 2 2 = v := by
    simpa only [hvk, hvl] using setPair_self v k l
  rw [he'] at h2
  have hd : D u = 0 := h1.trans h2
  exact (mul_eq_zero.mp hd).resolve_left (phase_ne_zero u)

/-- Low-order witnesses with no cancellation among staggered raising terms.
The deliberately generous cutoff is sufficient for the registered conjecture. -/
theorem low_witness (r k : ℕ) (hL : 12*r+12 ≤ L) (hEven : Even L)
    (hk : 2 ≤ k) (hkr : k ≤ 2*r) (G : State L) (H : Operator L)
    (hG : (akltParent L).mulVec G = 0) (hne : G ≠ 0) (hH : IsRangeLocal r H) :
    ∃ u : Config L, (iter H k).mulVec G u = 0 ∧ towerState G k u ≠ 0 := by
  classical
  let m := 2*r+4
  have hm : 4 ≤ m := by dsimp [m]; omega
  have hlen : m+4*(k-1) ≤ L := by dsimp [m]; omega
  let v : Config L := fromWord (word L m k)
  let S : Finset (Fin L) := negSet m k hm (by omega) hlen
  let u := raiseSet v S
  have hS : ∀ i∈S, v i = 0 := fun i hi => negSet_lower m k hm (by omega) hlen i hi
  have hcard : S.card = k := negSet_card m k hm (by omega) hlen
  have hz := ground_zero_word_nonzero (by omega) hEven G hG hne
  have hv := word_ground_nonzero (by omega) hEven G hG hne m k hm (by omega) hlen
  have hev : Even m := ⟨r+2, by dsimp [m]; omega⟩
  have hve := word_even m k hm (by omega) hlen hev
  have hnon := raise_set_nonzero G _ hz (ground_ray_even (by omega) hEven G hG) v hve hv S hS
  rw [hcard] at hnon
  refine ⟨u,?_,hnon⟩
  have hu0 : u ⟨0,by omega⟩=2 := by
    have hmem := negSet_first (L:=L) m k hm hk hlen
    simp [u,raiseSet,S,hmem]
  have hum : u ⟨m,by dsimp [m]; omega⟩=2 := by
    have hmem := negSet_second (L:=L) m k hm hk hlen
    simp [u,raiseSet,S,hmem]
  have hv1 : v ⟨1,by omega⟩=1 := by
    simp [v,word_value m k hm (by omega) hlen,tileLabel]
  have hv2 : v ⟨2,by omega⟩=2 := by
    simp [v,word_value m k hm (by omega) hlen,tileLabel]
  have hvm1 : v ⟨m+1,by dsimp [m]; omega⟩=1 := by
    rw [show v ⟨m+1,by dsimp [m]; omega⟩ = fromWord (word L m k) ⟨m+1,by dsimp [m]; omega⟩ from rfl,
      word_value m k hm (by omega) hlen]
    simp only [Fin.val_mk]
    rw [if_neg (by omega : ¬ m+1 < 4),if_pos (by omega : m ≤ m+1 ∧ m+1 < m+4*(k-1)),
      show m+1-m = 1 by omega]
    decide
  have hvm2 : v ⟨m+2,by dsimp [m]; omega⟩=2 := by
    rw [show v ⟨m+2,by dsimp [m]; omega⟩ = fromWord (word L m k) ⟨m+2,by dsimp [m]; omega⟩ from rfl,
      word_value m k hm (by omega) hlen]
    simp only [Fin.val_mk]
    rw [if_neg (by omega : ¬ m+2 < 4),if_pos (by omega : m ≤ m+2 ∧ m+2 < m+4*(k-1)),
      show m+2-m = 2 by omega]
    decide
  have hu_eq (i : Fin L) (hi : v i ≠ 0) : u i = v i := by
    have hs : i∉S := fun h=>hi (hS i h)
    simp [u,raiseSet,hs]
  have hu1 : u ⟨1,by omega⟩=1 := (hu_eq _ (by rw [hv1]; decide)).trans hv1
  have hu2 : u ⟨2,by omega⟩=2 := (hu_eq _ (by rw [hv2]; decide)).trans hv2
  have hum1 : u ⟨m+1,by dsimp [m]; omega⟩=1 := (hu_eq _ (by rw [hvm1]; decide)).trans hvm1
  have hum2 : u ⟨m+2,by dsimp [m]; omega⟩=2 := (hu_eq _ (by rw [hvm2]; decide)).trans hvm2
  apply rangeLocal_zero_at _ (range_iter r H hH k) G u
  intro j b hb
  by_cases hfirst : ∀ i : Fin L, i.val ≤ 2 → i∉cyclicBlock j r
  · have h0 := hb ⟨0,by omega⟩ (hfirst _ (by simp))
    have h1 := hb ⟨1,by omega⟩ (hfirst _ (by simp))
    have h2 := hb ⟨2,by omega⟩ (hfirst _ (by simp))
    exact forbidden_triple (by omega) hEven G hG b 0 (by omega)
      (h0.symm.trans hu0) (h1.symm.trans hu1) (h2.symm.trans hu2)
  · push_neg at hfirst
    obtain ⟨i,hi,himem⟩ := hfirst
    have hsecond (x : Fin L) (hx : m ≤ x.val ∧ x.val ≤ m+2) : x∉cyclicBlock j r := by
      intro hxmem
      exact separated_not_both (r := r) (by omega) j i x
        (by dsimp [m] at *; omega) (by dsimp [m] at *; omega) ⟨himem,hxmem⟩
    have h0 := hb ⟨m,by dsimp [m]; omega⟩ (hsecond _ (by simp))
    have h1 := hb ⟨m+1,by dsimp [m]; omega⟩ (hsecond _ (by simp))
    have h2 := hb ⟨m+2,by dsimp [m]; omega⟩ (hsecond _ (by simp))
    exact forbidden_triple (by omega) hEven G hG b m (by dsimp [m]; omega)
      (h0.symm.trans hum) (h1.symm.trans hum1) (h2.symm.trans hum2)

end PC3073.Witness

#print axioms PC3073.Witness.word_ground_nonzero
#print axioms PC3073.Witness.forbidden_triple
#print axioms PC3073.Witness.low_witness


-- Module FinalCore.lean

set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped BigOperators
open PhysicsCommons.AKLT
open PC3073.Algebra PC3073.Commutator PC3073.Nilpotent PC3073.Witness

noncomputable section
namespace PC3073.Final

def evaluate {L : ℕ} (u : Config L) : State L →ₗ[ℂ] ℂ where
  toFun G := G u
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem equal_spacing (r : ℕ) :
    ∃ L₀ : ℕ, max 4 r ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → Even L →
        ∀ (G : State L) (H : Operator L) (E : ℕ → ℝ),
          G ≠ 0 →
          (akltParent L).mulVec G = 0 →
          H.IsHermitian →
          IsRangeLocal r H →
          (∀ n : ℕ, towerState G n ≠ 0 →
            H.mulVec (towerState G n) = (E n : ℂ) • towerState G n) →
          ∃ Δ : ℝ, ∀ n : ℕ, towerState G n ≠ 0 → E n = E 0 + (n : ℝ) * Δ := by
  classical
  refine ⟨12*r+12, max_le (by omega) (by omega), ?_⟩
  intro L hL hEven G H E hne hG _ hH hEig
  refine ⟨E 1-E 0, ?_⟩
  have hEig' : ∀ n, tower (asLinear (towerRaising L)) G n ≠ 0 →
      asLinear H (tower (asLinear (towerRaising L)) G n) =
        (E n : ℂ) • tower (asLinear (towerRaising L)) G n := by
    intro n hn
    rw [asLinear_tower] at hn ⊢
    exact hEig n hn
  have hw : ∀ k, 2≤k → tower (asLinear (towerRaising L)) G k ≠ 0 →
      ∃ f : State L →ₗ[ℂ] ℂ,
        f (commIter (asLinear H) (asLinear (towerRaising L)) k G)=0 ∧
        f (tower (asLinear (towerRaising L)) G k)≠0 := by
    intro k hk hn
    rw [asLinear_tower] at hn
    by_cases hkr : k≤2*r
    · obtain ⟨u,hu,hu'⟩ := low_witness r k hL hEven hk hkr G H hG hne hH
      refine ⟨evaluate u,?_,?_⟩
      · rw [← asLinear_iter H k]
        exact hu
      · rw [asLinear_tower]
        exact hu'
    · obtain ⟨u,hu⟩ : ∃ u : Config L, towerState G k u≠0 := by
        by_contra! h
        apply hn
        funext u
        exact h u
      refine ⟨evaluate u,?_,?_⟩
      · rw [← asLinear_iter H k, high_commutator_zero r H hH k (by omega)]
        simp [evaluate,asLinear,Matrix.zero_mulVec]
      · rw [asLinear_tower]
        exact hu
  intro n hn
  apply affine_of_witnesses (asLinear H) (asLinear (towerRaising L)) G E hEig' hw n
  rwa [asLinear_tower]

end PC3073.Final

#print axioms PC3073.Final.equal_spacing

open PhysicsCommons.AKLT in
theorem periodicAkltScarEqualSpacing (r : ℕ) :
    ∃ L₀ : ℕ, max 4 r ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → Even L →
        ∀ (G : State L) (H : Operator L) (E : ℕ → ℝ),
          G ≠ 0 →
          (akltParent L).mulVec G = 0 →
          H.IsHermitian →
          IsRangeLocal r H →
          (∀ n : ℕ, towerState G n ≠ 0 →
            H.mulVec (towerState G n) = (E n : ℂ) • towerState G n) →
          ∃ Δ : ℝ, ∀ n : ℕ, towerState G n ≠ 0 → E n = E 0 + (n : ℝ) * Δ := PC3073.Final.equal_spacing r

#print axioms periodicAkltScarEqualSpacing
