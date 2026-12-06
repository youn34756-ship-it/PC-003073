import CommutatorCore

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
        have hi : i = ⟨j, by simp⟩ := Subtype.ext (by simpa using i.property)
        rw [hi, hz]
        rfl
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
  apply ray_sum_ne_zero Finset.univ z _ hz _ j (Finset.mem_univ j)
  · intro i _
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
  | empty => simpa [raiseSet, towerState] using hnu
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
