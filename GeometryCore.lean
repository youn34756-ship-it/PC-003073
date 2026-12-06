import Challenge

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
