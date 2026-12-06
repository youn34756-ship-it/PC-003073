import Mathlib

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
      simp only [Nat.add_succ, tower, ih, map_zero]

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
    change commIter H Q k G = (difference E k 0 : ℂ) • tower Q G k at he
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
