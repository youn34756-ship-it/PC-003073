import WitnessCore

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
