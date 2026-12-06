import Challenge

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
