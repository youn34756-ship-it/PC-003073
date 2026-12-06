import ProjectorCore
import GeometryCore
import WordCore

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
  split_ifs <;> positivity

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
    have hh : c * (-1:ℂ)^j.val * -((-1:ℂ)^j.val) = -c := by
      rw [mul_assoc, mul_neg, hs, mul_neg, mul_one]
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
