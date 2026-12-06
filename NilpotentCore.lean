import CommutatorCore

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
  rw [comm, towerRaising, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, localComm, extend_sum]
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
      rw [iter, ih, comm, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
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
