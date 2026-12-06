import Challenge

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
