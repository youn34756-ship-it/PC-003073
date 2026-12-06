import GaugeCore
import PositiveRaiseCore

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
  simp [amp, zeros, fromWord_zeros, dressed, phase, weight]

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
        simp [setPair, fromWord, hi, hi', List.getElem?_append, hpre, hsub, Nat.add_assoc]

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
      simp [setPair, fromWord, hne, hne', hh, List.getElem?_append, hq]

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
      simp [amp, hn]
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
      simp [amp, hn]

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
  let F := amp G
  let w := List.ofFn u
  let z := zcount w
  have R := amp_rules hL hEven G hG
  have hw : F w = G u := by
    simp [F, w, amp_ofFn, dressed, phase_of_even_support u hu]
  have hwne : F w ≠ 0 := by rwa [hw]
  have hp := pack_full R w
  have hs := sign_count w
  have he := signs_extremal w
  cases hsig : signs w with
  | nil =>
      rw [hsig] at hp hs
      simp only [List.nil_append, List.length_nil, zero_add] at hp hs
      have heq : zcount w = L := by simpa [w] using hs
      rw [heq, show F (zeros L) = G (fun _ => 1) from amp_zeros G] at hp
      refine ⟨1, by norm_num, ?_⟩
      simpa [hw] using hp
  | cons a t =>
      rw [hsig] at hp hs he
      have ha : a ≠ 1 := he a (by simp)
      have ht : ∀ b ∈ t, b ≠ 1 := fun b hb => he b (by simp [hb])
      have hn : F ((a :: t) ++ zeros z) ≠ 0 := by rw [← hp]; exact hwne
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
        rw [hw, show F (zeros L) = G (fun _ => 1) from amp_zeros G] at hp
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
