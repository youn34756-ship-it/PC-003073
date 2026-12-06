import Challenge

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
          simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using ih (p ++ [1])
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
            simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using ih (p ++ [1])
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
