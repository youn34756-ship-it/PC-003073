import WordBridge
import NilpotentCore

set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped BigOperators
open PhysicsCommons.AKLT
open PC3073.Local PC3073.Projector PC3073.Gauge PC3073.Words PC3073.PositiveRaise
open PC3073.WordBridge PC3073.Geometry PC3073.Commutator PC3073.Nilpotent

noncomputable section
namespace PC3073.Witness

/-- A minus/plus pair separated by zeros, with both extremal sites even. -/
def tile : ℕ → List Spin
  | 0 => []
  | n+1 => [0,1,2,1] ++ tile n

def tileLabel (i : ℕ) : Spin :=
  if i % 4 = 0 then 0 else if i % 4 = 2 then 2 else 1

theorem tile_length (n : ℕ) : (tile n).length = 4*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tile, ih]; omega

theorem tile_get (n i : ℕ) (hi : i < 4*n) : (tile n)[i]? = some (tileLabel i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      rw [tile]
      by_cases h : i < 4
      · interval_cases i <;> norm_num [List.getElem?_append, tileLabel]
      · rw [List.getElem?_append]
        simp only [List.length_cons, List.length_nil]
        rw [if_neg (by omega : ¬ i < 4)]
        rw [ih (i-4) (by omega)]
        unfold tileLabel
        rw [← Nat.mod_eq_sub_mod (show 4≤i by omega)]

theorem signs_append (a b : List Spin) : signs (a++b) = signs a ++ signs b := by
  induction a with
  | nil => rfl
  | cons a t ih => by_cases h : a = 1 <;> simp [signs, h, ih]

theorem signs_zeros (n : ℕ) : signs (zeros n) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [zeros_succ]; simp [signs, ih]

theorem signs_tile (n : ℕ) : signs (tile n) = alt 0 (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [tile, signs_append, ih, show 2*(n+1)=2*n+2 by omega, alt_two 0 (by decide)]
      rfl

def word (L m k : ℕ) : List Spin :=
  tile 1 ++ zeros (m-4) ++ tile (k-1) ++ zeros (L - (m + 4*(k-1)))

theorem word_length (L m k : ℕ) (hm : 4 ≤ m) (hk : 1 ≤ k)
    (h : m + 4*(k-1) ≤ L) : (word L m k).length = L := by
  simp [word, tile_length, zeros]
  omega

theorem word_signs (L m k : ℕ) (hk : 1 ≤ k) :
    signs (word L m k) = alt 0 (2*k) := by
  unfold word
  simp only [signs_append, signs_tile, signs_zeros, List.append_nil, List.nil_append]
  rw [show 2*k=2*(k-1)+2 by omega, alt_two 0 (by decide)]
  rfl

theorem zeros_get (n i : ℕ) (hi : i<n) : (zeros n)[i]? = some 1 := by
  simp [zeros, List.getElem?_replicate, hi]

variable {L : ℕ}

theorem word_value (m k : ℕ) (hm : 4≤m) (hk : 1≤k)
    (hlen : m+4*(k-1)≤L) (i : Fin L) :
    fromWord (word L m k) i =
      if i.val < 4 then tileLabel i.val
      else if m ≤ i.val ∧ i.val < m+4*(k-1) then tileLabel (i.val-m)
      else 1 := by
  classical
  have hlen₁ : (tile 1 ++ zeros (m-4)).length = m := by
    simp [tile_length, zeros]; omega
  have hlen₂ : (tile 1 ++ zeros (m-4) ++ tile (k-1)).length = m+4*(k-1) := by
    rw [List.length_append, hlen₁, tile_length]
  unfold fromWord word
  rw [List.getElem?_append]
  by_cases h₂ : i.val < m+4*(k-1)
  · rw [if_pos (by rw [hlen₂]; exact h₂)]
    rw [List.getElem?_append]
    by_cases h₁ : i.val < m
    · rw [if_pos (by rw [hlen₁]; exact h₁)]
      rw [List.getElem?_append]
      by_cases h₀ : i.val<4
      · rw [if_pos (by rw [tile_length]; simpa), if_pos h₀, tile_get 1 i.val (by omega)]
        rfl
      · rw [if_neg (by rw [tile_length]; omega), if_neg h₀,
          if_neg (by omega : ¬ (m≤i.val ∧ i.val<m+4*(k-1)))]
        rw [tile_length, zeros_get _ _ (by omega)]
        rfl
    · rw [if_neg (by rw [hlen₁]; exact h₁), hlen₁,
        if_neg (by omega : ¬ i.val<4), if_pos (by omega : m≤i.val ∧ i.val<m+4*(k-1)),
        tile_get _ _ (by omega)]
      rfl
  · rw [if_neg (by rw [hlen₂]; exact h₂), hlen₂,
      if_neg (by omega : ¬ i.val<4),
      if_neg (by omega : ¬ (m≤i.val ∧ i.val<m+4*(k-1))),
      zeros_get _ _ (by have hi := i.isLt; omega)]
    rfl

theorem tileLabel_odd (i : ℕ) (h : ¬ Even i) : tileLabel i = 1 := by
  have h0 : i % 4 ≠ 0 := by
    intro he
    apply h
    exact ⟨i/2, by omega⟩
  have h2 : i % 4 ≠ 2 := by
    intro he
    apply h
    exact ⟨i/2, by omega⟩
  simp [tileLabel,h0,h2]

theorem word_even (m k : ℕ) (hm : 4≤m) (hk : 1≤k)
    (hlen : m+4*(k-1)≤L) (heven : Even m) :
    EvenSupport (fromWord (word L m k)) := by
  intro i hi
  rw [word_value m k hm hk hlen]
  split_ifs
  · exact tileLabel_odd i.val hi
  · apply tileLabel_odd
    intro h
    obtain ⟨a,ha⟩ := heven
    obtain ⟨b,hb⟩ := h
    apply hi
    exact ⟨a+b, by omega⟩
  · rfl

theorem word_ground_nonzero (hL : 4≤L) (hEven : Even L) (G : State L)
    (hG : (akltParent L).mulVec G=0) (hne : G≠0)
    (m k : ℕ) (hm : 4≤m) (hk : 1≤k) (hlen : m+4*(k-1)≤L) :
    G (fromWord (word L m k)) ≠ 0 := by
  let W := word L m k
  have hwlen : W.length=L := word_length L m k hm hk hlen
  have R := amp_rules hL hEven G hG
  have hp := pack_full R W
  rw [show signs W=alt 0 (2*k) from word_signs L m k hk] at hp
  have hz := sign_count W
  rw [show signs W=alt 0 (2*k) from word_signs L m k hk, alt_length, hwlen] at hz
  obtain ⟨j,hj⟩ : ∃ j, k=j+1 := ⟨k-1, by omega⟩
  rw [hj] at hp hz
  rw [alt_even_value R 0 (by decide) j (zcount W) (by omega), hz, amp_zeros] at hp
  have h0 := ground_zero_word_nonzero hL hEven G hG hne
  have hpos : amp G W ≠ 0 := by
    rw [hp]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h0
  intro h
  apply hpos
  simp [amp, hwlen, dressed, h]

def negIndex (m i : ℕ) : ℕ := if i=0 then 0 else m+4*(i-1)

def negEmbedding (m k : ℕ) (hm : 4≤m) (hk : 1≤k)
    (hlen : m+4*(k-1)≤L) : Fin k ↪ Fin L where
  toFun i := ⟨negIndex m i.val, by
    unfold negIndex
    split_ifs <;> have hi:=i.isLt <;> omega⟩
  inj' := by
    intro i j h
    have he := congrArg (fun x : Fin L => x.val) h
    change negIndex m i.val=negIndex m j.val at he
    unfold negIndex at he
    split_ifs at he <;> apply Fin.ext <;> omega

def negSet (m k : ℕ) (hm : 4≤m) (hk : 1≤k)
    (hlen : m+4*(k-1)≤L) : Finset (Fin L) :=
  Finset.univ.map (negEmbedding m k hm hk hlen)

theorem negSet_card (m k : ℕ) (hm : 4≤m) (hk : 1≤k) (hlen : m+4*(k-1)≤L) :
    (negSet m k hm hk hlen).card=k := by simp [negSet]

theorem negSet_lower (m k : ℕ) (hm : 4≤m) (hk : 1≤k) (hlen : m+4*(k-1)≤L)
    (i : Fin L) (hi : i∈negSet m k hm hk hlen) :
    fromWord (word L m k) i=0 := by
  classical
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  rw [word_value m k hm hk hlen]
  have he : (negEmbedding m k hm hk hlen j).val = negIndex m j.val := rfl
  rw [he]
  by_cases hj : j.val=0
  · simp [negIndex,hj,tileLabel]
  · have hji:=j.isLt
    simp only [negIndex,if_neg hj]
    rw [if_neg (by omega : ¬ m+4*(j.val-1)<4),
      if_pos (by omega : m≤m+4*(j.val-1) ∧ m+4*(j.val-1)<m+4*(k-1)),
      show m+4*(j.val-1)-m=4*(j.val-1) by omega]
    simp [tileLabel, Nat.mul_mod]

theorem negSet_first (m k : ℕ) (hm : 4≤m) (hk : 2≤k) (hlen : m+4*(k-1)≤L) :
    (⟨0,by omega⟩ : Fin L) ∈ negSet m k hm (by omega) hlen := by
  apply Finset.mem_map.mpr
  exact ⟨⟨0,by omega⟩,Finset.mem_univ _,Fin.ext (by simp [negEmbedding,negIndex])⟩

theorem negSet_second (m k : ℕ) (hm : 4≤m) (hk : 2≤k) (hlen : m+4*(k-1)≤L) :
    (⟨m,by omega⟩ : Fin L) ∈ negSet m k hm (by omega) hlen := by
  apply Finset.mem_map.mpr
  exact ⟨⟨1,by omega⟩,Finset.mem_univ _,Fin.ext (by simp [negEmbedding,negIndex])⟩

/-- Two separate +,0,+ triples cannot be hit by one sufficiently short cyclic interval. -/
theorem separated_not_both {r : ℕ} (hrL : r≤L) (j a b : Fin L)
    (hab : a.val+r≤b.val) (hba : b.val+r≤a.val+L) :
    ¬ (a∈cyclicBlock j r ∧ b∈cyclicBlock j r) := by
  classical
  rintro ⟨ha,hb⟩
  obtain ⟨p,hp,hpa⟩ := Finset.mem_image.mp ha
  obtain ⟨q,hq,hqb⟩ := Finset.mem_image.mp hb
  have hp' := Finset.mem_range.mp hp
  have hq' := Finset.mem_range.mp hq
  have hap := congrArg (fun i : Fin L => i.val) hpa
  have hbq := congrArg (fun i : Fin L => i.val) hqb
  rcases advance_val_cases j p (by omega) with h₁|h₁ <;>
    rcases advance_val_cases j q (by omega) with h₂|h₂ <;> omega

theorem setPair_self (u : Config L) (j k : Fin L) :
    setPair u j k (u j) (u k)=u := by
  funext i
  by_cases h : i=j
  · subst i; simp [setPair]
  · by_cases h' : i=k
    · subst i; simp [setPair,h]
    · simp [setPair,h,h']

theorem forbidden_triple (hL : 4≤L) (hEven : Even L) (G : State L)
    (hG : (akltParent L).mulVec G=0) (u : Config L)
    (a : ℕ) (ha : a+2<L)
    (hu₀ : u ⟨a,by omega⟩=2) (hu₁ : u ⟨a+1,by omega⟩=1)
    (hu₂ : u ⟨a+2,ha⟩=2) : G u=0 := by
  let j : Fin L := ⟨a,by omega⟩
  let k : Fin L := ⟨a+1,by omega⟩
  let l : Fin L := ⟨a+2,ha⟩
  have hjk : advance j 1=k := Fin.ext (Nat.mod_eq_of_lt (by dsimp [j]; omega))
  have hkl : advance k 1=l := Fin.ext (Nat.mod_eq_of_lt (by dsimp [k]; omega))
  have hn : j≠k := by intro h; have hv:=congrArg (fun i : Fin L=>i.val) h; dsimp [j,k] at hv; omega
  have hn' : k≠l := by intro h; have hv:=congrArg (fun i : Fin L=>i.val) h; dsimp [k,l] at hv; omega
  have hlj : l≠j := by intro h; have hv:=congrArg (fun i : Fin L=>i.val) h; dsimp [j,l] at hv; omega
  let D := dressed G
  let v := setPair u j k 1 2
  have h1 := (dressed_pair_relations (by omega) hEven G hG j u).swapPlus
  rw [hjk] at h1
  rw [pairState_eq, pairState_eq] at h1
  change D (setPair u j k 2 1)=D v at h1
  have he : setPair u j k 2 1=u := by
    rw [← hu₀,← hu₁]
    exact setPair_self u j k
  rw [he] at h1
  have hvk : v k=2 := by simp [v,setPair,Ne.symm hn]
  have hvl : v l=2 := by simp [v,setPair,hlj,Ne.symm hn',hu₂]
  have h2 := (dressed_pair_relations (by omega) hEven G hG k v).samePlus
  rw [hkl,pairState_eq] at h2
  change D (setPair v k l 2 2)=0 at h2
  have he' : setPair v k l 2 2=v := by
    rw [← hvk,← hvl]
    exact setPair_self v k l
  rw [he'] at h2
  have hd : D u=0 := h1.trans h2
  exact (mul_eq_zero.mp hd).resolve_left (phase_ne_zero u)

/-- Low-order witnesses with no cancellation among staggered raising terms.
The deliberately generous cutoff is sufficient for the registered conjecture. -/
theorem low_witness (r k : ℕ) (hL : 12*r+12≤L) (hEven : Even L)
    (hk : 2≤k) (hkr : k≤2*r) (G : State L) (H : Operator L)
    (hG : (akltParent L).mulVec G=0) (hne : G≠0) (hH : IsRangeLocal r H) :
    ∃ u : Config L, (iter H k).mulVec G u=0 ∧ towerState G k u≠0 := by
  classical
  let m := 2*r+4
  have hm : 4≤m := by dsimp [m]; omega
  have hlen : m+4*(k-1)≤L := by dsimp [m]; omega
  let v := fromWord (word L m k)
  let S := negSet m k hm (by omega) hlen
  let u := raiseSet v S
  have hS : ∀ i∈S, v i=0 := fun i hi => negSet_lower m k hm (by omega) hlen i hi
  have hcard : S.card=k := negSet_card m k hm (by omega) hlen
  have hz := ground_zero_word_nonzero (by omega) hEven G hG hne
  have hv := word_ground_nonzero (by omega) hEven G hG hne m k hm (by omega) hlen
  have hev : Even m := ⟨r+2, by dsimp [m]; omega⟩
  have hve := word_even m k hm (by omega) hlen hev
  have hnon := raise_set_nonzero G _ hz (ground_ray_even (by omega) hEven G hG) v hve hv S hS
  rw [hcard] at hnon
  refine ⟨u,?_,hnon⟩
  have hu0 : u ⟨0,by omega⟩=2 := by
    have hmem := negSet_first (L:=L) m k hm hk hlen
    simp [u,raiseSet,S,hmem]
  have hum : u ⟨m,by dsimp [m]; omega⟩=2 := by
    have hmem := negSet_second (L:=L) m k hm hk hlen
    simp [u,raiseSet,S,hmem]
  have hv1 : v ⟨1,by omega⟩=1 := by
    simp [v,word_value m k hm (by omega) hlen,tileLabel]
  have hv2 : v ⟨2,by omega⟩=2 := by
    simp [v,word_value m k hm (by omega) hlen,tileLabel]
  have hvm1 : v ⟨m+1,by dsimp [m]; omega⟩=1 := by
    rw [show v ⟨m+1,by dsimp [m]; omega⟩ = fromWord (word L m k) ⟨m+1,by dsimp [m]; omega⟩ from rfl,
      word_value m k hm (by omega) hlen]
    simp only [Fin.val_mk]
    rw [if_neg (by omega : ¬ m+1<4),if_pos (by omega : m≤m+1 ∧ m+1<m+4*(k-1)),
      show m+1-m=1 by omega]
    decide
  have hvm2 : v ⟨m+2,by dsimp [m]; omega⟩=2 := by
    rw [show v ⟨m+2,by dsimp [m]; omega⟩ = fromWord (word L m k) ⟨m+2,by dsimp [m]; omega⟩ from rfl,
      word_value m k hm (by omega) hlen]
    simp only [Fin.val_mk]
    rw [if_neg (by omega : ¬ m+2<4),if_pos (by omega : m≤m+2 ∧ m+2<m+4*(k-1)),
      show m+2-m=2 by omega]
    decide
  have hu_eq (i : Fin L) (hi : v i≠0) : u i=v i := by
    have hs : i∉S := fun h=>hi (hS i h)
    simp [u,raiseSet,hs]
  have hu1 : u ⟨1,by omega⟩=1 := (hu_eq _ (by rw [hv1]; decide)).trans hv1
  have hu2 : u ⟨2,by omega⟩=2 := (hu_eq _ (by rw [hv2]; decide)).trans hv2
  have hum1 : u ⟨m+1,by dsimp [m]; omega⟩=1 := (hu_eq _ (by rw [hvm1]; decide)).trans hvm1
  have hum2 : u ⟨m+2,by dsimp [m]; omega⟩=2 := (hu_eq _ (by rw [hvm2]; decide)).trans hvm2
  apply rangeLocal_zero_at _ (range_iter r H hH k) G u
  intro j b hb
  by_cases hfirst : ∀ i : Fin L, i.val≤2 → i∉cyclicBlock j r
  · have h0 := hb ⟨0,by omega⟩ (hfirst _ (by simp))
    have h1 := hb ⟨1,by omega⟩ (hfirst _ (by simp))
    have h2 := hb ⟨2,by omega⟩ (hfirst _ (by simp))
    exact forbidden_triple (by omega) hEven G hG b 0 (by omega)
      (h0.symm.trans hu0) (h1.symm.trans hu1) (h2.symm.trans hu2)
  · push_neg at hfirst
    obtain ⟨i,hi,himem⟩ := hfirst
    have hsecond (x : Fin L) (hx : m≤x.val ∧ x.val≤m+2) : x∉cyclicBlock j r := by
      intro hxmem
      apply separated_not_both (by omega) j i x (by dsimp [m] at *; omega) (by dsimp [m] at *; omega)
      exact ⟨himem,hxmem⟩
    have h0 := hb ⟨m,by dsimp [m]; omega⟩ (hsecond _ (by simp))
    have h1 := hb ⟨m+1,by dsimp [m]; omega⟩ (hsecond _ (by simp))
    have h2 := hb ⟨m+2,by dsimp [m]; omega⟩ (hsecond _ (by simp))
    exact forbidden_triple (by omega) hEven G hG b m (by dsimp [m]; omega)
      (h0.symm.trans hum) (h1.symm.trans hum1) (h2.symm.trans hum2)

end PC3073.Witness

#print axioms PC3073.Witness.word_ground_nonzero
#print axioms PC3073.Witness.forbidden_triple
#print axioms PC3073.Witness.low_witness
