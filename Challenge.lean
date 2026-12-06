import Mathlib

set_option autoImplicit false

open scoped BigOperators

noncomputable section

namespace PhysicsCommons.AKLT

/-- Single-site spin labels in order of increasing magnetic quantum number. -/
abbrev Spin := Fin 3
abbrev Config (L : ℕ) := Fin L → Spin
abbrev State (L : ℕ) := Config L → ℂ
abbrev Operator (L : ℕ) := Matrix (Config L) (Config L) ℂ

/-- Move forward by an offset on the periodic chain. -/
def advance {L : ℕ} (j : Fin L) (offset : ℕ) : Fin L :=
  ⟨(j.val + offset) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

def cyclicBlock {L : ℕ} (j : Fin L) (r : ℕ) : Finset (Fin L) :=
  (Finset.range r).image (advance j)

/-- Tensor a matrix on the chosen sites with the identity on their complement. -/
def extendLocal {L : ℕ} (sites : Finset (Fin L))
    (A : Matrix (↥sites → Spin) (↥sites → Spin) ℂ) : Operator L :=
  fun a b =>
    if ∀ j : Fin L, j ∉ sites → a j = b j then
      A (fun j => a j.val) (fun j => b j.val)
    else 0

/-- Independent local terms on cyclic blocks of width at most r. -/
def IsRangeLocal {L : ℕ} (r : ℕ) (H : Operator L) : Prop :=
  ∃ terms : (j : Fin L) → Matrix (↥(cyclicBlock j r) → Spin) (↥(cyclicBlock j r) → Spin) ℂ,
    H = ∑ j : Fin L, extendLocal (cyclicBlock j r) (terms j)

/-- Amplitude of an unnormalized two-spin state of total spin 2.
`m` is the total magnetic quantum number shifted up by two. -/
def spinTwoComponent (m : Fin 5) (a : Spin × Spin) : ℂ :=
  if a.1.val + a.2.val = m.val then
    if a = (1, 1) then 2 else 1
  else 0

def spinTwoNormSq (m : Fin 5) : ℂ :=
  if m = 2 then 6 else if m = 1 ∨ m = 3 then 2 else 1

def spinTwoProjector : Matrix (Spin × Spin) (Spin × Spin) ℂ :=
  fun a b => ∑ m : Fin 5, spinTwoComponent m a * star (spinTwoComponent m b) / spinTwoNormSq m

def akltBond {L : ℕ} (j : Fin L) : Operator L :=
  let k := advance j 1
  extendLocal {j, k} fun a b =>
    let left : ↥({j, k} : Finset (Fin L)) := ⟨j, by simp⟩
    let right : ↥({j, k} : Finset (Fin L)) := ⟨k, by simp⟩
    spinTwoProjector (a left, a right) (b left, b right)

def akltParent (L : ℕ) : Operator L :=
  ∑ j : Fin L, akltBond j

/-- In units where ℏ = 1, the squared spin-1 raising matrix takes |-1⟩ to 2|+1⟩. -/
def squaredRaising {L : ℕ} (j : Fin L) : Operator L :=
  extendLocal {j} fun a b =>
    let site : ↥({j} : Finset (Fin L)) := ⟨j, by simp⟩
    if a site = 2 ∧ b site = 0 then 2 else 0

def towerRaising (L : ℕ) : Operator L :=
  ∑ j : Fin L, ((-1 : ℂ) ^ j.val) • squaredRaising j

def towerState {L : ℕ} (G : State L) (n : ℕ) : State L :=
  (towerRaising L ^ n).mulVec G

end PhysicsCommons.AKLT

open PhysicsCommons.AKLT in
theorem periodicAkltScarEqualSpacing (r : ℕ) :
    ∃ L₀ : ℕ, max 4 r ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L → Even L →
        ∀ (G : State L) (H : Operator L) (E : ℕ → ℝ),
          G ≠ 0 →
          (akltParent L).mulVec G = 0 →
          H.IsHermitian →
          IsRangeLocal r H →
          (∀ n : ℕ, towerState G n ≠ 0 →
            H.mulVec (towerState G n) = (E n : ℂ) • towerState G n) →
          ∃ Δ : ℝ, ∀ n : ℕ, towerState G n ≠ 0 → E n = E 0 + (n : ℝ) * Δ := by sorry
