import A385812.Transfer
import ElliottSolution

/-!
# A386525: decreasing runs of the minimal semiperimeter

Source: https://oeis.org/A386525
Credit: @jarrettbranch

A386525: `a(n)` is the least `k` such that at least `n` terms of A063655 starting from index `k` are
strictly decreasing. A063655(m) is the smallest semiperimeter of an integral rectangle of area
`m`, i.e. the minimum of `d + m/d` over the divisors `d` of `m`. The entry records:
*Lai and Reinfeld conjecture that the sequence is infinite.*

Conventions:
* `semi m` is the minimum of `d + m / d` over `d ∈ Nat.divisors m`, for `m ≥ 1`.
* "`n` terms starting from index `k` are strictly decreasing" means
  `semi k > semi (k+1) > ... > semi (k+n-1)`. The sequence is infinite exactly when such a `k`
  exists for every `n`. `main` states this.
-/

namespace OMA.S_oeis_a386525

/-- A063655: the smallest semiperimeter `d + m/d` of an integral rectangle of area `m`. -/
noncomputable def semi (m : ℕ) : ℕ := sInf {s | ∃ d ∈ Nat.divisors m, s = d + m / d}

/-- A run of L consecutive LR numbers counts L strict drops. -/
def Blocks : Prop :=
  ∀ L : ℕ, 0 < L → ∃ k : ℕ, ∀ j : ℕ, j < L → OMA.S_oeis_a385812.isTerm (k + j)

/-- The n = 0 and n = 1 instances impose no comparisons. -/
def Statement : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∀ i : ℕ, i + 1 < n → semi (k + i + 1) < semi (k + i)

theorem same_semiperimeter : semi = OMA.S_oeis_a385812.squarestSemiperimeter := rfl

theorem runs_iff_blocks : Statement ↔ Blocks := by
  constructor
  · intro r L _
    obtain ⟨k, hk, hs⟩ := r (L + 1)
    exact ⟨k, fun j hj ↦ ⟨Nat.add_pos_left hk j, hs j (Nat.succ_lt_succ hj)⟩⟩
  · intro b n
    obtain ⟨k, hb⟩ := b (n + 1) (Nat.succ_pos n)
    have hk : 0 < k + 0 := (hb 0 (Nat.succ_pos n)).1
    refine ⟨k, by omega, ?_⟩
    intro i hi
    exact (hb i (by omega)).2

/-- Uniform product law for the observations used by the semiperimeter estimates. -/
theorem product_law : LR.Separate := by
  intro k M a b α δ ha hM hα hu hδ
  exact AffineElliott.Registration.separate ha hM hα hu hδ

theorem blocks : Blocks :=
  LR.runs (LR.box_of_dyadLaw (LR.dyadLaw_of_separate product_law))

/-- The conjecture of Lai and Reinfeld (OEIS A386525): for every `n` there are `n` consecutive
strictly decreasing terms of A063655. -/
theorem main : ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∀ i : ℕ, i + 1 < n → semi (k + i + 1) < semi (k + i) := by
  exact runs_iff_blocks.mpr blocks

end OMA.S_oeis_a386525

open OMA.S_oeis_a386525

example : (type_of% @OMA.S_oeis_a386525.main) = Statement := rfl
example : Statement := OMA.S_oeis_a386525.main

#print axioms New.grh
#print axioms AffineElliott.Registration.separate
#print axioms LR.runs
#print axioms LR.box_of_dyadLaw
#print axioms LR.dyadLaw_of_separate
#print axioms OMA.S_oeis_a386525.runs_iff_blocks
#print axioms OMA.S_oeis_a386525.blocks
#print axioms OMA.S_oeis_a386525.main
#print OMA.S_oeis_a386525.product_law
#print OMA.S_oeis_a386525.blocks
#print OMA.S_oeis_a386525.main
