import A385812.Transfer
import ElliottSolution

/-! # The three Lai–Reinfeld assertions for OEIS A385812 -/
open Filter
open scoped Topology

theorem LR.product_law : LR.Separate := by
  intro k M a b α δ ha hM hα hu hδ
  exact AffineElliott.Registration.separate ha hM hα hu hδ

namespace OMA.S_oeis_a385812

theorem main :
    Tendsto
        (fun n : ℕ =>
          (({k : ℕ | 1 ≤ k ∧ k ≤ n ∧ isTerm k}.ncard : ℝ) / (n : ℝ)))
        atTop (nhds (1 / 2)) ∧
      (∀ L : ℕ, 0 < L → ∃ k : ℕ, ∀ j : ℕ, j < L → isTerm (k + j)) ∧
      ∀ n : ℕ, ¬ IsSquare (a n) :=
  LR.of_separate LR.product_law

end OMA.S_oeis_a385812
