import A385812

open Filter
open scoped Topology

namespace OMA.S_oeis_a385812

theorem checked_density :
    Tendsto
        (fun n : ℕ =>
          (({k : ℕ | 1 ≤ k ∧ k ≤ n ∧ isTerm k}.ncard : ℝ) / (n : ℝ)))
        atTop (nhds (1 / 2)) :=
  OMA.S_oeis_a385812.main.1

theorem checked_consecutive :
    (∀ L : ℕ, 0 < L → ∃ k : ℕ, ∀ j : ℕ, j < L → isTerm (k + j)) :=
  OMA.S_oeis_a385812.main.2.1

theorem checked_nonsquare :
    ∀ n : ℕ, ¬ IsSquare (a n) :=
  OMA.S_oeis_a385812.main.2.2

#print axioms checked_density
#print axioms checked_consecutive
#print axioms checked_nonsquare

end OMA.S_oeis_a385812
