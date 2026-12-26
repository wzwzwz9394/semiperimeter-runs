import A385812.Elementary
import AffineElliott.Observation
import AffineElliott.Cycle

/-! # Passing from the actual affine product law to semiperimeter bins

All affine forms, observations, and their operations are from the upstream
project. Separate is only a proposition expressing the required type.
-/
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace LR
open AffineElliott

def Separate : Prop :=
  ∀ {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {α δ : ℝ},
    Forms a b → 0 < M → 0 < α → α ≤ 1 → 0 < δ →
    ∀ᶠ Y : ℝ in atTop, ∀ j : Fin k, ∀ X : ℝ, Y ≤ X → ∀ y : Fin k → ℝ, Y ≤ y j →
      (∀ l, l ≠ j → exp ((log X)^α) ≤ y l) → (∀ l, y l ≤ X) →
      ∀ (A : Fin k → Observation) (w : ℕ → ℂ), Weight M w →
      ∀ u v : ℝ, X ≤ u → u ≤ v → v ≤ 2*X → ∀ I : Finset ℕ, IntervalPoints u v I →
      ‖joint a b (fun l => (A l).value (y l)) w I / (X:ℂ) -
        ((v-u:ℝ):ℂ) / X * cycle M w * (∏ l, (A l).mean X (y l))‖ ≤ δ

end LR
end

open Finset Filter Real
open scoped Topology Classical

namespace LR
noncomputable section
open AffineElliott

def radical (n : ℕ) := ∏ p ∈ n.primeFactors, p

lemma radical_rough (U n : ℕ) : radical (rough (exp (T U)) n) = Q U n := by
  let I := n.primeFactors.filter (fun p : ℕ ↦ exp (T U) < p)
  have hp (p : ℕ) (h : p ∈ I) : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have he : (∏ p ∈ I, p ^ n.factorization p).primeFactors = I := by
    ext p
    constructor
    · intro h
      obtain ⟨h₁, h₂, -⟩ := Nat.mem_primeFactors.mp h
      obtain ⟨q, hq, hd⟩ := ((Nat.prime_iff.mp h₁).dvd_finsetProd_iff _).mp h₂
      rwa [(Nat.prime_dvd_prime_iff_eq h₁ (hp q hq)).mp (h₁.dvd_of_dvd_pow hd)]
    intro h
    obtain ⟨h₁, h₂, h₃⟩ := Nat.mem_primeFactors.mp (mem_filter.mp h).1
    refine Nat.mem_primeFactors.mpr ⟨h₁, ?_, ?_⟩
    · exact ((Nat.prime_iff.mp h₁).dvd_finsetProd_iff _).mpr
        ⟨p, h, dvd_pow_self _ (h₁.factorization_pos_of_dvd h₃ h₂).ne'⟩
    exact (prod_pos (fun q hq ↦ pow_pos (hp q hq).pos _)).ne'
  have hi : I = n.primeFactors.filter (fun p : ℕ ↦ T U < log p) := by
    exact filter_congr fun p hp ↦ (lt_log_iff_exp_lt (by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity)).symm
  unfold radical rough Q
  rw [he, hi]

def observe (B : Set ℕ) : Observation where
  test d _ := if radical d ∈ B then 1 else 0
  bound := by intros; split <;> simp

lemma mean_hits (U m : ℕ) (_hm : 0 < m) (B : Set ℕ) :
    (observe B).mean m (exp (T U)) = ((hits U m B / m : ℝ) : ℂ) := by
  have hseg : Ioc 0 m = seg m := by ext v; simp [seg]; omega
  have he (n : ℕ) :
      ∑ b, (observe B).test (rough (exp (T U)) n) b =
        (2 : ℂ) * (if Q U n ∈ B then 1 else 0) := by
    simp [observe, radical_rough]
  rw [Observation.mean, Nat.floor_natCast, hseg]
  simp_rw [he]
  rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  unfold hits
  push_cast
  field_simp

lemma count_joint (U m k : ℕ) (A : ℕ → Set ℕ) :
    joint (fun _ : Fin k ↦ 1) (fun j ↦ (j.val : ℤ))
      (fun j ↦ (observe (A j)).value (exp (T U))) (fun _ ↦ 1) (dyad m) =
    ((jointCount U k A (dyad m) : ℝ) : ℂ) := by
  let p := fun n ↦ ∀ j < k, Q U (n + j) ∈ A j
  have hval (n : ℕ) (hn : n ∈ dyad m) (j : Fin k) :
      (observe (A j)).value (exp (T U)) (lin 1 j.val n) =
        if Q U (n + j.val) ∈ A j then 1 else 0 := by
    have hp : n + j.val ≠ 0 := by have := (mem_Ioc.mp hn).1; omega
    have hl : lin 1 j.val n = n + j.val := by simp [lin]; omega
    rw [hl, Observation.value, positivePart, ite_eq_right hp]
    simp [observe, radical_rough]
  have hv (n : ℕ) (hn : n ∈ dyad m) :
      (1 : ℂ) * ∏ j : Fin k, (observe (A j)).value (exp (T U)) (lin 1 j.val n) =
        if p n then 1 else 0 := by
    rw [one_mul]
    by_cases ht : p n
    · rw [ite_eq_left ht]
      exact prod_eq_one (fun j _ ↦ (hval n hn j).trans (ite_eq_left (ht _ j.isLt)))
    rw [ite_eq_right ht]
    unfold p at ht
    push Not at ht
    obtain ⟨j, hj, h⟩ := ht
    exact prod_eq_zero (mem_univ (⟨j, hj⟩ : Fin k))
      ((hval n hn ⟨j, hj⟩).trans (ite_eq_right h))
  rw [joint, sum_congr rfl hv, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp [jointCount, p]

lemma scale_cut (d : ℝ) (hd : 0 < d) :
    ∀ᶠ U : ℕ in atTop, ∀ m : ℕ, m ≤ U → U*d ≤ m →
      0 < m ∧ exp ((log m)^((1 : ℝ)/100)) ≤ exp (T U) ∧ exp (T U) ≤ m := by
  filter_upwards [T_lim.eventually_ge_atTop 2, T_lim.eventually_ge_atTop (-log d),
    eventually_gt_atTop 0] with U ht hd' hu
  intro m hm hm'
  have hmp : 0 < (m : ℝ) := (by positivity : 0 < (U : ℝ)*d).trans_le hm'
  have hmp' := Nat.cast_pos.mp hmp
  refine ⟨hmp', exp_le_exp.mpr ?_, (le_log_iff_exp_le hmp).mp ?_⟩
  · apply Real.rpow_le_rpow (log_nonneg (by exact_mod_cast hmp')) _
      (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h := log_le_log hmp (Nat.cast_le.mpr hm)
    linarith [log_nonneg (show (1 : ℝ) ≤ U by exact_mod_cast hu)]
  have hl := log_le_log (by positivity) hm'
  rw [log_mul (by positivity) hd.ne'] at hl
  nlinarith [(log_lower hu ht).2]

end
end LR

open Finset Filter Real
open scoped Topology Classical

namespace LR
noncomputable section
open AffineElliott

lemma dyad_points (m : ℕ) : IntervalPoints m (2*(m : ℝ)) (dyad m) := by
  constructor
  · intro n hn
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
    exact ⟨Nat.cast_le.mpr hl.le, by exact_mod_cast hu⟩
  intro n hl hu
  exact mem_Ioc.mpr ⟨Nat.cast_lt.mp hl, by exact_mod_cast hu.le⟩

lemma mean_prod (U k m : ℕ) (hm : 0 < m) (A : ℕ → Set ℕ) :
    (∏ j : Fin k, (observe (A j)).mean m (exp (T U))) =
      (((∏ j ∈ range k, hits U m (A j) / m) : ℝ) : ℂ) := by
  rw [Finset.prod_range, Complex.ofReal_prod]
  exact prod_congr rfl fun _ _ ↦ mean_hits _ _ hm _

lemma abs_transfer {x z ε : ℝ} {m : ℕ} (hm : 0 < m)
    (h : ‖(x : ℂ) / m - ((2 * (m : ℝ) - m : ℝ) : ℂ) / m *
      cycle 1 (fun _ ↦ 1) * (z : ℂ)‖ ≤ ε) :
    |x - m * z| ≤ m * ε := by
  have hp : 0 < (m : ℝ) := by positivity
  have he : ((2 * (m : ℝ) - m : ℝ) : ℂ) / m = 1 := by
    rw [show 2 * (m : ℝ) - m = m by ring, Complex.ofReal_natCast, div_self (Nat.cast_ne_zero.mpr hm.ne')]
  rw [he, show cycle 1 (fun _ ↦ 1) = 1 by simp [cycle], one_mul, one_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  rw [show x - m*z = m * (x / m - z) by field_simp, abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left h hp.le

lemma dyadLaw_of_separate (h : Separate) : DyadLaw := by
  intro k hk d ε hd he
  have hf : Forms (fun _ : Fin k ↦ 1) (fun j ↦ (j.val : ℤ)) := by
    refine ⟨hk, fun _ ↦ one_pos, ?_⟩
    intro i j hij
    simp [beta] at hij
    exact Fin.ext hij
  have hw : Weight 1 (fun _ ↦ 1) := ⟨fun _ ↦ rfl, fun _ ↦ by simp⟩
  have ht := h (M := 1) (α := 1 / 100) hf one_pos (by norm_num) (by norm_num) he
  filter_upwards [(tendsto_exp_atTop.comp T_lim).eventually ht, scale_cut d hd]
    with U hU hs
  intro m hm hm' A
  obtain ⟨mp, hl, hu⟩ := hs m hm hm'
  have hi := hU ⟨0, hk⟩ m hu (fun _ ↦ exp (T U)) le_rfl (fun _ _ ↦ hl) (fun _ ↦ hu)
    (fun j ↦ observe (A j)) _ hw m (2*m) le_rfl (by linarith [(Nat.cast_pos (α := ℝ)).mpr mp])
    le_rfl (dyad m) (dyad_points m)
  rw [count_joint U m k A, mean_prod U k m mp A] at hi
  exact abs_transfer mp hi

end
end LR

namespace LR

theorem of_dyadLaw (h : DyadLaw) : OMA.S_oeis_a385812.Statement :=
  of_boxLaw (box_of_dyadLaw h)

theorem of_separate (h : Separate) : OMA.S_oeis_a385812.Statement :=
  of_dyadLaw (dyadLaw_of_separate h)

end LR
