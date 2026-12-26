import A385812.Specification

/-!
# Elementary estimates for the minimum rectangle semiperimeter

The full statement is attributed to Lai and Reinfeld in OEIS A385812.
The non-square assertion is independent of any asymptotic assumptions.
-/

open Finset Filter Real
open ArithmeticFunction hiding log id
open scoped Topology ArithmeticFunction.Omega

namespace LR
open OMA.S_oeis_a385812

noncomputable section
abbrev P := squarestSemiperimeter
abbrev seg (N : ℕ) := Icc 1 N

lemma pair_le {x y n : ℕ} (hn : 0 < n) (h : x * y = n) : P n ≤ x + y := by
  have dx : x ∣ n := ⟨_, h.symm⟩
  have hx := Nat.pos_of_dvd_of_pos dx hn
  refine Nat.sInf_le ⟨x, Nat.mem_divisors.mpr ⟨dx, hn.ne'⟩, ?_⟩
  rw [← h, Nat.mul_div_cancel_left _ hx]

lemma optimal {n : ℕ} (hn : 0 < n) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ a * b = n ∧ a + b = P n := by
  have h : {s : ℕ | ∃ a ∈ n.divisors, s = a + n / a}.Nonempty :=
    ⟨_, 1, Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩, rfl⟩
  obtain ⟨x, hx, he⟩ := Nat.sInf_mem h
  change P n = _ at he
  have hxy := Nat.mul_div_cancel' (Nat.mem_divisors.mp hx).1
  have xp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hx).1 hn
  have yp : 0 < n / x := Nat.pos_of_mul_pos_left (by rw [hxy]; exact hn)
  rcases le_total x (n / x) with hl | hl
  · exact ⟨x, n / x, xp, hl, hxy, he.symm⟩
  exact ⟨n / x, x, yp, hl, (mul_comm _ _).trans hxy, (add_comm _ _).trans he.symm⟩

lemma P_pos {n : ℕ} (hn : 0 < n) : 0 < P n := by
  obtain ⟨a, b, ha, -, -, h⟩ := optimal hn
  omega

lemma prime_term {p : ℕ} (hp : p.Prime) (hl : 5 ≤ p) : isTerm p := by
  obtain ⟨x, y, hx, hxy, h, e⟩ := optimal hp.pos
  have h₁ : x = 1 := by
    rcases hp.eq_one_or_self_of_dvd x ⟨y, h.symm⟩ with r | r
    · exact r
    nlinarith
  rw [h₁, one_mul] at h
  have ht : 2 ∣ p + 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨k + 1, by omega⟩
  have h₂ := pair_le (Nat.succ_pos p) (Nat.mul_div_cancel' ht)
  refine ⟨hp.pos, ?_⟩
  change P p > P (p + 1)
  change P (p + 1) ≤ 2 + (p + 1) / 2 at h₂
  omega

theorem nonsquare (n : ℕ) : ¬ IsSquare (a n) := by
  have inf : (Set.ofPred isTerm).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun k ↦ ?_
    obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (k + 5)
    exact ⟨p, prime_term hp (by omega), by omega⟩
  have h : isTerm (a n) := Nat.nth_mem_of_infinite inf n
  rintro ⟨r, hr⟩
  rw [hr] at h
  obtain ⟨x, y, -, -, hxy, e⟩ := optimal (Nat.succ_pos (r * r))
  have hl : x + y ≤ r + r := e.le.trans (h.2.le.trans (pair_le h.1 rfl))
  change x * y = r * r + 1 at hxy
  zify at hxy hl
  nlinarith [sq_nonneg ((x : ℤ) - y)]

lemma long_prime {a b : ℕ} (ha : 0 < a) (h : a + b = P (a * b))
    (hb : a ^ 2 < b) : b.Prime := by
  by_contra hnp
  have hb₁ : 1 < b := by nlinarith
  let r := b.minFac
  have hr : 1 < r := (Nat.minFac_prime hb₁.ne').one_lt
  obtain ⟨s, hs⟩ := Nat.minFac_dvd b
  change b = r * s at hs
  have rs : r ≤ s := by
    have hl : r ^ 2 ≤ b := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have has : a < s := by nlinarith
  have hu := pair_le (show 0 < a * b by positivity)
    (show (a * r) * s = a * b by rw [mul_assoc, ← hs])
  nlinarith

lemma P_mul_upper {d m : ℕ} (hd : 0 < d) (hm : 0 < m) : P (d * m) ≤ m * P d := by
  obtain ⟨x, y, hx, -, hxy, he⟩ := optimal hd
  have hu := pair_le (Nat.mul_pos hd hm)
    (show x * (y * m) = d * m by rw [← mul_assoc, hxy])
  rw [← he]
  nlinarith

lemma P_dvd {d n : ℕ} (hn : 0 < n) (h : d ∣ n) : P d ≤ P n := by
  have hd := Nat.pos_of_dvd_of_pos h hn
  obtain ⟨x, y, hx, hxy, hmul, he⟩ := optimal hn
  rw [← hmul] at h
  obtain ⟨r, s, hr, hs, hrs⟩ := Nat.dvd_mul.mp h
  have h₁ := Nat.le_of_dvd hx hr
  have h₂ := Nat.le_of_dvd (hx.trans_le hxy) hs
  exact (pair_le hd hrs).trans ((Nat.add_le_add h₁ h₂).trans he.le)

end
end LR

open Finset Filter Real
open ArithmeticFunction hiding log id
open scoped Topology ArithmeticFunction.Omega

namespace LR
open OMA.S_oeis_a385812

noncomputable section

lemma conv {N : ℕ} (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ seg N, ∑ d ∈ k.divisors, f d (k / d) =
    ∑ z ∈ (seg N ×ˢ seg N) with z.1 * z.2 ∈ seg N, f z.1 z.2 := by
  let t := (seg N ×ˢ seg N).filter (fun z ↦ z.1 * z.2 ∈ seg N)
  have hm : ∀ z ∈ t, z.1 * z.2 ∈ seg N := fun _ hz ↦ (mem_filter.mp hz).2
  rw [← sum_fiberwise_of_maps_to hm (fun z ↦ f z.1 z.2)]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← Nat.sum_divisorsAntidiagonal f,
    Nat.divisorsAntidiagonal_eq_prod_filter_of_le
      (show k ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hk).1) (mem_Icc.mp hk).2]
  apply sum_congr _ (fun _ _ ↦ rfl)
  ext z
  simp only [t, seg, mem_filter, mem_product, mem_Icc, mem_Ioc] at *
  omega

lemma conv_up {N : ℕ} {f : ℕ → ℕ → ℝ} (hf : ∀ a b, 0 ≤ f a b) :
    ∑ k ∈ seg N, ∑ d ∈ k.divisors, f d (k / d) ≤ ∑ a ∈ seg N, ∑ b ∈ seg N, f a b := by
  rw [conv f, ← sum_product']
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ hf _ _

lemma conv_lo {N : ℕ} {f : ℕ → ℕ → ℝ} (hf : ∀ a b, 0 ≤ f a b) :
    ∑ a ∈ seg N, ∑ b ∈ seg N, f a b ≤
    ∑ k ∈ seg (N ^ 2), ∑ d ∈ k.divisors, f d (k / d) := by
  rw [conv f, ← sum_product']
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ hf _ _)
  rintro ⟨i, j⟩ hij
  obtain ⟨hi, hj⟩ := mem_product.mp hij
  obtain ⟨hi, hn⟩ := mem_Icc.mp hi
  obtain ⟨hj, hm⟩ := mem_Icc.mp hj
  have hn' : N ≤ N ^ 2 := Nat.le_self_pow (by decide) _
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hi, hn.trans hn'⟩,
    mem_Icc.mpr ⟨hj, hm.trans hn'⟩⟩,
    mem_Icc.mpr ⟨Nat.mul_pos hi hj, (Nat.mul_le_mul hn hm).trans_eq (pow_two _).symm⟩⟩

lemma multiples (N d : ℕ) : ((seg N).filter (d ∣ ·)).card = N / d := by
  rw [← Nat.card_multiples']
  congr 1
  ext x
  simp only [seg, mem_filter, mem_Icc, mem_range]
  omega

lemma avg_divisors {N : ℕ} {g : ℕ → ℝ} (hg : ∀ d, 0 ≤ g d) :
    ∑ n ∈ seg N, ∑ d ∈ n.divisors, g d ≤ N * ∑ d ∈ seg N, g d / d := by
  have hsub (n : ℕ) (hn : n ∈ seg N) : n.divisors = (seg N).filter (· ∣ n) := by
    obtain ⟨hp, hb⟩ := mem_Icc.mp hn
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp, (Nat.le_of_dvd hp h.1).trans hb⟩,
      h.1⟩, fun h ↦ ⟨h.2, Nat.ne_of_gt hp⟩⟩
  calc
    _ = ∑ n ∈ seg N, ∑ d ∈ seg N, if d ∣ n then g d else 0 :=
      sum_congr rfl fun n hn ↦ by rw [hsub n hn, sum_filter]
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun d hd ↦ ?_
      rw [← sum_filter, sum_const, multiples, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right Nat.cast_div_le (hg d)).trans_eq (by ring)

def W (n : ℕ) : ℝ := 2 ^ Ω n
def w (n : ℕ) : ℝ := (W n)⁻¹
def F (n : ℕ) := ∑ d ∈ n.divisors, w d

lemma W_pos (n : ℕ) : 0 < W n := by unfold W; positivity
lemma w_nn (n : ℕ) : 0 ≤ w n := (inv_pos.mpr (W_pos n)).le
lemma F_nn (n : ℕ) : 0 ≤ F n := sum_nonneg (fun _ _ ↦ w_nn _)

lemma W_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : W (a * b) = W a * W b := by
  rw [W, W, W, cardFactors_mul ha.ne' hb.ne', pow_add]

lemma w_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : w (a * b) = w a * w b := by
  simp [w, W_mul ha hb, mul_comm]

lemma W_le {n : ℕ} (hn : 0 < n) : W n ≤ n := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => simp [W]
  | prime p hp =>
    rw [W, cardFactors_apply_prime hp, pow_one]
    exact_mod_cast hp.two_le
  | mul a b ha hb =>
    have hp := Nat.pos_of_mul_pos_right hn
    have hq := Nat.pos_of_mul_pos_left hn
    rw [W_mul hp hq, Nat.cast_mul]
    exact mul_le_mul (ha hp) (hb hq) (W_pos _).le (by positivity)

lemma divisors_le {n : ℕ} (hn : 0 < n) : (n.divisors.card : ℝ) ≤ W n := by
  unfold W
  norm_cast
  rw [Nat.card_divisors hn.ne', cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization, ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun x _ ↦ (n.factorization x).lt_two_pow_self)

lemma W_sqfree {n : ℕ} (hn : Squarefree n) : F n = (3 / 2 : ℝ) ^ Ω n := by
  rw [F, ← Nat.divisors_filter_squarefree_of_squarefree hn,
    Nat.sum_divisors_filter_squarefree hn.ne_zero, Nat.factors_eq]
  have hh : n.primeFactors.card = Ω n := by
    rw [← Nat.toFinset_factors, List.card_toFinset, hn.nodup_primeFactorsList.dedup]
    rfl
  change ∑ s ∈ n.primeFactors.powerset, w s.val.prod = _
  rw [← hh, show (3 / 2 : ℝ) = 2⁻¹ + 1 by norm_num, ← sum_pow_mul_eq_add_pow]
  refine sum_congr rfl fun s hs ↦ ?_
  have hp : ∀ p ∈ s, Nat.Prime p :=
    fun p h ↦ Nat.prime_of_mem_primeFactors (mem_powerset.mp hs h)
  have he : Ω s.val.prod = s.card := by
    have hnz : s.val.prod ≠ 0 :=
      Multiset.prod_ne_zero fun x ↦ (hp 0 x).ne_zero rfl
    rw [cardFactors_multiset_prod hnz, ← sum_eq_multiset_sum]
    exact (sum_congr rfl (fun p h ↦ cardFactors_apply_prime (hp p h))).trans (by simp)
  rw [w, W, he, inv_pow, one_pow, mul_one]

lemma reciprocal {N : ℕ} :
    (∑ d ∈ seg N, w d / d) ^ 2 ≤ 1 + 2 * log N := by
  calc
    _ = ∑ a ∈ seg N, ∑ b ∈ seg N, w a / a * (w b / b) := by
      rw [sq, sum_mul_sum]
    _ ≤ ∑ k ∈ seg (N ^ 2), ∑ d ∈ k.divisors, w d / d * (w (k / d) / ↑(k / d)) :=
      conv_lo (f := fun a b ↦ w a / a * (w b / b)) fun a b ↦
        mul_nonneg (div_nonneg (w_nn _) (by positivity)) (div_nonneg (w_nn _) (by positivity))
    _ ≤ ∑ k ∈ seg (N ^ 2), (k : ℝ)⁻¹ := by
      refine sum_le_sum fun k hk ↦ ?_
      have hk₀ : 0 < k := (mem_Icc.mp hk).1
      calc
        _ = ∑ _ ∈ k.divisors, w k / k := by
          refine sum_congr rfl fun d hd ↦ ?_
          have h := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
          have hp : 0 < d * (k / d) := by rwa [h]
          rw [div_mul_div_comm, ← Nat.cast_mul, ← w_mul (Nat.pos_of_mul_pos_right hp)
            (Nat.pos_of_mul_pos_left hp), h]
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, w, ← div_eq_mul_inv, ← one_div]
          exact div_le_div_of_nonneg_right
            ((div_le_one (W_pos _)).mpr (divisors_le hk₀)) (by positivity)
    _ ≤ _ := by
      have h := harmonic_le_one_add_log (N ^ 2)
      rw [harmonic_eq_sum_Icc, Rat.cast_sum, Nat.cast_pow, Real.log_pow] at h
      simpa only [Rat.cast_inv, Rat.cast_natCast, Nat.cast_ofNat] using h

end
end LR

open Finset Filter Real
open ArithmeticFunction hiding log id
open scoped Topology ArithmeticFunction.Omega

namespace LR
noncomputable section

def band (x h : ℝ) (d : ℕ) := x ≤ log d ∧ log d ≤ x + h

open scoped Classical

lemma strip {S : Finset ℕ} {x : ℝ} (hS : ∀ d ∈ S, 0 < d ∧ band x 1 d) :
    ∑ d ∈ S, Λ d / d ≤ 24 := by
  have hp := exp_pos x
  calc
    _ ≤ ∑ d ∈ S, Λ d / exp x := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd', h₁, -⟩ := hS d hd
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg hp
        ((le_log_iff_exp_le (by positivity : (0 : ℝ) < d)).mp h₁)
    _ ≤ Chebyshev.psi (exp (x + 1)) / exp x := by
      rw [← sum_div]
      apply div_le_div_of_nonneg_right _ hp.le
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ vonMangoldt_nonneg
      intro d hd
      obtain ⟨hd', -, h₂⟩ := hS d hd
      exact mem_Ioc.mpr ⟨hd', Nat.le_floor
        ((log_le_iff_le_exp (by positivity : (0 : ℝ) < d)).mp h₂)⟩
    _ ≤ _ := by
      rw [div_le_iff₀ hp]
      apply (Chebyshev.psi_le_const_mul_self (exp_pos _).le).trans
      rw [exp_add, mul_left_comm, mul_comm (exp x)]
      have h₁ : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h₂ : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
      exact mul_le_mul_of_nonneg_right (by nlinarith [exp_pos 1]) hp.le

lemma strips (k : ℕ) {S : Finset ℕ} {x : ℝ}
    (hS : ∀ d ∈ S, 0 < d ∧ band x k d) :
    ∑ d ∈ S, Λ d / d ≤ 24 * ((k : ℝ) + 1) := by
  induction k generalizing S with
  | zero =>
    simpa using strip (x := x) (S := S) fun d hd ↦ by
      obtain ⟨hp, h₁, h₂⟩ := hS d hd
      exact ⟨hp, h₁, h₂.trans (by norm_num)⟩
  | succ k ih =>
    let p := fun d : ℕ ↦ log d ≤ x + k
    have a := ih (S := S.filter p) fun d hd ↦ by
      obtain ⟨h, h'⟩ := mem_filter.mp hd
      obtain ⟨hp, h₁, -⟩ := hS d h
      exact ⟨hp, h₁, h'⟩
    have b := strip (S := S.filter (fun d ↦ ¬ p d)) (x := x + k) fun d hd ↦ by
      obtain ⟨h, h'⟩ := mem_filter.mp hd
      obtain ⟨hp, -, h₂⟩ := hS d h
      exact ⟨hp, (lt_of_not_ge h').le, by push_cast at h₂; linarith⟩
    rw [← sum_filter_add_sum_filter_not S p]
    push_cast
    linarith

lemma band_sum {S : Finset ℕ} {x h : ℝ} (hh : 0 ≤ h)
    (hS : ∀ d ∈ S, 0 < d ∧ band x h d) :
    ∑ d ∈ S, Λ d / d ≤ 24 * (h + 2) := by
  apply (strips ⌈h⌉₊ (S := S) (x := x) ?_).trans
  · linarith [Nat.ceil_lt_add_one hh]
  intro d hd
  obtain ⟨hp, h₁, h₂⟩ := hS d hd
  exact ⟨hp, h₁, h₂.trans (by linarith [Nat.le_ceil h])⟩

def target (S : Finset ℕ) (a b : ℕ) : ℝ :=
  if a * b ∈ S then (w a / a) * (Λ b / b) else 0

lemma target_nn (S : Finset ℕ) (a b : ℕ) : 0 ≤ target S a b := by
  unfold target
  split
  · exact mul_nonneg (div_nonneg (w_nn a) (by positivity))
      (div_nonneg vonMangoldt_nonneg (by positivity))
  rfl

lemma window_sum {N : ℕ} {S : Finset ℕ} {x h : ℝ} (hh : 0 ≤ h) (hs : S ⊆ seg N)
    (hx : ∀ d ∈ S, band x h d) :
    ∑ d ∈ S, w d / d * log d ≤ (∑ a ∈ seg N, w a / a) * (24 * (h + 2)) := by
  calc
    _ ≤ ∑ k ∈ S, ∑ a ∈ k.divisors, target S a (k / a) := by
      refine sum_le_sum fun k hk ↦ ?_
      have hk₀ : 0 < k := (mem_Icc.mp (hs hk)).1
      rw [← vonMangoldt_sum, ← Nat.sum_div_divisors k, mul_sum]
      refine sum_le_sum fun a ha ↦ ?_
      have e := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
      have hp : 0 < a * (k / a) := by rwa [e]
      have hw : w k ≤ w a := by
        have h₁ : w (k / a) ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        have h₂ := w_mul (Nat.pos_of_mul_pos_right hp) (Nat.pos_of_mul_pos_left hp)
        rw [e] at h₂
        rw [h₂]
        exact mul_le_of_le_one_right (w_nn _) h₁
      rw [target, ite_eq_left (e.symm ▸ hk), div_mul_div_comm, ← Nat.cast_mul, e,
        div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw vonMangoldt_nonneg)
        (by positivity)
    _ ≤ ∑ k ∈ seg N, ∑ a ∈ k.divisors, target S a (k / a) :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ target_nn _ _ _)
    _ ≤ ∑ a ∈ seg N, ∑ b ∈ seg N, target S a b := conv_up (target_nn S)
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun a ha ↦ ?_
      simp only [target, ← sum_filter, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (w_nn _) (by positivity))
      apply band_sum (x := x - log a) hh
      intro b hb
      obtain ⟨hb, hs'⟩ := mem_filter.mp hb
      have ha₀ : 0 < a := (mem_Icc.mp ha).1
      have hb₀ : 0 < b := (mem_Icc.mp hb).1
      have e := hx (a * b) hs'
      rw [band, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at e
      exact ⟨hb₀, by linarith [e.1], by linarith [e.2]⟩

end
end LR

open Finset Filter Real
open ArithmeticFunction hiding log id
open scoped Topology ArithmeticFunction.Omega Classical

namespace LR
noncomputable section

def T (N : ℕ) : ℝ := (1 + 2 * log N) ^ ((1 : ℝ) / 100)

theorem T_lim : Tendsto T atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
    (tendsto_atTop_add_const_left _ 1 ((tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 2)))

lemma T_eq {N : ℕ} (hN : 0 < N) : T N ^ 100 = 1 + 2 * log N := by
  have hp := log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  unfold T
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma rec_le {N : ℕ} (hN : 0 < N) (ht : 2 ≤ T N) :
    (∑ a ∈ seg N, w a / a) ≤ T N ^ 50 := by
  have hp : 0 < T N := by linarith
  have he : (T N ^ 50) ^ 2 = 1 + 2 * log N := by rw [← pow_mul]; exact T_eq hN
  exact le_of_sq_le_sq (by rw [he]; exact reciprocal) (by positivity)

lemma log_lower {N : ℕ} (hN : 0 < N) (ht : 2 ≤ T N) :
    T N ^ 100 / 4 ≤ log N ∧ 4 * T N ^ 2 ≤ log N := by
  have hp : 0 < T N := by linarith
  have h₁ := pow_le_pow_right₀ (by linarith : 1 ≤ T N) (by decide : 6 ≤ 100)
  have h₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ht 4
  have h₃ : 16 * T N ^ 2 ≤ T N ^ 6 := by
    norm_num at h₂
    exact (mul_le_mul_of_nonneg_right h₂ (sq_nonneg (T N))).trans_eq (by ring)
  constructor <;> nlinarith only [h₁, h₃, T_eq hN, pow_le_pow_left₀
    (by norm_num : (0 : ℝ) ≤ 2) ht 2]

def small (t : ℝ) (n : ℕ) :=
  ∑ d ∈ n.divisors, if log d ≤ t then Λ d else 0

def good (N n : ℕ) : Prop :=
  (N : ℝ) ≤ n * T N ∧ F n ≤ T N ^ 51 ∧
  (∀ q : ℕ, q ^ 2 ∣ n → (q : ℝ) ≤ T N) ∧ small (T N) n ≤ T N ^ 2

def bad (N : ℕ) := (seg N).filter (fun n ↦ ¬ good N n)

lemma small_nn (t : ℝ) (n : ℕ) : 0 ≤ small t n := by
  exact sum_nonneg fun _ _ ↦ ite_nonneg vonMangoldt_nonneg le_rfl

lemma small_sum {N : ℕ} (ht : 2 ≤ T N) :
    ∑ n ∈ seg N, small (T N) n ≤ N * (48 * T N) := by
  apply (avg_divisors (g := fun d ↦ if log d ≤ T N then Λ d else 0)
    (fun _ ↦ ite_nonneg vonMangoldt_nonneg le_rfl)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [ite_div, zero_div, ← sum_filter]
  apply (band_sum (x := 0) (h := T N) (by linarith) ?_).trans (by linarith)
  intro d hd
  obtain ⟨hd, h⟩ := mem_filter.mp hd
  have hp : 0 < d := (mem_Icc.mp hd).1
  exact ⟨hp, log_nonneg (by exact_mod_cast hp), by simpa using h⟩

lemma markov {N : ℕ} {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {u : ℝ} (hu : 0 < u) :
    (((seg N).filter (fun n ↦ u < f n)).card : ℝ) ≤ (∑ n ∈ seg N, f n) / u := by
  rw [le_div_iff₀ hu]
  calc
    _ = ∑ _ ∈ (seg N).filter (fun n ↦ u < f n), u := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ (seg N).filter (fun n ↦ u < f n), f n :=
      sum_le_sum fun _ hn ↦ (mem_filter.mp hn).2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ hf _)

lemma bad_small {N : ℕ} (ht : 2 ≤ T N) :
    (((seg N).filter (fun n ↦ T N ^ 2 < small (T N) n)).card : ℝ) ≤ 48 * (N / T N) := by
  have hp : 0 < T N := by linarith
  apply (markov (small_nn (T N)) (by positivity)).trans
  apply (div_le_div_of_nonneg_right (small_sum ht) (by positivity)).trans
  exact le_of_eq (by field_simp)

lemma bad_F {N : ℕ} (hN : 0 < N) (ht : 2 ≤ T N) :
    (((seg N).filter (fun n ↦ T N ^ 51 < F n)).card : ℝ) ≤ N / T N := by
  have hp : 0 < T N := by linarith
  apply (markov F_nn (by positivity)).trans
  have h := (avg_divisors (N := N) w_nn).trans
    (mul_le_mul_of_nonneg_left (rec_le hN ht) (Nat.cast_nonneg N))
  exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ T N ^ 51)).trans_eq
    (by field_simp)

lemma bad_size {N : ℕ} (ht : 2 ≤ T N) :
    (((seg N).filter (fun n : ℕ ↦ n * T N < (N : ℝ))).card : ℝ) ≤ N / T N := by
  have hp : 0 < T N := by linarith
  have h : (seg N).filter (fun n : ℕ ↦ n * T N < (N : ℝ)) ⊆ seg ⌊N / T N⌋₊ := by
    intro n hn
    obtain ⟨hn, h⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1, Nat.le_floor ((le_div_iff₀ hp).mpr h.le)⟩
  have hc := card_le_card h
  simp only [seg, Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))

lemma sq_bad {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ N in atTop,
    (((seg N).filter (fun n ↦ ∃ q : ℕ, q ^ 2 ∣ n ∧ T N < (q : ℝ))).card : ℝ) ≤ N * δ := by
  obtain ⟨B, hB⟩ := summable_iff_vanishing_norm.mp
    (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)) δ hδ
  filter_upwards [(eventually_all_finset B).mpr
    (fun q _ ↦ T_lim.eventually_ge_atTop (q : ℝ))] with N hN
  let J := (seg N).filter (fun q : ℕ ↦ T N < (q : ℝ))
  have hd : Disjoint J B := by
    refine disjoint_left.mpr fun q hq hb ↦ ?_
    exact (mem_filter.mp hq).2.not_ge (hN q hb)
  have hs : (seg N).filter (fun n ↦ ∃ q : ℕ, q ^ 2 ∣ n ∧ T N < (q : ℝ)) ⊆
      J.biUnion fun q ↦ (seg N).filter (q ^ 2 ∣ ·) := by
    intro n hn
    obtain ⟨hn, q, hq, ht⟩ := mem_filter.mp hn
    have h₁ := Nat.le_of_dvd (mem_Icc.mp hn).1 hq
    have h₂ := Nat.pos_of_dvd_of_pos hq (mem_Icc.mp hn).1
    have h₃ : q ∈ seg N := mem_Icc.mpr ⟨by nlinarith, by nlinarith [(mem_Icc.mp hn).2]⟩
    exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨h₃, ht⟩, mem_filter.mpr ⟨hn, hq⟩⟩
  have hi := hB J hd
  rw [Real.norm_eq_abs] at hi
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans hi.le) (Nat.cast_nonneg N))
  rw [Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro q hq
  rw [multiples, mul_one_div, ← Nat.cast_pow]
  exact Nat.cast_div_le

lemma bad_small_eventually {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ((bad N).card : ℝ) ≤ N * δ := by
  filter_upwards [sq_bad (half_pos hδ), T_lim.eventually_ge_atTop 2,
    T_lim.eventually_ge_atTop (100 / δ), eventually_gt_atTop 0] with N hs ht he hN
  have hsub : bad N ⊆
      ((seg N).filter (fun n : ℕ ↦ n * T N < (N : ℝ))) ∪
      ((seg N).filter (fun n ↦ T N ^ 51 < F n)) ∪
      ((seg N).filter (fun n ↦ ∃ q : ℕ, q ^ 2 ∣ n ∧ T N < (q : ℝ))) ∪
      ((seg N).filter (fun n ↦ T N ^ 2 < small (T N) n)) := by
    intro n hn
    simp only [bad, good, mem_filter, mem_union] at hn ⊢
    push Not at hn
    grind
  have h₁ {A B C D : Finset ℕ} :
      ((A ∪ B ∪ C ∪ D).card : ℝ) ≤ A.card + B.card + C.card + (D.card : ℝ) := by
    norm_cast
    exact (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
  have hp : 0 < T N := by linarith
  have hb : 50 * ((N : ℝ) / T N) ≤ N * (δ / 2) := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hδ).mp he) (Nat.cast_nonneg (α := ℝ) N)]
  exact ((Nat.cast_le.mpr (card_le_card hsub)).trans h₁).trans
    (by linarith [bad_size ht, bad_F hN ht, bad_small ht])

end
end LR

open Finset Filter Real
open ArithmeticFunction hiding log id
open scoped Topology ArithmeticFunction.Omega Classical

namespace LR
noncomputable section

def Q (N n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ T N < log p), p

lemma Q_dvd (N n : ℕ) : Q N n ∣ n :=
  (prod_dvd_prod_of_subset _ _ (fun x : ℕ ↦ x) (filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd n)

lemma Q_pos {N n : ℕ} (hn : 0 < n) : 0 < Q N n := Nat.pos_of_dvd_of_pos (Q_dvd N n) hn

lemma good_log {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (ht : 2 ≤ T N) (hg : good N n) :
    log N - T N ≤ log n := by
  have ht' : 0 < T N := by linarith
  have h := log_le_log (by positivity) hg.1
  rw [Real.log_mul (by positivity) ht'.ne'] at h
  linarith [log_le_self ht'.le]

lemma product_log {A : Finset ℕ} (hp : ∀ p ∈ A, 0 < p) :
    log (∏ p ∈ A, p : ℕ) = ∑ p ∈ A, log p := by
  rw [Nat.cast_prod, log_prod]
  intro p h
  exact Nat.cast_ne_zero.mpr (hp p h).ne'

lemma Q_approx {N n : ℕ} (hn : 0 < n) (ht : 2 ≤ T N) (hg : good N n) :
    log n ≤ log (Q N n) + 2 * T N ^ 2 := by
  obtain ⟨a, q, ha, hq, h, hsq⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hd : a ∣ n := ⟨q ^ 2, h.symm.trans (mul_comm _ _)⟩
  have hq' := hg.2.2.1 q ⟨a, h.symm⟩
  let S := n.primeFactors.filter fun p : ℕ ↦ ¬ (T N < log p)
  have hs : ∑ p ∈ S, log p ≤ small (T N) n := by
    have hsub : S ⊆ n.divisors :=
      fun p hp ↦ Nat.mem_divisors.mpr
        ⟨(Nat.mem_primeFactors.mp (mem_filter.mp hp).1).2.1, hn.ne'⟩
    calc
      _ = ∑ p ∈ S, if log p ≤ T N then Λ p else 0 :=
        sum_congr rfl fun p h ↦ by
          obtain ⟨hp, hl⟩ := mem_filter.mp h
          rw [ite_eq_left (le_of_not_gt hl), vonMangoldt_apply_prime (Nat.prime_of_mem_primeFactors hp)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ ite_nonneg vonMangoldt_nonneg le_rfl)
  have h₁ : a ∣ Q N n * ∏ p ∈ S, p := by
    have hprod := prod_dvd_prod_of_subset _ _ (fun x : ℕ ↦ x) (Nat.primeFactors_mono hd hn.ne')
    rw [Nat.prod_primeFactors_of_squarefree hsq] at hprod
    unfold Q S
    rw [prod_filter_mul_prod_filter_not]
    exact hprod
  have hs₀ : ∀ p ∈ S, 0 < p :=
    fun p hp ↦ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
  have hsp := prod_pos hs₀
  have hqp := Q_pos (N := N) hn
  have h₂ := log_le_log (by positivity : (0 : ℝ) < a)
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos hqp hsp) h₁))
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity), product_log hs₀] at h₂
  have h₃ := congrArg (fun m : ℕ ↦ log m) h
  rw [Nat.cast_mul, Nat.cast_pow, log_mul (by positivity) (by positivity), Real.log_pow] at h₃
  norm_num at h₃
  nlinarith [hg.2.2.2, log_le_self (Nat.cast_nonneg (α := ℝ) q)]

lemma Q_rectangle {N n : ℕ} (hn : 0 < n) (ht : 2 ≤ T N) (hg : good N n) :
    log (P (Q N n)) ≤ log (P n) ∧ log (P n) ≤ log (P (Q N n)) + 2 * T N ^ 2 := by
  have hd := Q_dvd N n
  have hq := Q_pos (N := N) hn
  have hqp := P_pos hq
  have hp := P_pos hn
  refine ⟨log_le_log (by positivity) (Nat.cast_le.mpr (P_dvd hn hd)), ?_⟩
  have hx := Q_approx hn ht hg
  obtain ⟨m, hm⟩ := hd
  have hm' : 0 < m := Nat.pos_of_mul_pos_left (by rw [← hm]; exact hn : 0 < Q N n * m)
  have hu : P n ≤ m * P (Q N n) := by
    exact (congrArg P hm).le.trans (P_mul_upper hq hm')
  have h₁ := log_le_log (by positivity : (0 : ℝ) < P n) (Nat.cast_le.mpr hu)
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at h₁
  have h₂ := congrArg (fun m : ℕ ↦ log m) hm
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at h₂
  linarith

lemma good_weight {N n : ℕ} (hn : 0 < n) (ht : 2 ≤ T N) (hg : good N n) :
    W n ≤ (T N ^ 46) ^ 2 := by
  obtain ⟨a, q, ha, hq, h, hsq⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hd : a ∣ n := ⟨q ^ 2, h.symm.trans (mul_comm _ _)⟩
  have hq' := hg.2.2.1 q ⟨a, h.symm⟩
  have he : (3 / 2 : ℝ) ^ Ω a ≤ T N ^ 51 := by
    rw [← W_sqfree hsq]
    exact (sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd hn.ne' hd)
      fun _ _ _ ↦ w_nn _).trans hg.2.1
  have ht' : 1 ≤ T N := by linarith
  have hw : W a ≤ T N ^ 90 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
    calc
      _ = ((2 : ℝ) ^ 4) ^ Ω a := by rw [W, ← pow_mul, mul_comm (Ω a), pow_mul]
      _ ≤ (((3 / 2 : ℝ) ^ 7) ^ Ω a) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = ((3 / 2 : ℝ) ^ Ω a) ^ 7 := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (T N ^ 51) ^ 7 := pow_le_pow_left₀ (by positivity) he _
      _ ≤ (T N ^ 90) ^ 4 := by
        rw [← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ ht' (by decide)
  rw [← h, W_mul (by positivity) ha, sq q, W_mul hq hq]
  have hh := (W_le hq).trans hq'
  calc
    _ ≤ T N * T N * T N ^ 90 :=
      mul_le_mul (mul_self_le_mul_self (W_pos q).le hh) hw (W_pos _).le (by positivity)
    _ = _ := by ring

lemma light_side {N n a b : ℕ} (hn : 0 < n) (ht : 2 ≤ T N) (hg : good N n)
    (ha : 0 < a) (hab : a ≤ b) (hp : a * b = n) (he : a + b = P n) :
    (W a ≤ T N ^ 46 ∧ n ≤ a ^ 3) ∨ (W b ≤ T N ^ 46 ∧ n ≤ b ^ 3) := by
  have hb := ha.trans_le hab
  have h₁ : 1 ≤ T N := by linarith
  have h₂ : n ≤ b ^ 3 := by
    nlinarith [Nat.mul_le_mul_right b hab, Nat.pow_le_pow_right hb (show 2 ≤ 3 by decide)]
  by_cases h : b ≤ a ^ 2
  · have hw := good_weight hn ht hg
    rw [← hp, W_mul ha hb] at hw
    rcases le_or_gt (W a) (T N ^ 46) with hl | hl
    · exact Or.inl ⟨hl, by nlinarith [Nat.mul_le_mul_left a h]⟩
    refine Or.inr ⟨le_of_not_gt fun hb' ↦ ?_, h₂⟩
    apply hw.not_gt
    rw [sq]
    exact mul_lt_mul hl hb'.le (by positivity) (W_pos _).le
  · have hprime := long_prime ha (he.trans (congrArg P hp).symm) (lt_of_not_ge h)
    right
    rw [W, cardFactors_apply_prime hprime, pow_one]
    exact ⟨ht.trans (le_self_pow₀ h₁ (by decide)), h₂⟩

end
end LR

open Finset Filter Real
open ArithmeticFunction hiding log id
open scoped Topology ArithmeticFunction.Omega Classical

namespace LR
noncomputable section

def sides (N : ℕ) (x : ℝ) :=
  (seg N).filter fun d : ℕ ↦
    W d ≤ T N ^ 46 ∧ T N ^ 100 / 24 ≤ log d ∧ band x (10 * T N ^ 2) d

def many (N : ℕ) (x : ℝ) :=
  (sides N x).biUnion fun d ↦ (seg N).filter (d ∣ ·)

set_option maxRecDepth 4096 in
lemma sides_sum {N : ℕ} (hN : 0 < N) (ht : 2 ≤ T N) (x : ℝ) :
    (∑ d ∈ sides N x, 1 / (d : ℝ)) ≤ 7000 / T N := by
  have tp : 0 < T N := by linarith
  have hlo : 1 ≤ T N ^ 2 := by nlinarith
  have hw := window_sum (h := 10 * T N ^ 2) (x := x) (S := sides N x) (N := N)
    (by positivity) (filter_subset _ _) (fun _ hd ↦ (mem_filter.mp hd).2.2.2)
  apply le_of_mul_le_mul_right _ (show 0 < T N ^ 100 / 24 by positivity)
  calc
    _ ≤ (∑ d ∈ sides N x, w d / d * log d) * T N ^ 46 := by
      rw [sum_mul, sum_mul]
      refine sum_le_sum fun d hd ↦ ?_
      obtain ⟨hp, hd₁, hd₂, -⟩ := mem_filter.mp hd
      have hl : 1 ≤ w d * T N ^ 46 := by
        rw [w, inv_mul_eq_div, le_div_iff₀ (W_pos _), one_mul]
        exact hd₁
      calc
        _ ≤ w d * T N ^ 46 / d * log d := by
          exact mul_le_mul (div_le_div_of_nonneg_right hl (by positivity)) hd₂ (by positivity)
            (div_nonneg (mul_nonneg (w_nn _) (by positivity)) (by positivity))
        _ = _ := by ring
    _ ≤ (T N ^ 50 * (24 * (12 * T N ^ 2))) * T N ^ 46 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hw.trans (mul_le_mul (rec_le hN ht)
        (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (by positivity) (by positivity))
    _ = 288 * T N ^ 98 := by ring
    _ ≤ 7000 / T N * (T N ^ 100 / 24) := by
      field_simp
      linarith

lemma many_le {N : ℕ} (hN : 0 < N) (ht : 2 ≤ T N) (x : ℝ) :
    ((many N x).card : ℝ) ≤ N * (7000 / T N) := by
  unfold many
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (sides_sum hN ht x) (Nat.cast_nonneg N))
  rw [Nat.cast_sum, mul_sum]
  exact sum_le_sum fun d _ ↦ by rw [multiples, mul_one_div]; exact Nat.cast_div_le

def score (N n : ℕ) := log (P (Q N n))

set_option maxRecDepth 4096 in
lemma typical_side {N n d : ℕ} (hN : 0 < N) (ht : 2 ≤ T N)
    (hn : 0 < n) (hb : n ≤ N) (hg : good N n) (hd : d ∣ n) (hw : W d ≤ T N ^ 46)
    (hl : n ≤ d ^ 3) (x : ℝ) (hx : band x (10 * T N ^ 2) d) : n ∈ many N x := by
  have hp := Nat.pos_of_dvd_of_pos hd hn
  have he := log_le_log (by positivity : (0 : ℝ) < n) (Nat.cast_le.mpr hl)
  rw [Nat.cast_pow, Real.log_pow] at he
  push_cast at he
  have hs := log_lower hN ht
  have h₁ : T N ^ 100 / 24 ≤ log d := by nlinarith [good_log hN hn ht hg]
  have hr : d ∈ sides N x :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, (Nat.le_of_dvd hn hd).trans hb⟩, hw, h₁, hx⟩
  exact mem_biUnion.mpr ⟨d, hr, mem_filter.mpr ⟨mem_Icc.mpr ⟨hn, hb⟩, hd⟩⟩

lemma typical_cover {N n : ℕ} (hN : 0 < N) (ht : 2 ≤ T N)
    (hn : 0 < n) (hb : n ≤ N) (hg : good N n)
    {x : ℝ} (hx : x ≤ score N n) (hy : score N n ≤ x + 2 * T N ^ 2) :
    n ∈ many N (log N - x - 5 * T N ^ 2) ∪ many N (x - 1) := by
  obtain ⟨a, b, ha, hab, hp, he⟩ := optimal hn
  have hb' := ha.trans_le hab
  have he₁ : log b ≤ log (P n) :=
    log_le_log (by positivity) (by exact_mod_cast (show b ≤ P n by omega))
  have hpn := P_pos hn
  have he₂ : log (P n) ≤ 1 + log b := by
    have h := log_le_log (by positivity : (0 : ℝ) < P n)
      (Nat.cast_le.mpr (show P n ≤ 2 * b by omega))
    rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)] at h
    linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  obtain ⟨hl, hu⟩ := Q_rectangle hn ht hg
  unfold score at hx hy
  have ha' := congrArg (fun m : ℕ ↦ log m) hp
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at ha'
  have hn' := log_le_log (by positivity : (0 : ℝ) < n) (Nat.cast_le.mpr hb)
  rw [mem_union]
  rcases light_side hn ht hg ha hab hp he with ⟨hw, h₁⟩ | ⟨hw, h₁⟩
  · left
    apply typical_side hN ht hn hb hg ⟨b, hp.symm⟩ hw h₁
    constructor <;> nlinarith [good_log hN hn ht hg]
  · right
    apply typical_side hN ht hn hb hg ⟨a, hp.symm.trans (mul_comm _ _)⟩ hw h₁
    constructor <;> nlinarith

def narrow (N : ℕ) (x : ℝ) :=
  (seg N).filter (fun n ↦ x ≤ score N n ∧ score N n ≤ x + 2 * T N ^ 2)

theorem thin {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ x, ((narrow N x).card : ℝ) ≤ N * ε := by
  filter_upwards [eventually_gt_atTop 0, T_lim.eventually_ge_atTop 2,
    T_lim.eventually_ge_atTop (28000 / ε), bad_small_eventually (half_pos hε)]
    with N hN ht hu hb
  intro x
  let y := log N - x - 5 * T N ^ 2
  have hs : narrow N x ⊆ bad N ∪ (many N y ∪ many N (x - 1)) := by
    intro n hn
    obtain ⟨hn, hx, hx'⟩ := mem_filter.mp hn
    by_cases hg : good N n
    · exact mem_union_right _ (typical_cover hN ht (mem_Icc.mp hn).1 (mem_Icc.mp hn).2 hg hx hx')
    exact mem_union_left _ (mem_filter.mpr ⟨hn, hg⟩)
  have ht' : 0 < T N := by linarith
  have h₁ : 7000 / T N ≤ ε / 4 := by
    rw [div_le_iff₀ ht']
    linarith [(div_le_iff₀ hε).mp hu]
  have h₂ : ((narrow N x).card : ℝ) ≤
      (bad N).card + (many N y).card + ((many N (x - 1)).card : ℝ) := by
    norm_cast
    rw [Nat.add_assoc]
    exact (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  linarith [many_le hN ht y, many_le hN ht (x - 1),
    mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) N)]

end
end LR

open Finset Filter Real
open scoped Topology Classical

namespace LR
noncomputable section

lemma seg_card (N : ℕ) : (seg N).card = N := by simp [seg, Nat.card_Icc]

def lower (N : ℕ) (x : ℝ) := (seg N).filter fun n ↦ score N n < x
def upto (N : ℕ) (x : ℝ) := (seg N).filter fun n ↦ score N n ≤ x

lemma boundary {N : ℕ} (hN : 0 < N) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ N) :
    ∃ x : ℝ, ((lower N x).card : ℝ) ≤ p ∧ p ≤ (upto N x).card := by
  let L := (seg N).image (score N)
  have hL : L.Nonempty := ⟨score N N, mem_image.mpr ⟨N, mem_Icc.mpr ⟨hN, le_rfl⟩, rfl⟩⟩
  let A := L.filter fun x ↦ p ≤ (upto N x).card
  have hA : A.Nonempty := by
    have he : upto N (L.max' hL) = seg N := by
      apply filter_true_of_mem
      intro n hn
      exact Finset.le_max' _ _ (mem_image.mpr ⟨n, hn, rfl⟩)
    exact ⟨_, mem_filter.mpr ⟨max'_mem _ hL, by rwa [he, seg_card]⟩⟩
  let x := A.min' hA
  refine ⟨x, ?_, (mem_filter.mp (min'_mem _ hA)).2⟩
  by_contra! h
  have hB : ((lower N x).image (score N)).Nonempty :=
    (card_pos.mp (show 0 < (lower N x).card by exact_mod_cast hp.trans_lt h)).image _
  let y := ((lower N x).image (score N)).max' hB
  obtain ⟨n, hn, hy⟩ := mem_image.mp (max'_mem _ hB)
  have hlt : y < x := lt_of_eq_of_lt hy.symm (mem_filter.mp hn).2
  have hs : lower N x ⊆ upto N y := by
    intro m hm
    exact mem_filter.mpr ⟨(mem_filter.mp hm).1, le_max' _ _ (mem_image.mpr ⟨m, hm, rfl⟩)⟩
  have hm : y ∈ A := mem_filter.mpr ⟨mem_image.mpr ⟨n, (mem_filter.mp hn).1, hy⟩,
    h.le.trans (Nat.cast_le.mpr (card_le_card hs))⟩
  exact hlt.not_ge (min'_le _ _ hm)

def bin (N : ℕ) (z : ℕ → ℝ) (i : ℕ) : Set ℕ :=
  {d | z i + 2 * T N ^ 2 < log (P d) ∧ log (P d) ≤ z (i + 1)}

def marked (N : ℕ) (A : Set ℕ) := (seg N).filter fun n ↦ Q N n ∈ A

def enough (N J : ℕ) (A : ℕ → Set ℕ) (q : ℝ) :=
  (∀ i < J, N * q ≤ ((marked N (A i)).card : ℝ)) ∧
  (∀ i j : ℕ, i < j → j < J → ∀ m n : ℕ, m ∈ seg N → n ∈ seg N →
     good N m → good N n → Q N m ∈ A i → Q N n ∈ A j → P m < P n)

lemma bins {N J : ℕ} {q : ℝ} (hN : 0 < N) (ht : 2 ≤ T N) (hJ : 0 < J)
    (hw : ∀ x, ((narrow N x).card : ℝ) ≤ N * (1 / (J : ℝ) - q)) :
    ∃ A, enough N J A q := by
  let p (i : ℕ) := (min i J : ℕ) * (N : ℝ) / J
  have hJ' : 0 < (J : ℝ) := by positivity
  have hbd (i : ℕ) : 0 ≤ p i ∧ p i ≤ (N : ℝ) := by
    unfold p
    refine ⟨by positivity, (div_le_iff₀ hJ').mpr ?_⟩
    rw [mul_comm (N : ℝ)]
    gcongr
    exact min_le_right _ _
  choose z hz using fun i ↦ boundary hN (p i) (hbd i).1 (hbd i).2
  have hmono {i j : ℕ} (hi : i ≤ j) (hj : j ≤ J) : z i ≤ z j := by
    rcases hi.eq_or_lt with e | h
    · exact e ▸ le_rfl
    by_contra! hl
    have hs : upto N (z j) ⊆ lower N (z i) := by
      intro n hn
      exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.trans_lt hl⟩
    have he := (hz j).2.trans ((Nat.cast_le.mpr (card_le_card hs)).trans (hz i).1)
    have hp : p i < p j := by
      unfold p
      rw [min_eq_left (hi.trans hj), min_eq_left hj]
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (by positivity)) hJ'
    exact hp.not_ge he
  refine ⟨bin N z, ?_, ?_⟩
  · intro i hi
    have hs : upto N (z (i + 1)) ⊆ lower N (z i) ∪ narrow N (z i) ∪
        marked N (bin N z i) := by
      intro n hn
      obtain ⟨hn, hx⟩ := mem_filter.mp hn
      rcases lt_or_ge (score N n) (z i) with h | h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn, h⟩))
      rcases le_or_gt (score N n) (z i + 2 * T N ^ 2) with h₁ | h₁
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn, h, h₁⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨hn, h₁, hx⟩)
    have hc := (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have hv := (hz (i + 1)).2.trans (Nat.cast_le.mpr hc)
    push_cast at hv
    have he : p (i + 1) = p i + N * (1 / (J : ℝ)) := by
      unfold p
      rw [min_eq_left hi, min_eq_left hi.le, Nat.cast_add, Nat.cast_one]
      ring
    linarith only [hv, he, (hz i).1, hw (z i)]
  · intro i j hi hj m n hm hn hgm hgn h₁ h₂
    have hm' : 0 < m := (mem_Icc.mp hm).1
    have hn' : 0 < n := (mem_Icc.mp hn).1
    have hl := hmono (show i + 1 ≤ j from hi) hj.le
    have hu := Q_rectangle hm' ht hgm
    have hv := Q_rectangle hn' ht hgn
    have hpm := P_pos hm'
    have hpn := P_pos hn'
    have ho : log (P m) < log (P n) :=
      hu.2.trans_lt ((add_le_add_left (h₁.2.trans hl) _).trans_lt (h₂.1.trans_le hv.1))
    exact Nat.cast_lt.mp ((Real.log_lt_log_iff (by positivity) (by positivity)).mp ho)

end
end LR

open Finset Filter Real
open scoped Topology Classical

namespace LR
open OMA.S_oeis_a385812
noncomputable section

def trials (N k : ℕ) (A : ℕ → Set ℕ) :=
  (seg N).filter fun n ↦ ∀ j < k, n + j ≤ N ∧ Q N (n + j) ∈ A j

def usable (N k : ℕ) (A : ℕ → Set ℕ) :=
  (seg N).filter fun n ↦ ∀ j < k,
    n + j ∈ seg N ∧ good N (n + j) ∧ Q N (n + j) ∈ A j

/-- The only analytic input. Each site accepts at least a fixed proportion q
of the squarefree rough parts on the prefix. The tests may vary with N. -/
def BoxLaw : Prop :=
  ∀ k : ℕ, 0 < k → ∀ q r : ℝ, 0 < q → r < q ^ k →
    ∀ᶠ N : ℕ in atTop, ∀ A : ℕ → Set ℕ,
      (∀ j < k, N * q ≤ ((marked N (A j)).card : ℝ)) →
      N * r ≤ ((trials N k A).card : ℝ)

lemma unusable (N k : ℕ) (A : ℕ → Set ℕ) :
    (trials N k A).card ≤ (usable N k A).card + k * (bad N).card := by
  let E := fun j ↦ (seg N).filter (fun n ↦ n + j ∈ bad N)
  have he (j : ℕ) : (E j).card ≤ (bad N).card := by
    exact card_le_card_of_injOn (· + j) (fun _ h ↦ (mem_filter.mp h).2)
      (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
  have h₁ : trials N k A ⊆ usable N k A ∪ (range k).biUnion E := by
    intro n hn
    obtain ⟨hn, ha⟩ := mem_filter.mp hn
    have hs (j : ℕ) (hj : j < k) : n + j ∈ seg N :=
      mem_Icc.mpr ⟨(mem_Icc.mp hn).1.trans (Nat.le_add_right n j), (ha j hj).1⟩
    rw [mem_union]
    by_cases hg : ∀ j < k, good N (n + j)
    · exact Or.inl (mem_filter.mpr ⟨hn, fun j hj ↦ ⟨hs j hj, hg j hj, (ha j hj).2⟩⟩)
    push Not at hg
    obtain ⟨j, hj, hg⟩ := hg
    exact Or.inr (mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_filter.mpr
      ⟨hn, mem_filter.mpr ⟨hs j hj, hg⟩⟩⟩)
  apply (card_le_card h₁).trans ((card_union_le _ _).trans (Nat.add_le_add_left _ _))
  exact card_biUnion_le.trans ((sum_le_sum (fun i _ ↦ he i)).trans_eq
    (by simp [sum_const]))

lemma law_good (h : BoxLaw) {k : ℕ} (hk : 0 < k) {q r : ℝ} (hq : 0 < q) (hr : r < q ^ k) :
    ∀ᶠ N in atTop, ∀ A : ℕ → Set ℕ, (∀ j < k, N * q ≤ ((marked N (A j)).card : ℝ)) →
      N * r ≤ ((usable N k A).card : ℝ) := by
  obtain ⟨s, hs, hs'⟩ := exists_between hr
  have hp : 0 < (k : ℝ) := by positivity
  have hd : 0 < (s - r) / k := div_pos (sub_pos.mpr hs) hp
  filter_upwards [h k hk q s hq hs', bad_small_eventually hd] with N hN hb
  intro A hA
  have he := unusable N k A
  have he' : ((trials N k A).card : ℝ) ≤ (usable N k A).card + k * ((bad N).card : ℝ) :=
    by exact_mod_cast he
  have hh := mul_le_mul_of_nonneg_left hb hp.le
  rw [show (k : ℝ) * (N * ((s - r) / k)) = N * (s - r) by field_simp] at hh
  linarith [hN A hA]

lemma partition_law (h : BoxLaw) {k J : ℕ} (hk : 0 < k) (hJ : 0 < J)
    {q r : ℝ} (hq : 0 < q) (hq' : q < 1 / (J : ℝ)) (hr : r < q ^ k) :
    ∀ᶠ N in atTop, ∃ A, enough N J A q ∧ ∀ f : ℕ → ℕ, (∀ j < k, f j < J) →
      N * r ≤ ((usable N k (A ∘ f)).card : ℝ) := by
  filter_upwards [law_good h hk hq hr, thin (sub_pos.mpr hq'),
    T_lim.eventually_ge_atTop 2, eventually_gt_atTop 0] with N hl hs ht hN
  obtain ⟨A, hA⟩ := bins hN ht hJ hs
  exact ⟨A, hA, fun f hf ↦ hl _ fun j hj ↦ hA.1 _ (hf j hj)⟩

theorem runs (h : BoxLaw) (L : ℕ) (_ : 0 < L) :
    ∃ m : ℕ, ∀ j : ℕ, j < L → isTerm (m + j) := by
  let K := L + 1
  have kp : 0 < K := Nat.succ_pos _
  have h₀ : (0 : ℝ) < 1 / K := by positivity
  obtain ⟨q, hq, hq'⟩ := exists_between h₀
  obtain ⟨r, hr, hr'⟩ := exists_between (pow_pos hq K)
  obtain ⟨N, hN, A, hA, hf⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (partition_law h kp kp hq hq' hr')).exists
  let f := fun j : ℕ ↦ L - j
  have hb : ∀ j < K, f j < K := fun j _ ↦ Nat.lt_succ_of_le (Nat.sub_le L j)
  have hu : (0 : ℝ) < (usable N K (A ∘ f)).card := (by positivity : 0 < N * r).trans_le (hf f hb)
  obtain ⟨m, hm⟩ := card_pos.mp (Nat.cast_pos.mp hu)
  obtain ⟨hm, hm'⟩ := mem_filter.mp hm
  refine ⟨m, fun j hj ↦ ?_⟩
  have hj' : j + 1 < K := Nat.succ_lt_succ hj
  have hi := hj.trans (Nat.lt_succ_self L)
  obtain ⟨h₁, h₂, h₃⟩ := hm' j hi
  obtain ⟨h₁', h₂', h₃'⟩ := hm' (j + 1) hj'
  refine ⟨(mem_Icc.mp h₁).1, ?_⟩
  have ht : f (j + 1) < f j := by unfold f; omega
  exact hA.2 _ _ ht (hb _ hi) _ _ h₁' h₁ h₂' h₂ h₃' h₃

end
end LR

open Finset Filter Real
open scoped Topology Classical

namespace LR
open OMA.S_oeis_a385812
noncomputable section

abbrev Edge := Σ _ : ℕ, ℕ

def edges (J : ℕ) : Finset Edge := (range J).sigma (fun i ↦ range i)

lemma edge_card (J : ℕ) : (edges J).card * 2 = J * (J - 1) := by
  rw [edges, card_sigma]
  simpa only [card_range] using sum_range_id_mul_two J

def pick (r : Bool) (e : Edge) (j : ℕ) : ℕ :=
  if r then (if j = 0 then e.1 else e.2) else (if j = 0 then e.2 else e.1)

lemma edge_ok {J : ℕ} {e : Edge} (he : e ∈ edges J) :
    e.1 < J ∧ e.2 < e.1 := by simpa [edges] using he

lemma pick_lt {J : ℕ} {e : Edge} (he : e ∈ edges J) (r : Bool) (j : ℕ) :
    pick r e j < J := by
  obtain ⟨h₁, h₂⟩ := edge_ok he
  unfold pick
  split <;> split <;> omega

lemma same_bin {N J i j n : ℕ} {A : ℕ → Set ℕ} {q : ℝ} (hA : enough N J A q)
    (hi : i < J) (hj : j < J) (hn : n ∈ seg N) (hg : good N n)
    (hai : Q N n ∈ A i) (haj : Q N n ∈ A j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (lt_irrefl _ (hA.2 i j h hj n n hn hn hg hg hai haj)).elim
  · exact h
  exact (lt_irrefl _ (hA.2 j i h hi n n hn hn hg hg haj hai)).elim

def edgeBlock (N : ℕ) (A : ℕ → Set ℕ) (r : Bool) (e : Edge) :=
  usable N 2 (A ∘ pick r e)

lemma edge_disjoint {N J : ℕ} {A : ℕ → Set ℕ} {q : ℝ} (hA : enough N J A q)
    (r : Bool) : (edges J : Set Edge).PairwiseDisjoint (edgeBlock N A r) := by
  intro e he f hf hef
  refine disjoint_left.mpr ?_
  intro n hn hn'
  have h (i : ℕ) (hi : i < 2) : pick r e i = pick r f i := by
    obtain ⟨hm, hg, h₁⟩ := (mem_filter.mp hn).2 i hi
    have h₂ := ((mem_filter.mp hn').2 i hi).2.2
    exact same_bin hA (pick_lt he r i) (pick_lt hf r i) hm hg h₁ h₂
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  apply hef
  rcases e with ⟨a, b⟩
  rcases f with ⟨c, d⟩
  cases r <;> simp [pick] at h₀ h₁ <;> simp [h₀, h₁]

def selected (N : ℕ) (r : Bool) : Finset ℕ :=
  (seg N).filter (fun n ↦ if r then isTerm n else ¬ isTerm n)

lemma edge_subset {N J : ℕ} {A : ℕ → Set ℕ} {q : ℝ} (hA : enough N J A q)
    {e : Edge} (he : e ∈ edges J) (r : Bool) : edgeBlock N A r e ⊆ selected N r := by
  intro n hn
  obtain ⟨hmem, h⟩ := mem_filter.mp hn
  obtain ⟨h₀, g₀, a₀⟩ := h 0 (by decide)
  obtain ⟨h₁, g₁, a₁⟩ := h 1 (by decide)
  obtain ⟨h₂, h₃⟩ := edge_ok he
  refine mem_filter.mpr ⟨hmem, ?_⟩
  cases r
  · simp only [Function.comp_apply, pick, Bool.false_eq_true, ite_false, ite_true,
      one_ne_zero, Nat.add_zero] at a₀ a₁
    have hx := hA.2 _ _ h₃ h₂ n (n + 1) hmem h₁ g₀ g₁ a₀ a₁
    exact fun hterm ↦ (not_lt_of_ge hx.le) hterm.2
  · simp only [Function.comp_apply, pick, ite_true, ite_false, one_ne_zero, Nat.add_zero] at a₀ a₁
    have hx := hA.2 _ _ h₃ h₂ (n + 1) n h₁ hmem g₁ g₀ a₁ a₀
    exact ⟨(mem_Icc.mp hmem).1, hx⟩

lemma oriented_counts (h : BoxLaw) {J : ℕ} (hJ : 0 < J) :
    ∀ᶠ N : ℕ in atTop, ∀ r : Bool,
      (edges J).card * ((N : ℝ) * (1 / (J + (2 : ℝ))) ^ 2) ≤ ((selected N r).card : ℝ) := by
  let q : ℝ := 1 / ((J : ℝ) + 1)
  let v : ℝ := (1 / ((J : ℝ) + 2)) ^ 2
  have hp : 0 < (J : ℝ) := by positivity
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 / (J : ℝ) := one_div_lt_one_div_of_lt hp (by linarith)
  have hr : v < q ^ 2 := by
    have hl : 1 / ((J : ℝ) + 2) < q :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact pow_lt_pow_left₀ hl (by positivity) (by decide)
  filter_upwards [partition_law h (show 0 < 2 by decide) hJ hq hq' hr] with N hN
  obtain ⟨A, hA, hF⟩ := hN
  intro r
  have hs : (edges J).biUnion (edgeBlock N A r) ⊆ selected N r := by
    intro n hn
    obtain ⟨e, he, hn⟩ := mem_biUnion.mp hn
    exact edge_subset hA he r hn
  have hc := card_le_card hs
  rw [card_biUnion (edge_disjoint hA r)] at hc
  apply le_trans _ (Nat.cast_le.mpr hc)
  rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun e he ↦ hF _ (fun i _ ↦ pick_lt he r i)

lemma selected_sum (N : ℕ) :
    (selected N true).card + (selected N false).card = N := by
  simpa [selected, seg_card] using card_filter_add_card_filter_not (s := seg N) isTerm

lemma exact_count (N : ℕ) :
    {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ isTerm n}.ncard = (selected N true).card := by
  have h : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ isTerm n} = (selected N true : Set ℕ) := by
    ext n
    simp [selected, seg, and_assoc]
  rw [h, Set.ncard_coe_finset]

lemma margin {J : ℕ} (hJ : 0 < J) :
    1 / 2 - 5 / (J : ℝ) ≤ (edges J).card * (1 / ((J : ℝ) + 2)) ^ 2 := by
  have hp : 0 < (J : ℝ) := by positivity
  have hc := congrArg (Nat.cast : ℕ → ℝ) (edge_card J)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ J from hJ),
    Nat.cast_one] at hc
  field_simp
  nlinarith only [hp, sq_nonneg (J : ℝ), hc, congrArg (fun z ↦ z * (J : ℝ)) hc]

theorem density (h : BoxLaw) :
    Tendsto (fun N : ℕ ↦ (({k : ℕ | 1 ≤ k ∧ k ≤ N ∧ isTerm k}.ncard : ℝ) / N))
      atTop (𝓝 (1 / 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨J, hJ⟩ := exists_nat_gt (5 / ε)
  have hj : 0 < (J : ℝ) := lt_trans (by positivity) hJ
  have hp : 0 < J := by exact_mod_cast hj
  have hm : 1 / 2 - ε < (edges J).card * (1 / ((J : ℝ) + 2)) ^ 2 := by
    apply lt_of_lt_of_le _ (margin hp)
    linarith [(div_lt_iff₀ hj).mpr (show 5 < ε * J by linarith [(div_lt_iff₀ he).mp hJ])]
  filter_upwards [oriented_counts h hp, eventually_gt_atTop 0] with N hN hn
  have hn' : 0 < (N : ℝ) := by positivity
  have hsum : ((selected N true).card : ℝ) + (selected N false).card = N :=
    by exact_mod_cast selected_sum N
  have hl (r : Bool) : (1 / 2 - ε) * N < ((selected N r).card : ℝ) := by
    apply (mul_lt_mul_of_pos_right hm hn').trans_le
    rw [mul_assoc, mul_comm _ (N : ℝ)]
    exact hN r
  rw [Real.dist_eq, exact_count, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hn']
    linarith [hl true]
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hn']
  linarith [hl false]

theorem of_boxLaw (h : BoxLaw) : OMA.S_oeis_a385812.Statement :=
  ⟨density h, runs h, nonsquare⟩

end
end LR

open Finset Filter Real
open scoped Topology Classical

namespace LR
noncomputable section

def jointCount (U k : ℕ) (A : ℕ → Set ℕ) (I : Finset ℕ) : ℝ :=
  ((I.filter fun n ↦ ∀ j < k, Q U (n + j) ∈ A j).card : ℝ)

def hits (U m : ℕ) (B : Set ℕ) : ℝ :=
  (((seg m).filter fun n ↦ Q U n ∈ B).card : ℝ)

def dyad (m : ℕ) := Ioc m (2*m)

/-- A dyadic product estimate just on indicator tests, with consecutive shifts,
fixed cutoff, natural endpoints and no parity information. -/
def productEstimate (U k m : ℕ) (ε : ℝ) : Prop :=
  ∀ A : ℕ → Set ℕ,
    |jointCount U k A (dyad m) - m * ∏ j ∈ range k, (hits U m (A j) / m)| ≤ m * ε

def DyadLaw : Prop :=
  ∀ k : ℕ, 0 < k → ∀ d ε : ℝ, 0 < d → 0 < ε →
    ∀ᶠ U : ℕ in atTop, ∀ m : ℕ, m ≤ U → U * d ≤ m → productEstimate U k m ε

lemma hits_bounds (U m : ℕ) (B : Set ℕ) : 0 ≤ hits U m B ∧ hits U m B ≤ (m : ℝ) :=
  ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (seg_card _))⟩

lemma prefix_union {m n : ℕ} (h : 2*m ≤ n) (U k : ℕ) (A : ℕ → Set ℕ) :
    jointCount U k A (seg m) + jointCount U k A (dyad m) ≤ jointCount U k A (seg n) := by
  let p := fun v ↦ ∀ j < k, Q U (v + j) ∈ A j
  have hd : Disjoint ((seg m).filter p) ((dyad m).filter p) := by
    refine disjoint_left.mpr (fun v hv hv' ↦ ?_)
    exact (mem_Ioc.mp (mem_filter.mp hv').1).1.not_ge (mem_Icc.mp (mem_filter.mp hv).1).2
  have hu : (seg m).filter p ∪ (dyad m).filter p ⊆ (seg n).filter p := by
    intro v hv
    simp only [mem_union, mem_filter, seg, dyad, mem_Ioc, mem_Icc] at *
    rcases hv with ⟨⟨hl, hu⟩, hq⟩ | ⟨⟨hl, hu⟩, hq⟩ <;> exact ⟨⟨by omega, by omega⟩, hq⟩
  have hc := card_le_card hu
  rw [card_union_of_disjoint hd] at hc
  unfold jointCount
  exact_mod_cast hc

lemma hits_transfer {U m n : ℕ} {ε : ℝ} (hm : 0 < m) (hn : n ≤ 2*m + 1)
    (h : productEstimate U 1 m ε) (B : Set ℕ) :
    hits U n B ≤ 2 * hits U m B + m * ε + 1 := by
  let p := fun v ↦ Q U v ∈ B
  have hs : (seg n).filter p ⊆ (seg m).filter p ∪ (dyad m).filter p ∪ {2*m+1} := by
    intro v hv
    simp only [mem_union, mem_filter, seg, dyad, mem_Ioc, mem_Icc, mem_singleton] at hv ⊢
    by_cases h₁ : v ≤ m
    · exact Or.inl (Or.inl ⟨⟨hv.1.1, h₁⟩, hv.2⟩)
    by_cases h₂ : v ≤ 2*m
    · exact Or.inl (Or.inr ⟨⟨by omega, h₂⟩, hv.2⟩)
    exact Or.inr (by omega)
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_singleton] at hc
  have hc' : hits U n B ≤ hits U m B + (((dyad m).filter p).card : ℝ) + 1 := by
    unfold hits
    exact_mod_cast hc
  have hu := (abs_le.mp (h (fun _ ↦ B))).2
  have he : jointCount U 1 (fun _ ↦ B) (dyad m) = (((dyad m).filter p).card : ℝ) := by
    simp [jointCount, p]
  rw [he, prod_range_one, mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)] at hu
  linarith

lemma joint_low {U m k : ℕ} {A : ℕ → Set ℕ} {q ε : ℝ} (hm : 0 < (m : ℝ))
    (hq : 0 ≤ q) (ha : ∀ j < k, m * q ≤ hits U m (A j)) (h : productEstimate U k m ε) :
    m * (q ^ k - ε) ≤ jointCount U k A (dyad m) := by
  have hl : (∏ _ ∈ range k, q) ≤ ∏ j ∈ range k, (hits U m (A j) / m) := by
    apply prod_le_prod₀ (fun _ _ ↦ hq)
    intro j hj
    rw [le_div_iff₀ hm, mul_comm]
    exact ha j (mem_range.mp hj)
  rw [prod_const, card_range] at hl
  linarith only [mul_le_mul_of_nonneg_left hl hm.le, (abs_le.mp (h A)).1]

lemma pow_diff {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) (k : ℕ) :
    y ^ k - x ^ k ≤ k * (y - x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := pow_le_one₀ (hx.trans hxy) hy (n := k)
    have h₁ := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hxy)
    have h₂ := mul_le_mul_of_nonneg_left ih hx
    have h₃ := mul_le_mul_of_nonneg_right (hxy.trans hy)
      (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hxy))
    rw [pow_succ, pow_succ, Nat.cast_succ]
    linarith

end
end LR

open Finset Filter Real
open scoped Topology Classical

namespace LR
noncomputable section

lemma combine_bounds {k : ℕ} {x y m n ε D a b : ℝ} (hm : 0 ≤ m)
    (hn : 2*m ≤ n) (hn' : n ≤ 2*m + 1) (he : 0 ≤ ε) (he' : 1 ≤ m*ε)
    (hy : y ≤ 1) (hx : y - x ≤ k * (2 * ε))
    (ha : m * (x - (4*k + 4) * ε) - 3*D ≤ a) (hb : m * (x - ε) ≤ b) :
    n * (y - (4*k + 4) * ε) - 3*D ≤ a + b := by
  have hv : y - (4*k + 4) * ε ≤ 1 :=
    (sub_le_self _ (by positivity)).trans hy
  have hr : (n - 2*m)*(y - (4*k + 4) * ε) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hn)).trans (by linarith)
  linarith only [ha, hb, hr, he', mul_le_mul_of_nonneg_left hx hm]

lemma dyad_prefix {U k : ℕ} {ε D : ℝ} (he : 0 < ε) (hd : 1 ≤ D) (hde : 1 ≤ D*ε)
    (h : ∀ m ≤ U, D ≤ m → productEstimate U k m ε)
    (h₁ : ∀ m ≤ U, D ≤ m → productEstimate U 1 m ε) (A : ℕ → Set ℕ) (n : ℕ) :
    n ≤ U → ∀ q : ℝ, 0 ≤ q → q ≤ 1 → (∀ j < k, n * q ≤ hits U n (A j)) →
    n * (q ^ k - (4 * (k : ℝ) + 4) * ε) - 3 * D ≤ jointCount U k A (seg n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  intro hn q hq hq' ha
  have hy := pow_le_one₀ hq hq' (n := k)
  let m := n / 2
  have hm : 2*m ≤ n := by unfold m; omega
  have hn' : n ≤ 2*m + 1 := by unfold m; omega
  have hn₁ : 2*(m : ℝ) ≤ n := by exact_mod_cast hm
  have hn₂ : (n : ℝ) ≤ 2*m + 1 := by exact_mod_cast hn'
  by_cases hd' : D ≤ m
  · have mp : 0 < (m : ℝ) := by linarith
    have hε := hde.trans (mul_le_mul_of_nonneg_right hd' he.le)
    have hl : m < n := by have : 0 < m := Nat.cast_pos.mp mp; omega
    have mu := hl.le.trans hn
    let x := max 0 (q - 2*ε)
    have hx : 0 ≤ x := le_max_left _ _
    have hx' : x ≤ q := max_le hq (sub_le_self _ (by positivity))
    have hs (j : ℕ) (hj : j < k) : m * x ≤ hits U m (A j) := by
      unfold x
      rw [mul_max_of_nonneg _ _ mp.le, mul_zero]
      refine max_le (hits_bounds _ _ _).1 ?_
      have ht := hits_transfer (Nat.cast_pos.mp mp) hn' (h₁ m mu hd') (A j)
      linarith only [ht, hε, ha j hj, mul_le_mul_of_nonneg_right hn₁ hq]
    have hw : q ^ k - x ^ k ≤ k * (2 * ε) := by
      apply (pow_diff hx hq' hx' k).trans
      exact mul_le_mul_of_nonneg_left (by linarith [show q - 2*ε ≤ x from le_max_right _ _])
        (Nat.cast_nonneg _)
    exact (combine_bounds mp.le hn₁ hn₂ he.le hε hy hw
      (ih m hl mu x hx (hx'.trans hq') hs) (joint_low mp hx hs (h m mu hd'))).trans
      (prefix_union hm _ _ _)
  · have hu : q ^ k - (4 * (k : ℝ) + 4) * ε ≤ 1 :=
      (sub_le_self _ (by positivity)).trans hy
    apply le_trans _ (show 0 ≤ jointCount U k A (seg n) from Nat.cast_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n), hd, lt_of_not_ge hd', hn₂]

lemma exclude_tail (U k : ℕ) (A : ℕ → Set ℕ) :
    jointCount U k A (seg U) ≤ ((trials U k A).card : ℝ) + k := by
  have hs : (seg U).filter (fun n ↦ ∀ j < k, Q U (n + j) ∈ A j) ⊆
      trials U k A ∪ Ioc (U-k) U := by
    intro n hn
    obtain ⟨hn, h⟩ := mem_filter.mp hn
    by_cases hl : U - k < n
    · exact mem_union_right _ (mem_Ioc.mpr ⟨hl, (mem_Icc.mp hn).2⟩)
    have hp := (mem_Icc.mp hn).1
    exact mem_union_left _ (mem_filter.mpr ⟨hn, fun j hj ↦ ⟨by omega, h j hj⟩⟩)
  have he : (Ioc (U-k) U).card ≤ k := by rw [Nat.card_Ioc]; omega
  unfold jointCount
  exact_mod_cast (card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left he _))

lemma box_of_dyadLaw (h : DyadLaw) : BoxLaw := by
  intro k hk q r hq hr
  let d := (q ^ k - r) / 8
  let L : ℝ := 4 * (k : ℝ) + 4
  let ε := d / L
  have hd : 0 < d := div_pos (sub_pos.mpr hr) (by norm_num)
  have hl : 0 < L := by unfold L; positivity
  have he : 0 < ε := div_pos hd hl
  have hde : L*ε = d := by unfold ε; field_simp
  have ht : Tendsto (fun U : ℕ ↦ (U : ℝ)*d) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hd
  filter_upwards [h k hk d ε hd he, h 1 one_pos d ε hd he, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (1/ε), ht.eventually_ge_atTop k, eventually_gt_atTop 0] with
      U hk' h₁ hD hε hU hu
  intro A ha
  have hq' : q ≤ 1 := by
    have hu' : 0 < (U : ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hu'
    rw [mul_one]
    exact (ha 0 hk).trans (hits_bounds U U (A 0)).2
  have hp := dyad_prefix he hD ((div_le_iff₀ he).mp hε) hk' h₁ A U le_rfl q hq.le hq' ha
  change (U : ℝ) * (q^k - L*ε) - 3*(U*d) ≤ _ at hp
  rw [hde] at hp
  have hd' : q ^ k - r = 8*d := by unfold d; ring
  linarith only [hp, exclude_tail U k A, hU, hD, congrArg (fun z : ℝ ↦ (U : ℝ) * z) hd']

end
end LR

