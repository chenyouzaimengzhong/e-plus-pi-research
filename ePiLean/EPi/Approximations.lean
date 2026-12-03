import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.Tactic

/-! Factorial expansions and approximation criteria. -/

open Filter Topology

namespace EPi.Approximations

noncomputable section

/-- The digit at the position with denominator (n + 1)!. -/
def factorialDigit (x : ℝ) (n : ℕ) : ℤ :=
  ⌊((n + 1).factorial : ℝ) * x⌋ - ((n : ℤ) + 1) * ⌊(n.factorial : ℝ) * x⌋

/-- The gap from n! times x to its ceiling. -/
def factorialDeficit (x : ℝ) (n : ℕ) : ℝ :=
  (⌈(n.factorial : ℝ) * x⌉ : ℝ) - (n.factorial : ℝ) * x

private theorem noninteger_factorial_pi (n : ℕ) (a : ℤ) :
    (n.factorial : ℝ) * Real.pi ≠ a := by
  intro h
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hπ : Real.pi = (a : ℝ) / n.factorial := (eq_div_iff hf).mpr (by simpa [mul_comm] using h)
  exact irrational_pi ⟨(a : ℚ) / n.factorial, by simpa using hπ.symm⟩

private theorem ceil_factorial_pi (n : ℕ) :
    ⌈(n.factorial : ℝ) * Real.pi⌉ = ⌊(n.factorial : ℝ) * Real.pi⌋ + 1 := by
  let x : ℝ := (n.factorial : ℝ) * Real.pi
  change ⌈x⌉ = ⌊x⌋ + 1
  have hfloor : (⌊x⌋ : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) (noninteger_factorial_pi n _).symm
  have hceil : ⌊x⌋ < ⌈x⌉ := Int.lt_ceil.mpr hfloor
  have hupper : ⌈x⌉ ≤ ⌊x⌋ + 1 :=
    Int.ceil_le.mpr (by simpa only [Int.cast_add, Int.cast_one] using (Int.lt_floor_add_one x).le)
  omega

/-- Catalog #15. Consecutive ceiling deficits recover the shifted factorial digit. -/
theorem factorialDeficit_recurrence (n : ℕ) :
    ((n : ℝ) + 1) * factorialDeficit Real.pi n - factorialDeficit Real.pi (n + 1) =
      (n : ℝ) - (factorialDigit Real.pi n : ℝ) := by
  unfold factorialDeficit factorialDigit
  rw [ceil_factorial_pi n, ceil_factorial_pi (n + 1)]
  push_cast
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

private theorem factorialDeficit_nonneg (x : ℝ) (n : ℕ) : 0 ≤ factorialDeficit x n :=
  sub_nonneg.mpr (Int.le_ceil _)

private theorem factorialDeficit_lt_one (x : ℝ) (n : ℕ) : factorialDeficit x n < 1 := by
  unfold factorialDeficit
  have h := Int.le_ceil_iff.mp (le_rfl : ⌈(n.factorial : ℝ) * x⌉ ≤ ⌈(n.factorial : ℝ) * x⌉)
  linarith

/-- Catalog #15. If the normalized deficits tend to one, the digit at the
(n + 1)! position is eventually n - 1. -/
theorem factorialDigit_eventually_of_tendsto
    (h : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * factorialDeficit Real.pi n) atTop (𝓝 1)) :
    ∃ N : ℕ, ∀ n ≥ N, factorialDigit Real.pi n = (n : ℤ) - 1 := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (1 / 4) (by norm_num)
  refine ⟨max N 3, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right N 3) hn
  have hn₁ := hN n hnN
  have hn₂ := hN (n + 1) (by omega)
  rw [Real.dist_eq, abs_lt] at hn₁ hn₂
  push_cast at hn₂
  have ht₀ := factorialDeficit_nonneg Real.pi (n + 1)
  have ht₁ : factorialDeficit Real.pi (n + 1) < 1 / 4 := by
    nlinarith [hn₂.2, mul_nonneg (sub_nonneg.mpr hn3) ht₀]
  have hrec := factorialDeficit_recurrence n
  have hlow : (0 : ℝ) < (n : ℝ) - (factorialDigit Real.pi n : ℝ) := by linarith [hn₁.1]
  have hhigh : (n : ℝ) - (factorialDigit Real.pi n : ℝ) < 2 := by linarith [hn₁.2]
  have hlowInt : (0 : ℤ) < (n : ℤ) - factorialDigit Real.pi n := by exact_mod_cast hlow
  have hhighInt : (n : ℤ) - factorialDigit Real.pi n < 2 := by exact_mod_cast hhigh
  omega

/-- Catalog #15. A real number is rational exactly when its factorial
multiples are integers from some point onward. -/
theorem rational_iff_eventually_factorial_multiple_integral (x : ℝ) :
    (∃ q : ℚ, x = (q : ℝ)) ↔
      (∃ N : ℕ, ∀ n ≥ N, ∃ a : ℤ, (n.factorial : ℝ) * x = a) := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨q.den, fun n hn => ?_⟩
    obtain ⟨m, hm⟩ := Nat.dvd_factorial q.den_pos hn
    refine ⟨(m : ℤ) * q.num, ?_⟩
    rw [Rat.cast_def, hm]
    push_cast
    have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    field_simp [hden]
  · rintro ⟨N, h⟩
    obtain ⟨a, ha⟩ := h N le_rfl
    refine ⟨(a : ℚ) / N.factorial, ?_⟩
    push_cast
    have hN : (N.factorial : ℝ) ≠ 0 := by positivity
    exact (eq_div_iff hN).mpr (by simpa [mul_comm] using ha)

private def expPartial (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), 1 / (k.factorial : ℝ)

/-- The remainder of the exponential series, multiplied by n!. -/
def expFactorialRemainder (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (Real.exp 1 - expPartial n)

private theorem expPartial_succ (n : ℕ) :
    expPartial (n + 1) = expPartial n + 1 / ((n + 1).factorial : ℝ) := by
  simp only [expPartial, Finset.sum_range_succ]

private theorem expPartial_scaled_integral (n : ℕ) :
    ∃ z : ℤ, (n.factorial : ℝ) * expPartial n = z := by
  induction n with
  | zero => exact ⟨1, by norm_num [expPartial]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨((n : ℤ) + 1) * z + 1, ?_⟩
    rw [expPartial_succ, mul_add, mul_one_div_cancel (by positivity), Nat.factorial_succ]
    push_cast
    rw [mul_assoc, hz]

private theorem cast_factorial_succ (n : ℕ) :
    ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * n.factorial := by
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

private theorem expFactorialRemainder_succ (n : ℕ) :
    ((n : ℝ) + 1) * expFactorialRemainder n = 1 + expFactorialRemainder (n + 1) := by
  simp only [expFactorialRemainder, expPartial_succ]
  have hcancel :
      ((n + 1).factorial : ℝ) * (1 / ((n + 1).factorial : ℝ)) = 1 :=
    mul_one_div_cancel (by positivity)
  rw [← mul_assoc, ← cast_factorial_succ]
  simp only [sub_add_eq_sub_sub, mul_sub, hcancel]
  ring

private theorem expFactorialRemainder_pos (n : ℕ) : 0 < expFactorialRemainder n := by
  have h := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) (n + 2)
  simp only [one_pow] at h
  change expPartial (n + 1) ≤ Real.exp 1 at h
  rw [expPartial_succ] at h
  have hinv : 0 < 1 / ((n + 1).factorial : ℝ) := by positivity
  exact mul_pos (by positivity) (by linarith)

private theorem expFactorialRemainder_le (n : ℕ) :
    expFactorialRemainder n ≤ 2 / ((n : ℝ) + 1) := by
  have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := n + 1) (by omega)
  simp only [one_pow, one_mul] at h
  change Real.exp 1 ≤ expPartial n + (((n + 1 : ℕ) : ℝ) + 1) /
    (((n + 1).factorial : ℝ) * (n + 1 : ℕ)) at h
  rw [cast_factorial_succ] at h
  push_cast at h
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have hsub := sub_le_iff_le_add'.2 h
  unfold expFactorialRemainder
  apply (le_div_iff₀ hn).2
  have hscaled := (le_div_iff₀ (show 0 < ((n : ℝ) + 1) * n.factorial * ((n : ℝ) + 1) by
    positivity)).mp hsub
  apply (le_of_mul_le_mul_right ?_ hn)
  nlinarith

private theorem expFactorialRemainder_lt_one {n : ℕ} (hn : 2 ≤ n) :
    expFactorialRemainder n < 1 := by
  refine (expFactorialRemainder_le n).trans_lt ((div_lt_iff₀ (by positivity)).2 ?_)
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Catalog #15. When e + π becomes integral after multiplying by n!, the
ceiling deficit of n!π is exactly the normalized tail of e. -/
theorem factorialDeficit_eq_expRemainder_of_integral {n : ℕ} (hn : 2 ≤ n)
    {a : ℤ} (ha : (n.factorial : ℝ) * (Real.exp 1 + Real.pi) = a) :
    factorialDeficit Real.pi n = expFactorialRemainder n := by
  obtain ⟨b, hb⟩ := expPartial_scaled_integral n
  have heq : (↑(a - b) : ℝ) - (n.factorial : ℝ) * Real.pi = expFactorialRemainder n := by
    rw [expFactorialRemainder, Int.cast_sub, ← ha, ← hb]
    ring
  have hceil : ⌈(n.factorial : ℝ) * Real.pi⌉ = a - b := by
    apply le_antisymm
    · apply Int.ceil_le.mpr
      linarith [expFactorialRemainder_pos n]
    · apply Int.le_ceil_iff.mpr
      linarith [expFactorialRemainder_lt_one hn]
  rw [factorialDeficit, hceil, heq]

/-- Catalog #15. A rational e + π forces the normalized factorial deficits of
π to tend to one. -/
theorem factorialDeficit_tendsto_of_rational
    (h : ∃ q : ℚ, Real.exp 1 + Real.pi = (q : ℝ)) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * factorialDeficit Real.pi n) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := (rational_iff_eventually_factorial_multiple_integral _).mp h
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨M : ℕ, hM⟩ := exists_nat_gt (2 / ε)
  refine ⟨max (max N 2) M, fun n hn => ?_⟩
  have hNn : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have h2n : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  obtain ⟨a, ha⟩ := hN n hNn
  rw [factorialDeficit_eq_expRemainder_of_integral h2n ha, expFactorialRemainder_succ, Real.dist_eq]
  rw [add_sub_cancel_left, abs_of_pos (expFactorialRemainder_pos _)]
  refine (expFactorialRemainder_le (n + 1)).trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
  have hMn : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right (max N 2) M) hn
  have hM' := (div_lt_iff₀ hε).mp hM
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hMn) hε.le]

/-- Catalog #15. The eventual digit rule implies that e + π is rational. -/
theorem rational_of_factorialDigit_eventually
    (h : ∃ N : ℕ, ∀ n ≥ N, factorialDigit Real.pi n = (n : ℤ) - 1) :
    ∃ q : ℚ, Real.exp 1 + Real.pi = (q : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := h
  let N := max N₀ 2
  let f : ℕ → ℝ := fun n => factorialDeficit Real.pi n - expFactorialRemainder n
  have hstep (n : ℕ) (hn : N ≤ n) : f (n + 1) = ((n : ℝ) + 1) * f n := by
    have hd := factorialDeficit_recurrence n
    rw [hN₀ n (le_trans (le_max_left _ _) hn)] at hd
    push_cast at hd
    dsimp only [f]
    linarith [expFactorialRemainder_succ n]
  have hbnd (n : ℕ) (hn : N ≤ n) : |f n| ≤ 1 := by
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    change |factorialDeficit Real.pi n - expFactorialRemainder n| ≤ 1
    apply abs_le.mpr
    constructor <;>
      linarith [factorialDeficit_nonneg Real.pi n, factorialDeficit_lt_one Real.pi n,
        expFactorialRemainder_pos n, expFactorialRemainder_lt_one hn2]
  have hgrow (k : ℕ) : ((k : ℝ) + 1) * |f N| ≤ |f (N + k)| := by
    induction k with
    | zero => simp
    | succ k ih =>
      change (((k + 1 : ℕ) : ℝ) + 1) * |f N| ≤ |f (N + k + 1)|
      have hcoef : 0 ≤ (((N + k : ℕ) : ℝ) + 1) := by positivity
      rw [hstep (N + k) (by omega), abs_mul, abs_of_nonneg hcoef]
      push_cast
      have hNN : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right N₀ 2)
      have hk : (0 : ℝ) ≤ k := by positivity
      have hf : 0 ≤ |f N| := abs_nonneg _
      calc
        ((k : ℝ) + 1 + 1) * |f N| ≤ ((N : ℝ) + k + 1) * (((k : ℝ) + 1) * |f N|) := by
          have haux : (k : ℝ) + 2 ≤ ((N : ℝ) + k + 1) * ((k : ℝ) + 1) := by
            have htop : (2 : ℝ) ≤ (N : ℝ) + k + 1 := by linarith
            exact (show (k : ℝ) + 2 ≤ 2 * ((k : ℝ) + 1) by linarith).trans
              (mul_le_mul_of_nonneg_right htop (by positivity))
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) hf
        _ ≤ ((N : ℝ) + k + 1) * |f (N + k)| := mul_le_mul_of_nonneg_left ih (by positivity)
  have hf : f N = 0 := by
    by_contra hne
    have hpos : 0 < |f N| := abs_pos.mpr hne
    obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (1 / |f N|)
    have hlarge := (div_lt_iff₀ hpos).mp hk
    have hsmall : (k : ℝ) * |f N| ≤ ((k : ℝ) + 1) * |f N| :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    exact not_lt_of_ge (hsmall.trans ((hgrow k).trans (hbnd (N + k) (by omega)))) hlarge
  obtain ⟨b, hb⟩ := expPartial_scaled_integral N
  let a : ℤ := ⌈(N.factorial : ℝ) * Real.pi⌉ + b
  have hEq : (N.factorial : ℝ) * (Real.exp 1 + Real.pi) = a := by
    change factorialDeficit Real.pi N - expFactorialRemainder N = 0 at hf
    unfold factorialDeficit expFactorialRemainder at hf
    dsimp only [a]
    rw [Int.cast_add, ← hb]
    linarith
  refine ⟨(a : ℚ) / N.factorial, ?_⟩
  push_cast
  exact (eq_div_iff (by positivity)).mpr (by simpa [mul_comm] using hEq)

/-- Catalog #15. The two criteria for rationality of e + π. The digit
indexed by n is at position 1/(n + 1)!. -/
theorem factorialDigit_rationality_criterion :
    ((∃ q : ℚ, Real.exp 1 + Real.pi = (q : ℝ)) ↔
      ∃ N : ℕ, ∀ n ≥ N, factorialDigit Real.pi n = (n : ℤ) - 1) ∧
    ((∃ q : ℚ, Real.exp 1 + Real.pi = (q : ℝ)) ↔
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) * factorialDeficit Real.pi n) atTop (𝓝 1)) :=
  ⟨⟨fun h => factorialDigit_eventually_of_tendsto (factorialDeficit_tendsto_of_rational h),
      rational_of_factorialDigit_eventually⟩,
    ⟨factorialDeficit_tendsto_of_rational,
      fun h => rational_of_factorialDigit_eventually (factorialDigit_eventually_of_tendsto h)⟩⟩

/-- Catalog #15. Irrationality is equivalent to deviations at unbounded
factorial positions. -/
theorem sum_irrational_iff_unbounded_factorial_deviations :
    Irrational (Real.exp 1 + Real.pi) ↔
      ∀ N : ℕ, ∃ n ≥ N, factorialDigit Real.pi n ≠ (n : ℤ) - 1 := by
  constructor
  · intro h N
    by_contra! hNoDeviations
    obtain ⟨q, hq⟩ := rational_of_factorialDigit_eventually ⟨N, hNoDeviations⟩
    exact h ⟨q, hq.symm⟩
  · intro h hRat
    obtain ⟨q, hq⟩ := hRat
    obtain ⟨N, hN⟩ := factorialDigit_rationality_criterion.1.mp ⟨q, hq.symm⟩
    obtain ⟨n, hn, hnd⟩ := h N
    exact hnd (hN n hn)

private theorem factorial_pow_le_factorial_mul (n m : ℕ) :
    n.factorial ^ (m + 1) ≤ (n + m * n).factorial := by
  have hpower : n.factorial ^ m ≤ (n + 1) ^ (m * n) := by
    calc
      n.factorial ^ m ≤ (n ^ n) ^ m := Nat.pow_le_pow_left (Nat.factorial_le_pow n) m
      _ = n ^ (m * n) := by rw [← pow_mul, Nat.mul_comm n m]
      _ ≤ (n + 1) ^ (m * n) := Nat.pow_le_pow_left (Nat.le_succ n) _
  calc
    n.factorial ^ (m + 1) = n.factorial * n.factorial ^ m := pow_succ' _ _
    _ ≤ n.factorial * (n + 1) ^ (m * n) := Nat.mul_le_mul_left _ hpower
    _ ≤ (n + m * n).factorial := Nat.factorial_mul_pow_le_factorial

/-- Catalog #17. The Liouville implication from unbounded multiplicative
factorial gaps. The rational truncation error bound is stated as a hypothesis
so that this step applies to any real number with the same approximations. -/
theorem liouville_of_factorial_gaps (x : ℝ) (N : ℕ → ℕ) (a : ℕ → ℤ)
    (hError : ∀ k, 0 < |x - (a k : ℝ) / (N k).factorial| ∧
      |x - (a k : ℝ) / (N k).factorial| ≤ 1 / ((N (k + 1) - 1).factorial : ℝ))
    (hGap : ∀ m, ∃ k, 2 ≤ N k ∧ N k + m * N k ≤ N (k + 1) - 1) :
    Liouville x := by
  intro m
  obtain ⟨k, hk, hgap⟩ := hGap m
  have hfact : 2 ≤ (N k).factorial := hk.trans (Nat.self_le_factorial _)
  have hfact' : (1 : ℝ) < (N k).factorial := by exact_mod_cast (show 1 < (N k).factorial by omega)
  have hlt : (N k).factorial ^ m < (N k).factorial ^ (m + 1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (by positivity) (by omega)
  have hpow : ((N k).factorial : ℝ) ^ m < (N (k + 1) - 1).factorial := by
    exact_mod_cast hlt.trans_le ((factorial_pow_le_factorial_mul (N k) m).trans (Nat.factorial_le hgap))
  refine ⟨a k, (N k).factorial, by exact_mod_cast (show 1 < (N k).factorial by omega), ?_, ?_⟩
  · push_cast
    exact sub_ne_zero.mp (abs_pos.mp (hError k).1)
  · push_cast
    exact (hError k).2.trans_lt (one_div_lt_one_div_of_lt (pow_pos (by linarith) _) hpow)

/-- The truncated factorial expansion of e + π through denominator n!. -/
def sumTruncation (n : ℕ) : ℝ :=
  expPartial n + (⌈(n.factorial : ℝ) * Real.pi⌉ : ℝ) / (n.factorial : ℝ)

private theorem sumTruncation_error (n : ℕ) :
    Real.exp 1 + Real.pi - sumTruncation n =
      (expFactorialRemainder n - factorialDeficit Real.pi n) / (n.factorial : ℝ) := by
  have h : (n.factorial : ℝ) ≠ 0 := by positivity
  unfold sumTruncation expFactorialRemainder factorialDeficit
  field_simp [h]
  ring

private theorem sumTruncation_error_small {n : ℕ} (hn : 2 ≤ n) :
    |Real.exp 1 + Real.pi - sumTruncation n| ≤ 1 / (n.factorial : ℝ) := by
  rw [sumTruncation_error, abs_div, abs_of_nonneg (show 0 ≤ (n.factorial : ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply abs_le.mpr
  constructor <;>
    linarith [factorialDeficit_nonneg Real.pi n, factorialDeficit_lt_one Real.pi n,
      expFactorialRemainder_pos n, expFactorialRemainder_lt_one hn]

private theorem sumTruncation_int_div (n : ℕ) :
    ∃ a : ℤ, sumTruncation n = (a : ℝ) / (n.factorial : ℝ) := by
  obtain ⟨b, hb⟩ := expPartial_scaled_integral n
  refine ⟨b + ⌈(n.factorial : ℝ) * Real.pi⌉, ?_⟩
  have h : (n.factorial : ℝ) ≠ 0 := by positivity
  have hcancel : ((n.factorial : ℝ) * expPartial n) / (n.factorial : ℝ) = expPartial n := by
    rw [mul_comm]
    exact mul_div_cancel_right₀ _ h
  unfold sumTruncation
  rw [Int.cast_add, add_div, ← hb, hcancel]

/-- Catalog #17. The signed change between two consecutive truncations is
the factorial digit's deviation divided by the corresponding factorial. -/
theorem sumTruncation_step (n : ℕ) :
    sumTruncation (n + 1) - sumTruncation n =
      ((factorialDigit Real.pi n : ℝ) - ((n : ℝ) - 1)) /
        ((n + 1).factorial : ℝ) := by
  unfold sumTruncation
  rw [expPartial_succ, ceil_factorial_pi (n + 1), ceil_factorial_pi n]
  unfold factorialDigit
  rw [Nat.factorial_succ]
  push_cast
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hn, hf]
  ring

/-- Catalog #17. The finite form of the series expansion of e + π by its
factorial digit deviations, starting at the position 1/2!. -/
theorem sumTruncation_eq_sum_deviations (n : ℕ) :
    sumTruncation (n + 1) =
      6 + ∑ i ∈ Finset.range n,
        ((factorialDigit Real.pi (i + 1) : ℝ) - (i : ℝ)) /
          ((i + 2).factorial : ℝ) := by
  induction n with
  | zero => norm_num [sumTruncation, expPartial, Finset.sum_range_succ, Real.ceil_pi_eq_four]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    have h := sumTruncation_step (n + 1)
    push_cast at h
    simp only [add_sub_cancel_right] at h
    linarith

private theorem tendsto_sumTruncation :
    Tendsto sumTruncation atTop (𝓝 (Real.exp 1 + Real.pi)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨M : ℕ, hM⟩ := exists_nat_gt (1 / ε)
  refine ⟨max M 2, fun n hn => ?_⟩
  have h2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hMf : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left M 2) hn
  have hfac : (n : ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
  rw [Real.dist_eq, abs_sub_comm]
  calc
    _ ≤ 1 / (n.factorial : ℝ) := sumTruncation_error_small h2
    _ ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hnpos hfac
    _ < ε := by
      have h := (div_lt_iff₀ hε).mp (hM.trans_le hMf)
      exact (div_lt_iff₀ hnpos).mpr (by simpa [mul_comm] using h)

/-- Catalog #17. The ordered partial sums of the factorial-digit deviation
series, including the constant term 6, converge to e + π. -/
theorem tendsto_sum_factorial_deviations :
    Tendsto (fun n : ℕ => 6 + ∑ i ∈ Finset.range n,
      ((factorialDigit Real.pi (i + 1) : ℝ) - (i : ℝ)) /
        ((i + 2).factorial : ℝ)) atTop (𝓝 (Real.exp 1 + Real.pi)) := by
  exact (tendsto_sumTruncation.comp (tendsto_add_atTop_nat 1)).congr
    sumTruncation_eq_sum_deviations

/-- Catalog #17. If the intervening digits are all the expected ones, the
truncation at n has error at most the reciprocal of m!, irrespective of
whether the digit at the following position is a deviation. -/
theorem sumTruncation_error_of_gap {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m)
    (hDigits : ∀ i, n ≤ i → i < m → factorialDigit Real.pi i = (i : ℤ) - 1) :
    |Real.exp 1 + Real.pi - sumTruncation n| ≤ 1 / (m.factorial : ℝ) := by
  have hsame (d : ℕ) : n + d ≤ m → sumTruncation (n + d) = sumTruncation n := by
    induction d with
    | zero => simp
    | succ d ih =>
      intro hd
      have hstep := sumTruncation_step (n + d)
      rw [hDigits (n + d) (by omega) (by omega)] at hstep
      push_cast at hstep
      have heq : sumTruncation (n + d + 1) = sumTruncation (n + d) := by
        rw [sub_self, zero_div] at hstep
        exact sub_eq_zero.mp hstep
      simpa only [Nat.add_succ, heq] using ih (by omega)
  have hm : n + (m - n) = m := by omega
  have heq := hsame (m - n) (by omega)
  rw [hm] at heq
  rw [← heq]
  exact sumTruncation_error_small (hn.trans hnm)

set_option maxHeartbeats 500000 in
/-- Catalog #17. The Liouville branch for the actual factorial digits of π,
assuming successive deviations and unbounded multiplicative gaps. -/
theorem sum_liouville_of_unbounded_factorial_digit_gaps (N : ℕ → ℕ)
    (hIncreasing : StrictMono N) (hStart : 2 ≤ N 0)
    (hDeviates : ∀ k, factorialDigit Real.pi (N k - 1) ≠ ((N k - 1 : ℕ) : ℤ) - 1)
    (hBetween : ∀ k i, N k ≤ i → i < N (k + 1) - 1 →
      factorialDigit Real.pi i = (i : ℤ) - 1)
    (hGap : ∀ m, ∃ k, N k + m * N k ≤ N (k + 1) - 1) :
    Liouville (Real.exp 1 + Real.pi) := by
  classical
  have hAtLeast (k : ℕ) : 2 ≤ N k := hStart.trans (hIncreasing.monotone (Nat.zero_le _))
  have hUnbounded (k : ℕ) : k ≤ N k := by
    induction k with
    | zero => omega
    | succ k ih =>
      have hh : N k < N (k + 1) := hIncreasing (Nat.lt_succ_self k)
      omega
  have hIrr : ¬ ∃ q : ℚ, Real.exp 1 + Real.pi = (q : ℝ) := by
    intro h
    obtain ⟨j, hj⟩ := factorialDigit_rationality_criterion.1.mp h
    have hN := hUnbounded (j + 1)
    exact hDeviates (j + 1) (hj (N (j + 1) - 1) (by omega))
  choose a ha using sumTruncation_int_div
  apply liouville_of_factorial_gaps (Real.exp 1 + Real.pi) N (a ∘ N)
  · intro k
    have hNext : N k ≤ N (k + 1) - 1 := by
      have hh : N k < N (k + 1) := hIncreasing (Nat.lt_succ_self k)
      omega
    have hBound : |Real.exp 1 + Real.pi - sumTruncation (N k)| ≤
        1 / ((N (k + 1) - 1).factorial : ℝ) :=
      sumTruncation_error_of_gap (n := N k) (m := N (k + 1) - 1)
        (hAtLeast k) hNext (hBetween k)
    have hNonzero : 0 < |Real.exp 1 + Real.pi - sumTruncation (N k)| := by
      rw [abs_pos, sub_ne_zero, ha (N k)]
      intro heq
      apply hIrr
      refine ⟨(a (N k) : ℚ) / (N k).factorial, ?_⟩
      simpa using heq
    simpa only [ha, Function.comp_apply] using And.intro hNonzero hBound
  · intro m
    obtain ⟨k, hk⟩ := hGap m
    exact ⟨k, hAtLeast k, hk⟩

/-- Catalog #17. If the successive-deviation ratios are unbounded, the
sum e + π is a Liouville number. -/
theorem sum_liouville_of_unbounded_deviation_ratios (N : ℕ → ℕ)
    (hIncreasing : StrictMono N) (hStart : 2 ≤ N 0)
    (hDeviates : ∀ k, factorialDigit Real.pi (N k - 1) ≠ ((N k - 1 : ℕ) : ℤ) - 1)
    (hBetween : ∀ k i, N k ≤ i → i < N (k + 1) - 1 →
      factorialDigit Real.pi i = (i : ℤ) - 1)
    (hRatios : ∀ c : ℝ, ∃ k, c < (N (k + 1) : ℝ) / (N k : ℝ)) :
    Liouville (Real.exp 1 + Real.pi) := by
  apply sum_liouville_of_unbounded_factorial_digit_gaps N hIncreasing hStart hDeviates hBetween
  intro m
  obtain ⟨k, hk⟩ := hRatios ((m : ℝ) + 1)
  have hn : 2 ≤ N k := hStart.trans (hIncreasing.monotone (Nat.zero_le _))
  have hnReal : (0 : ℝ) < N k := by exact_mod_cast (show 0 < N k by omega)
  have hg := (lt_div_iff₀ hnReal).mp hk
  have hgNat : (m + 1) * N k < N (k + 1) := by exact_mod_cast hg
  refine ⟨k, ?_⟩
  rw [Nat.add_mul, Nat.one_mul, Nat.add_comm] at hgNat
  omega

#print axioms factorialDeficit_eq_expRemainder_of_integral
#print axioms factorialDigit_rationality_criterion
#print axioms sum_irrational_iff_unbounded_factorial_deviations
#print axioms sumTruncation_eq_sum_deviations
#print axioms tendsto_sum_factorial_deviations
#print axioms sumTruncation_error_of_gap
#print axioms sum_liouville_of_unbounded_deviation_ratios

/-- Catalog #15. If e + π = a/b, then the exact deficit identity holds at
every factorial index n at least b. Here the positive denominator need not
be reduced. -/
theorem factorialDeficit_eq_expRemainder_of_rational {a : ℤ} {b n : ℕ}
    (hb : 0 < b) (hn : b ≤ n) (hs : Real.exp 1 + Real.pi = (a : ℝ) / (b : ℝ)) :
    factorialDeficit Real.pi n = expFactorialRemainder n := by
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hb hn
  have hIntegral : (n.factorial : ℝ) * (Real.exp 1 + Real.pi) = ((m : ℤ) * a : ℤ) := by
    rw [hs, hm]
    push_cast
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp [hb']
  have hn' : 2 ≤ n := by
    by_contra! hl
    have hOne : n = 1 := by omega
    have heq : Real.exp 1 + Real.pi = ((m : ℤ) * a : ℤ) := by
      simpa [hOne] using hIntegral
    have hExpLower := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 3
    have hExpUpper := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 2) (by norm_num)
    norm_num [Finset.sum_range_succ] at hExpLower hExpUpper
    have hLower : (5 : ℝ) < (((m : ℤ) * a : ℤ) : ℝ) := by
      rw [← heq]
      linarith [Real.pi_gt_three]
    have hUpper : (((m : ℤ) * a : ℤ) : ℝ) < 6 := by
      rw [← heq]
      linarith [Real.pi_lt_d2]
    have hLowerInt : (5 : ℤ) < (m : ℤ) * a := by exact_mod_cast hLower
    have hUpperInt : (m : ℤ) * a < 6 := by exact_mod_cast hUpper
    omega
  exact factorialDeficit_eq_expRemainder_of_integral hn' hIntegral

/-- Catalog #15. The fractional part of n!π is exactly one minus the
normalized tail of e for every n at least the denominator of e + π. -/
theorem factorialFract_pi_eq_one_sub_expRemainder {a : ℤ} {b n : ℕ}
    (hb : 0 < b) (hn : b ≤ n) (hs : Real.exp 1 + Real.pi = (a : ℝ) / (b : ℝ)) :
    Int.fract ((n.factorial : ℝ) * Real.pi) = 1 - expFactorialRemainder n := by
  have h := factorialDeficit_eq_expRemainder_of_rational hb hn hs
  unfold factorialDeficit at h
  rw [ceil_factorial_pi n, Int.cast_add, Int.cast_one] at h
  unfold Int.fract
  linarith

/-- Catalog #15. In the paper's indexing, the recurrence equals the integer
n minus the digit at position 1/(n + 1)!. -/
theorem factorialDeficit_integer_recurrence (n : ℕ) :
    ((n : ℝ) + 1) * factorialDeficit Real.pi n - factorialDeficit Real.pi (n + 1) =
      ↑((n : ℤ) - (⌊((n + 1).factorial : ℝ) * Real.pi⌋ -
        ((n + 1 : ℕ) : ℤ) * ⌊(((n + 1) - 1).factorial : ℝ) * Real.pi⌋)) := by
  simpa only [factorialDigit, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Int.cast_sub,
    Int.cast_natCast] using
    factorialDeficit_recurrence n

#print axioms factorialDeficit_eq_expRemainder_of_rational
#print axioms factorialFract_pi_eq_one_sub_expRemainder
#print axioms factorialDeficit_integer_recurrence

end

end EPi.Approximations
