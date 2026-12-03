import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Integer evaluation and the Taylor estimate used for small discriminants. -/

noncomputable section

namespace EPi.QuadraticApproximation

/-- Evaluate an integer quadratic at a real number. -/
def eval (A B C : ℤ) (x : ℝ) : ℝ :=
  (A : ℝ) * x ^ 2 + (B : ℝ) * x + (C : ℝ)

/-- Evaluate the first derivative. -/
def slope (A B : ℤ) (x : ℝ) : ℝ :=
  2 * (A : ℝ) * x + (B : ℝ)

/-- Catalog #163, the exact relationship between value, slope and discriminant. -/
theorem slope_sq (A B C : ℤ) (x : ℝ) :
    slope A B x ^ 2 = ((B ^ 2 - 4 * A * C : ℤ) : ℝ) + 4 * (A : ℝ) * eval A B C x := by
  push_cast
  unfold slope eval
  ring

/-- Catalog #163, evaluation at a rational number after clearing denominators. -/
theorem eval_mul_denominator_sq (A B C p : ℤ) {q : ℕ} (hq : 0 < q) :
    (q : ℝ) ^ 2 * eval A B C ((p : ℝ) / q) =
      ((A * p ^ 2 + B * p * q + C * q ^ 2 : ℤ) : ℝ) := by
  have hqReal : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  unfold eval
  push_cast
  field_simp [hqReal]

/-- Catalog #163, the discrete step in the evaluation estimate. -/
theorem rational_root_of_cleared_eval_lt_one (A B C p : ℤ) {q : ℕ} (hq : 0 < q)
    (h : |(q : ℝ) ^ 2 * eval A B C ((p : ℝ) / q)| < 1) :
    eval A B C ((p : ℝ) / q) = 0 := by
  let m : ℤ := A * p ^ 2 + B * p * q + C * q ^ 2
  have hEq : (q : ℝ) ^ 2 * eval A B C ((p : ℝ) / q) = (m : ℝ) :=
    eval_mul_denominator_sq A B C p hq
  rw [hEq, abs_lt] at h
  have hl : -1 < m := by exact_mod_cast h.1
  have hu : m < 1 := by exact_mod_cast h.2
  have hm : m = 0 := by omega
  have hZero : (q : ℝ) ^ 2 * eval A B C ((p : ℝ) / q) = 0 := by
    simp [hEq, hm]
  exact (mul_eq_zero.mp hZero).resolve_left (pow_ne_zero _ (Nat.cast_pos.mpr hq).ne')

private theorem scaled_value_lt_quarter {s A P : ℝ}
    (hsUpper : s ≤ 49 * |A|) (hValue : |A * P| < 1 / 196) :
    s * |P| < 1 / 4 := by
  calc
    _ ≤ (49 * |A|) * |P| := mul_le_mul_of_nonneg_right hsUpper (abs_nonneg _)
    _ = 49 * |A * P| := by rw [abs_mul, mul_assoc]
    _ < _ := by linarith only [hValue]

private theorem scaled_slope_le_quarter {s k P' δ : ℝ} (hs : 0 ≤ s) (hk : 0 < k)
    (hApprox : s * |δ| ≤ 1 / (2 * k)) (hSlope : |P'| ≤ k / 2) :
    s * |P' * δ| ≤ 1 / 4 := by
  calc
    _ = |P'| * (s * |δ|) := by rw [abs_mul]; ring
    _ ≤ (k / 2) * (1 / (2 * k)) :=
      mul_le_mul hSlope hApprox (mul_nonneg hs (abs_nonneg δ)) (by positivity)
    _ = _ := by
      field_simp [ne_of_gt hk]
      norm_num

private theorem scaled_quadratic_le_quarter {s k A δ : ℝ} (hs : 0 ≤ s) (hk : 0 < k)
    (hsLower : |A| ≤ k ^ 2 * s) (hApprox : s * |δ| ≤ 1 / (2 * k)) :
    s * |A * δ ^ 2| ≤ 1 / 4 := by
  have hApproxSquared : (s * |δ|) ^ 2 ≤ (1 / (2 * k)) ^ 2 :=
    (sq_le_sq₀ (mul_nonneg hs (abs_nonneg _)) (by positivity)).mpr hApprox
  calc
    _ = |A| * (s * |δ| ^ 2) := by rw [abs_mul, abs_pow]; ring
    _ ≤ (k ^ 2 * s) * (s * |δ| ^ 2) :=
      mul_le_mul_of_nonneg_right hsLower (mul_nonneg hs (sq_nonneg _))
    _ = k ^ 2 * (s * |δ|) ^ 2 := by ring
    _ ≤ k ^ 2 * (1 / (2 * k)) ^ 2 :=
      mul_le_mul_of_nonneg_left hApproxSquared (sq_nonneg k)
    _ = _ := by
      field_simp [ne_of_gt hk]
      norm_num

set_option maxHeartbeats 1500000 in
private theorem scaled_taylor_abs_lt_one {s k A P P' δ : ℝ}
    (hs : 0 ≤ s) (hk : 0 < k)
    (hsUpper : s ≤ 49 * |A|) (hsLower : |A| ≤ k ^ 2 * s)
    (hApprox : s * |δ| ≤ 1 / (2 * k))
    (hValue : |A * P| < 1 / 196) (hSlope : |P'| ≤ k / 2) :
    s * |P + P' * δ + A * δ ^ 2| < 1 := by
  have hValueTerm : s * |P| < 1 / 4 :=
    scaled_value_lt_quarter (s := s) (A := A) (P := P) hsUpper hValue
  have hSlopeTerm : s * |P' * δ| ≤ 1 / 4 :=
    scaled_slope_le_quarter (s := s) (k := k) (P' := P') (δ := δ) hs hk hApprox hSlope
  have hQuadraticTerm : s * |A * δ ^ 2| ≤ 1 / 4 :=
    scaled_quadratic_le_quarter (s := s) (k := k) (A := A) (δ := δ) hs hk hsLower hApprox
  have hCombined : s * |P| + s * |P' * δ| + s * |A * δ ^ 2| <
      (1 : ℝ) / 4 + 1 / 4 + 1 / 4 :=
    add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hValueTerm hSlopeTerm) hQuadraticTerm
  have h₁ := abs_add_le (P + P' * δ) (A * δ ^ 2)
  have h₂ : |P + P' * δ| + |A * δ ^ 2| ≤ |P| + |P' * δ| + |A * δ ^ 2| :=
    add_le_add (abs_add_le P (P' * δ)) (le_refl |A * δ ^ 2|)
  have hTriangle := mul_le_mul_of_nonneg_left (h₁.trans h₂) hs
  rw [mul_add, mul_add] at hTriangle
  have hConst : (1 : ℝ) / 4 + 1 / 4 + 1 / 4 < 1 := by norm_num
  exact hTriangle.trans_lt (hCombined.trans hConst)

/-- Catalog #163, the analytic part given the estimates on a selected
convergent. This statement isolates the approximation bounds on its
denominator and error. -/
theorem rational_root_of_taylor_bounds (A B C p : ℤ) {q : ℕ} (hq : 0 < q)
    {k : ℝ} (hk : 0 < k) {x : ℝ}
    (hqUpper : (q : ℝ) ^ 2 ≤ 49 * |(A : ℝ)|)
    (hqLower : |(A : ℝ)| ≤ k ^ 2 * (q : ℝ) ^ 2)
    (hApprox : (q : ℝ) ^ 2 * |(p : ℝ) / q - x| ≤ 1 / (2 * k))
    (hValue : |(A : ℝ) * eval A B C x| < 1 / 196)
    (hSlope : |slope A B x| ≤ k / 2) :
    eval A B C ((p : ℝ) / q) = 0 := by
  let δ : ℝ := (p : ℝ) / q - x
  have hTaylor : eval A B C ((p : ℝ) / q) =
      eval A B C x + slope A B x * δ + (A : ℝ) * δ ^ 2 := by
    unfold eval slope δ
    ring
  refine rational_root_of_cleared_eval_lt_one A B C p hq ?_
  rw [hTaylor, abs_mul, abs_of_nonneg (sq_nonneg (q : ℝ))]
  exact scaled_taylor_abs_lt_one (δ := δ) (sq_nonneg (q : ℝ)) hk
    hqUpper hqLower hApprox hValue hSlope

/-- Catalog #163, the discriminant gives the slope bound once the value
is small and the convergent index has reached the required size. -/
theorem slope_bound_of_small_discriminant (A B C : ℤ) {k x : ℝ} (hk : 1 ≤ k)
    (hDisc : ((B ^ 2 - 4 * A * C : ℤ) : ℝ) ≤ (k / 4) ^ 2)
    (hValue : |(A : ℝ) * eval A B C x| < 1 / 196) :
    |slope A B x| ≤ k / 2 := by
  have hkNonneg : 0 ≤ k := by linarith
  have hkSq : (1 : ℝ) ≤ k ^ 2 := by
    simpa only [one_pow] using (sq_le_sq₀ zero_le_one hkNonneg).mpr hk
  have hUpper : (A : ℝ) * eval A B C x ≤ 1 / 196 := (le_abs_self _).trans hValue.le
  have hSquare : slope A B x ^ 2 ≤ (k / 2) ^ 2 := by
    nlinarith only [slope_sq A B C x, hDisc, hUpper, hkSq]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa only [sq_abs] using hSquare)

/-- Catalog #163, all analytic and integer evaluation steps. The assumed
convergent estimates are the remaining continued-fraction input. -/
theorem lower_bound_of_approximation (A B C p : ℤ) {q : ℕ} (hq : 0 < q)
    {k x : ℝ} (hk : 1 ≤ k)
    (hqUpper : (q : ℝ) ^ 2 ≤ 49 * |(A : ℝ)|)
    (hqLower : |(A : ℝ)| ≤ k ^ 2 * (q : ℝ) ^ 2)
    (hApprox : (q : ℝ) ^ 2 * |(p : ℝ) / q - x| ≤ 1 / (2 * k))
    (hDisc : ((B ^ 2 - 4 * A * C : ℤ) : ℝ) ≤ (k / 4) ^ 2)
    (hNoRoot : eval A B C ((p : ℝ) / q) ≠ 0) :
    1 / 196 ≤ |(A : ℝ) * eval A B C x| := by
  by_contra! hValue
  exact hNoRoot (rational_root_of_taylor_bounds A B C p hq (by linarith)
    hqUpper hqLower hApprox hValue (slope_bound_of_small_discriminant A B C hk hDisc hValue))

end EPi.QuadraticApproximation

#print axioms EPi.QuadraticApproximation.slope_sq
#print axioms EPi.QuadraticApproximation.eval_mul_denominator_sq
#print axioms EPi.QuadraticApproximation.rational_root_of_cleared_eval_lt_one
#print axioms EPi.QuadraticApproximation.rational_root_of_taylor_bounds
#print axioms EPi.QuadraticApproximation.slope_bound_of_small_discriminant
#print axioms EPi.QuadraticApproximation.lower_bound_of_approximation
