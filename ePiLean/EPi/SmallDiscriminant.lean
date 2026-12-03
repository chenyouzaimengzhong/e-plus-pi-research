import EPi.QuadraticApproximation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Small discriminants: catalog #164, #165, #170 and part of #171

This module continues `EPi.QuadraticApproximation` (catalog #163).

* #164 and #165 are proved *from* the lower bound of #163. That bound is
  recorded as the hypothesis `LowerBoundPrinciple K x`; it is not proved here,
  because #163 still needs the continued fraction estimates for `e`.
* #170 is proved from the elementary facts about two consecutive convergents
  `p/q`, `r/s` of `x` with complete quotient `τ = a + f`:
  `x (qτ + s) = pτ + r`, `(ps - qr)^2 = 1`, `0 ≤ s ≤ q`. These facts are taken
  as hypotheses rather than derived from Mathlib's `GenContFract`.
* #171: the integer basis (unimodular coefficient matrix) and the root facts
  behind coprimality. The bounds on the third successive minimum are not here.

Irreducibility of a quadratic over `ℚ` is expressed, as in the notes, by
"no rational root".
-/

noncomputable section

namespace EPi.SmallDiscriminant

open EPi.QuadraticApproximation

/-- The discriminant `B^2 - 4AC`. -/
def disc (A B C : ℤ) : ℤ := B ^ 2 - 4 * A * C

/-! ## A non-square discriminant excludes rational roots -/

/-- An integer quadratic whose discriminant is not a square has no rational root. -/
theorem eval_rat_ne_zero_of_not_isSquare (A B C : ℤ) (hD : ¬ IsSquare (disc A B C))
    (y : ℚ) : eval A B C (y : ℝ) ≠ 0 := by
  intro hy
  apply hD
  have hcast : (((A * y ^ 2 + B * y + C : ℚ)) : ℝ) = eval A B C (y : ℝ) := by
    unfold eval
    push_cast <;> ring
  have hyQ : (A * y ^ 2 + B * y + C : ℚ) = 0 := by
    exact_mod_cast hcast.trans hy
  have hQ : (disc A B C : ℚ) = (2 * A * y + B) * (2 * A * y + B) := by
    unfold disc
    push_cast
    linear_combination (-4 * (A : ℚ)) * hyQ
  rw [← Rat.isSquare_intCast_iff]
  exact ⟨2 * A * y + B, hQ⟩

/-! ## Catalog #164: distance to a quadratic irrational -/

/-- The statement of catalog #163 for a fixed constant `K` at the point `x`.
It is an assumption of #164 and #165, not a proved fact. -/
def LowerBoundPrinciple (K x : ℝ) : Prop :=
  ∀ A B C : ℤ, 0 < disc A B C → (∀ y : ℚ, eval A B C (y : ℝ) ≠ 0) →
    K * Real.sqrt (disc A B C) * Real.log (2 * disc A B C) < Real.log |(A : ℝ)| →
      1 / 196 ≤ |(A : ℝ) * eval A B C x|

/-- Catalog #164, the product bound `|A P(x)| ≤ (D/2) E (1 + E/2)`, with
`D = A^2 (α - β)^2`, `H = 2/|α - β|` and `E = H |x - α|`. -/
theorem abs_value_le {A α β x : ℝ} (hαβ : α ≠ β) :
    |A * (A * (x - α) * (x - β))| ≤
      A ^ 2 * (α - β) ^ 2 / 2 * ((2 / |α - β|) * |x - α|) *
        (1 + (2 / |α - β|) * |x - α| / 2) := by
  have hd : 0 < |α - β| := abs_pos.mpr (sub_ne_zero.mpr hαβ)
  have hβ : |x - β| ≤ |x - α| + |α - β| := by
    calc |x - β| = |(x - α) + (α - β)| := by ring_nf
      _ ≤ |x - α| + |α - β| := abs_add_le _ _
  have hL : |A * (A * (x - α) * (x - β))| = A ^ 2 * (|x - α| * |x - β|) := by
    rw [abs_mul, abs_mul, abs_mul]
    linear_combination (|x - α| * |x - β|) * abs_mul_abs_self A
  have hR : A ^ 2 * (α - β) ^ 2 / 2 * ((2 / |α - β|) * |x - α|) *
      (1 + (2 / |α - β|) * |x - α| / 2) =
        A ^ 2 * (|x - α| * (|x - α| + |α - β|)) := by
    have hd' : |α - β| ≠ 0 := hd.ne'
    rw [← sq_abs (α - β)]
    field_simp <;> ring
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ (abs_nonneg _)) (sq_nonneg A)

/-- Catalog #164, the case analysis `E ≥ 1` or `E < 1`. -/
theorem error_lower_bound {D E V : ℝ} (hD : 1 ≤ D) (hE : 0 ≤ E)
    (hV : V ≤ D / 2 * E * (1 + E / 2)) (hLower : 1 / 196 ≤ V) :
    1 / (147 * D) ≤ E := by
  rcases le_or_gt 1 E with h | h
  · have : 1 / (147 * D) ≤ 1 := by
      rw [div_le_one₀ (by positivity)]
      linarith
    linarith
  · have h1 : D / 2 * E * (1 + E / 2) ≤ 3 * D * E / 4 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ D) hE)
        (by linarith : (0 : ℝ) ≤ 1 - E)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- Catalog #164, the main inequality. The roots `α ≠ β` of `AY^2 + BY + C`
are given through Vieta's formulas. -/
theorem root_error_lower_bound (A B C : ℤ) {α β x : ℝ} (hαβ : α ≠ β)
    (hB : (B : ℝ) = -((A : ℝ) * (α + β))) (hC : (C : ℝ) = A * α * β)
    (hD : 0 < disc A B C)
    (hLower : 1 / 196 ≤ |(A : ℝ) * eval A B C x|) :
    1 / (147 * (disc A B C : ℝ)) ≤ (2 / |α - β|) * |x - α| := by
  have hEval : eval A B C x = A * (x - α) * (x - β) := by
    unfold eval
    rw [hB, hC]
    ring
  have hDisc : (disc A B C : ℝ) = (A : ℝ) ^ 2 * (α - β) ^ 2 := by
    unfold disc
    push_cast
    rw [hB, hC]
    ring
  have hD1 : (1 : ℝ) ≤ disc A B C := by exact_mod_cast hD
  have hd : 0 < |α - β| := abs_pos.mpr (sub_ne_zero.mpr hαβ)
  refine error_lower_bound hD1 (mul_nonneg (div_nonneg zero_le_two hd.le) (abs_nonneg _))
    ?_ hLower
  rw [hEval, hDisc]
  exact abs_value_le hαβ

/-- Catalog #164: `H = 2/|α - β| ≤ |A|` once `D ≥ 4`. -/
theorem height_le_abs_leading {A α β : ℝ} (hαβ : α ≠ β)
    (hD : 4 ≤ A ^ 2 * (α - β) ^ 2) :
    2 / |α - β| ≤ |A| := by
  have hd : 0 < |α - β| := abs_pos.mpr (sub_ne_zero.mpr hαβ)
  rw [div_le_iff₀ hd]
  have h : (2 : ℝ) ^ 2 ≤ (|A| * |α - β|) ^ 2 := by
    rw [mul_pow, sq_abs, sq_abs]
    linarith
  nlinarith [mul_nonneg (abs_nonneg A) hd.le]

/-- Catalog #164 at `e`, assuming the lower bound of #163.
The hypothesis `4 ≤ D` holds for every real quadratic irrational (`D ≥ 5`). -/
theorem criterion_164 {K : ℝ} (hP : LowerBoundPrinciple K (Real.exp 1))
    (A B C : ℤ) {α β : ℝ} (hαβ : α ≠ β)
    (hB : (B : ℝ) = -((A : ℝ) * (α + β))) (hC : (C : ℝ) = A * α * β)
    (hD : 4 ≤ disc A B C) (hRoot : ∀ y : ℚ, eval A B C (y : ℝ) ≠ 0)
    (hLog : K * Real.sqrt (disc A B C) * Real.log (2 * disc A B C) <
      Real.log (2 / |α - β|)) :
    1 / (147 * (disc A B C : ℝ)) ≤ (2 / |α - β|) * |Real.exp 1 - α| := by
  have hDisc : (disc A B C : ℝ) = (A : ℝ) ^ 2 * (α - β) ^ 2 := by
    unfold disc
    push_cast
    rw [hB, hC]
    ring
  have hD4 : (4 : ℝ) ≤ disc A B C := by exact_mod_cast hD
  have hd : 0 < |α - β| := abs_pos.mpr (sub_ne_zero.mpr hαβ)
  have hH : 2 / |α - β| ≤ |(A : ℝ)| := height_le_abs_leading hαβ (by rw [← hDisc]; exact hD4)
  have hLogA : Real.log (2 / |α - β|) ≤ Real.log |(A : ℝ)| :=
    Real.log_le_log (div_pos two_pos hd) hH
  have hP' := hP
  unfold LowerBoundPrinciple at hP'
  exact root_error_lower_bound A B C hαβ hB hC (by omega)
    (hP' A B C (by omega) hRoot (hLog.trans_le hLogA))

/-! ## Catalog #165: moving the value from `π` to `e` -/

/-- Leading coefficient of `b^2 P(a/b - X)`. -/
def shiftA (A b : ℤ) : ℤ := b ^ 2 * A

/-- Linear coefficient of `b^2 P(a/b - X)`. -/
def shiftB (A B a b : ℤ) : ℤ := -(2 * a * b * A) - b ^ 2 * B

/-- Constant coefficient of `b^2 P(a/b - X)`. -/
def shiftC (A B C a b : ℤ) : ℤ := a ^ 2 * A + a * b * B + b ^ 2 * C

/-- Catalog #165, `R(X) = b^2 P(a/b - X)` has the stated integer coefficients. -/
theorem eval_shift (A B C a b : ℤ) (hb : b ≠ 0) (x : ℝ) :
    eval (shiftA A b) (shiftB A B a b) (shiftC A B C a b) x =
      (b : ℝ) ^ 2 * eval A B C ((a : ℝ) / b - x) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  unfold eval shiftA shiftB shiftC
  push_cast
  field_simp <;> ring

/-- Catalog #165, the discriminant is multiplied by `b^4`. -/
theorem disc_shift (A B C a b : ℤ) :
    disc (shiftA A b) (shiftB A B a b) (shiftC A B C a b) = b ^ 4 * disc A B C := by
  unfold disc shiftA shiftB shiftC
  ring

/-- Catalog #165, the substitution keeps "no rational root". -/
theorem no_rat_root_shift (A B C a b : ℤ) (hb : b ≠ 0)
    (hRoot : ∀ y : ℚ, eval A B C (y : ℝ) ≠ 0) (y : ℚ) :
    eval (shiftA A b) (shiftB A B a b) (shiftC A B C a b) (y : ℝ) ≠ 0 := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  rw [eval_shift A B C a b hb]
  refine mul_ne_zero (pow_ne_zero 2 hb') ?_
  have h := hRoot ((a : ℚ) / b - y)
  push_cast at h
  exact h

/-- Catalog #165, `|b^2 A R(x)| = b^4 |A P(y)|` when `x + y = a/b`, so the
bound `1/196` at `x` becomes `1/(196 b^4)` at `y`. -/
theorem value_lower_bound_of_sum (A B C a b : ℤ) (hb : 0 < b) {x y : ℝ}
    (hsum : x + y = (a : ℝ) / b)
    (hLower : 1 / 196 ≤
      |(shiftA A b : ℝ) * eval (shiftA A b) (shiftB A B a b) (shiftC A B C a b) x|) :
    1 / (196 * (b : ℝ) ^ 4) ≤ |(A : ℝ) * eval A B C y| := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hy : (a : ℝ) / b - x = y := by linarith
  rw [eval_shift A B C a b hb.ne' x, hy] at hLower
  have hEq : |(shiftA A b : ℝ) * ((b : ℝ) ^ 2 * eval A B C y)| =
      (b : ℝ) ^ 4 * |(A : ℝ) * eval A B C y| := by
    unfold shiftA
    push_cast
    rw [show (b : ℝ) ^ 2 * A * ((b : ℝ) ^ 2 * eval A B C y) =
        (b : ℝ) ^ 4 * (A * eval A B C y) by ring, abs_mul,
      abs_of_pos (pow_pos hbR 4)]
  rw [hEq] at hLower
  rw [div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg ((A : ℝ) * eval A B C y), pow_pos hbR 4]

/-- Catalog #165, the threshold `K_b = K b^2 (1 + 4 log b / log 2)` for `P`
implies the threshold `K` for `R`, whose leading coefficient is `b^2 A` and
discriminant is `b^4 D`. -/
theorem threshold_transfer {K b D α : ℝ} (hK : 0 ≤ K) (hb : 1 ≤ b) (hD : 1 ≤ D)
    (hα : 0 < α)
    (h : K * b ^ 2 * (1 + 4 * Real.log b / Real.log 2) * Real.sqrt D *
      Real.log (2 * D) < Real.log α) :
    K * Real.sqrt (b ^ 4 * D) * Real.log (2 * (b ^ 4 * D)) < Real.log (b ^ 2 * α) := by
  have hb0 : 0 < b := by linarith
  have hD0 : 0 < D := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : 0 ≤ Real.log b := Real.log_nonneg hb
  have hlog2D : Real.log 2 ≤ Real.log (2 * D) := Real.log_le_log (by norm_num) (by linarith)
  have hsqrt : Real.sqrt (b ^ 4 * D) = b ^ 2 * Real.sqrt D := by
    rw [Real.sqrt_mul (by positivity), show b ^ 4 = (b ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hpow4 := Real.log_pow b 4
  have hpow2 := Real.log_pow b 2
  push_cast at hpow4 hpow2
  have hlogMul : Real.log (2 * (b ^ 4 * D)) = Real.log (2 * D) + 4 * Real.log b := by
    rw [show 2 * (b ^ 4 * D) = b ^ 4 * (2 * D) by ring,
      Real.log_mul (by positivity) (by positivity), hpow4]
    ring
  have hlogA : Real.log (b ^ 2 * α) = Real.log α + 2 * Real.log b := by
    rw [Real.log_mul (by positivity) hα.ne', hpow2]
    ring
  have hkey : Real.log (2 * D) + 4 * Real.log b ≤
      (1 + 4 * Real.log b / Real.log 2) * Real.log (2 * D) := by
    have : 4 * Real.log b ≤ 4 * Real.log b / Real.log 2 * Real.log (2 * D) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hlog2D (by linarith)
    linarith
  have hcoef : 0 ≤ K * (b ^ 2 * Real.sqrt D) :=
    mul_nonneg hK (mul_nonneg (sq_nonneg b) (Real.sqrt_nonneg D))
  rw [hsqrt, hlogMul, hlogA]
  calc K * (b ^ 2 * Real.sqrt D) * (Real.log (2 * D) + 4 * Real.log b)
      ≤ K * (b ^ 2 * Real.sqrt D) * ((1 + 4 * Real.log b / Real.log 2) * Real.log (2 * D)) :=
        mul_le_mul_of_nonneg_left hkey hcoef
    _ = K * b ^ 2 * (1 + 4 * Real.log b / Real.log 2) * Real.sqrt D * Real.log (2 * D) := by
        ring
    _ < Real.log α := h
    _ ≤ Real.log α + 2 * Real.log b := by linarith

/-- Catalog #165 for any `x + y = a/b`, assuming the lower bound of #163 at `x`. -/
theorem criterion_of_rational_sum {K x y : ℝ} (hK : 0 ≤ K) (hP : LowerBoundPrinciple K x)
    {a b : ℤ} (hb : 0 < b) (hsum : x + y = (a : ℝ) / b)
    (A B C : ℤ) (hD : 0 < disc A B C) (hRoot : ∀ r : ℚ, eval A B C (r : ℝ) ≠ 0)
    (hLog : K * (b : ℝ) ^ 2 * (1 + 4 * Real.log b / Real.log 2) *
      Real.sqrt (disc A B C) * Real.log (2 * disc A B C) < Real.log |(A : ℝ)|) :
    1 / (196 * (b : ℝ) ^ 4) ≤ |(A : ℝ) * eval A B C y| := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hDR : (1 : ℝ) ≤ disc A B C := by exact_mod_cast hD
  have hA : (A : ℝ) ≠ 0 := by
    intro hA0
    rw [hA0, abs_zero, Real.log_zero] at hLog
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlb : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg hbR
    have h2D : 0 ≤ Real.log (2 * (disc A B C : ℝ)) := Real.log_nonneg (by linarith)
    have hT : 0 ≤ 1 + 4 * Real.log b / Real.log 2 := by
      have := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hlb) h2.le
      linarith
    have : 0 ≤ K * (b : ℝ) ^ 2 * (1 + 4 * Real.log b / Real.log 2) *
        Real.sqrt (disc A B C) * Real.log (2 * disc A B C) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK (sq_nonneg _)) hT)
        (Real.sqrt_nonneg _)) h2D
    linarith
  have hP' := hP
  unfold LowerBoundPrinciple at hP'
  apply value_lower_bound_of_sum A B C a b hb hsum
  refine hP' _ _ _ ?_ (no_rat_root_shift A B C a b hb.ne' hRoot) ?_
  · rw [disc_shift]
    exact mul_pos (pow_pos hb 4) hD
  · have hAbs : |((shiftA A b : ℤ) : ℝ)| = (b : ℝ) ^ 2 * |(A : ℝ)| := by
      unfold shiftA
      push_cast
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hDisc : ((disc (shiftA A b) (shiftB A B a b) (shiftC A B C a b) : ℤ) : ℝ) =
        (b : ℝ) ^ 4 * disc A B C := by
      rw [disc_shift, Int.cast_mul, Int.cast_pow]
    rw [hAbs, hDisc]
    exact threshold_transfer hK hbR hDR (abs_pos.mpr hA) hLog

/-- Catalog #165: if `e + π = a/b` and #163 holds with constant `K`, then
`|A P(π)| ≥ 1/(196 b^4)` whenever `log |A| > K_b √D log(2D)`. -/
theorem criterion_165 {K : ℝ} (hK : 0 ≤ K) (hP : LowerBoundPrinciple K (Real.exp 1))
    {a b : ℤ} (hb : 0 < b) (hsum : Real.exp 1 + Real.pi = (a : ℝ) / b)
    (A B C : ℤ) (hD : 0 < disc A B C) (hRoot : ∀ r : ℚ, eval A B C (r : ℝ) ≠ 0)
    (hLog : K * (b : ℝ) ^ 2 * (1 + 4 * Real.log b / Real.log 2) *
      Real.sqrt (disc A B C) * Real.log (2 * disc A B C) < Real.log |(A : ℝ)|) :
    1 / (196 * (b : ℝ) ^ 4) ≤ |(A : ℝ) * eval A B C Real.pi| :=
  criterion_of_rational_sum hK hP hb hsum A B C hD hRoot hLog

/-! ## Catalog #170: an explicit irreducible quadratic from one partial quotient -/

/-- Leading coefficient of `M^2 + aLM - jL^2`, `L = qY - p`, `M = sY - r`. -/
def coefA (p q r s a j : ℤ) : ℤ := s ^ 2 + a * q * s - j * q ^ 2

/-- Linear coefficient of `M^2 + aLM - jL^2`. -/
def coefB (p q r s a j : ℤ) : ℤ := -(2 * r * s) - a * (q * r + p * s) + 2 * j * p * q

/-- Constant coefficient of `M^2 + aLM - jL^2`. -/
def coefC (p q r s a j : ℤ) : ℤ := r ^ 2 + a * p * r - j * p ^ 2

theorem eval_form (p q r s a j : ℤ) (y : ℝ) :
    eval (coefA p q r s a j) (coefB p q r s a j) (coefC p q r s a j) y =
      ((s : ℝ) * y - r) ^ 2 + (a : ℝ) * ((q : ℝ) * y - p) * ((s : ℝ) * y - r) -
        (j : ℝ) * ((q : ℝ) * y - p) ^ 2 := by
  unfold eval coefA coefB coefC
  push_cast <;> ring

/-- Catalog #170, the discriminant is `(ps - qr)^2 (a^2 + 4j)`. -/
theorem disc_form (p q r s a j : ℤ) :
    disc (coefA p q r s a j) (coefB p q r s a j) (coefC p q r s a j) =
      (p * s - q * r) ^ 2 * (a ^ 2 + 4 * j) := by
  unfold disc coefA coefB coefC
  ring

/-- Catalog #170, `a^2 + 4j` is not a square for `1 ≤ j ≤ a`. -/
theorem not_isSquare_sq_add_four_mul {a j : ℤ} (hj1 : 1 ≤ j) (hja : j ≤ a) :
    ¬ IsSquare (a ^ 2 + 4 * j) := by
  rintro ⟨n, hn⟩
  have hm : a ^ 2 + 4 * j = |n| * |n| := by rw [hn, abs_mul_abs_self]
  have hm0 : 0 ≤ |n| := abs_nonneg n
  have ha0 : 0 ≤ a := by omega
  rcases le_or_gt |n| a with h | h
  · nlinarith [mul_le_mul h h hm0 ha0]
  · rcases le_or_gt (a + 2) |n| with h' | h'
    · nlinarith [mul_le_mul h' h' (by omega) hm0]
    · have hn1 : |n| = a + 1 := by omega
      rw [hn1] at hm
      have h4 : 4 * j = 2 * a + 1 := by linear_combination hm
      omega

/-- Catalog #170, two candidates `m, m + 1` in `[1, a]` within distance `2`
of a number `t ∈ (0, a + 1)`. -/
theorem choose_pair {a : ℤ} (ha : 2 ≤ a) {t : ℝ} (ht0 : 0 < t) (ht1 : t < a + 1) :
    ∃ m : ℤ, 1 ≤ m ∧ m + 1 ≤ a ∧ |t - m| ≤ 2 ∧ |t - ((m : ℝ) + 1)| ≤ 2 := by
  have hfl : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have hlt : t < ⌊t⌋ + 1 := Int.lt_floor_add_one t
  by_cases h0 : ⌊t⌋ ≤ 0
  · have h0' : (⌊t⌋ : ℝ) ≤ 0 := by exact_mod_cast h0
    refine ⟨1, le_rfl, by omega, ?_, ?_⟩ <;> rw [Int.cast_one, abs_le] <;>
      constructor <;> linarith
  · by_cases ha' : a ≤ ⌊t⌋
    · have ha'' : (a : ℝ) ≤ ⌊t⌋ := by exact_mod_cast ha'
      refine ⟨a - 1, by omega, by omega, ?_, ?_⟩ <;>
        rw [Int.cast_sub, Int.cast_one, abs_le] <;> constructor <;> linarith
    · refine ⟨⌊t⌋, by omega, by omega, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-- One of two numbers that differ by `Q ≥ 0` has absolute value at least `Q/2`. -/
theorem half_le_abs_or (A₀ Q : ℝ) (hQ : 0 ≤ Q) : Q / 2 ≤ |A₀| ∨ Q / 2 ≤ |A₀ - Q| := by
  by_contra h
  push_neg at h
  have h1 := abs_sub_abs_le_abs_sub Q A₀
  rw [abs_of_nonneg hQ, abs_sub_comm] at h1
  linarith [h.1, h.2]

theorem coefA_succ (p q r s a j : ℤ) :
    coefA p q r s a (j + 1) = coefA p q r s a j - q ^ 2 := by
  unfold coefA
  ring

/-- Catalog #170, `|A_j| ≤ (2a + 1) q^2`. -/
theorem abs_coefA_le (p q r s a j : ℤ) (hq : 0 ≤ q) (hs : 0 ≤ s) (hsq : s ≤ q)
    (ha : 0 ≤ a) (hj1 : 1 ≤ j) (hja : j ≤ a) :
    |coefA p q r s a j| ≤ (2 * a + 1) * q ^ 2 := by
  unfold coefA
  have h1 : s * s ≤ q * q := mul_le_mul hsq hsq hs hq
  have h2 : 0 ≤ a * q * s := mul_nonneg (mul_nonneg ha hq) hs
  have h3 : a * q * s ≤ a * q * q := mul_le_mul_of_nonneg_left hsq (mul_nonneg ha hq)
  have h4 : j * q ^ 2 ≤ a * q ^ 2 := mul_le_mul_of_nonneg_right hja (sq_nonneg q)
  have h5 : 0 ≤ j * q ^ 2 := mul_nonneg (by omega) (sq_nonneg q)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg s, mul_nonneg ha (sq_nonneg q)]

/-- Catalog #170, the value at `x`: `P_j(x) = L(x)^2 (τ f - j)` and
`L(x)^2 (qτ + s)^2 = 1`. -/
theorem eval_at_point (p q r s a j : ℤ) (hdet : (p * s - q * r) ^ 2 = 1)
    {x f : ℝ} (hx : x * ((q : ℝ) * (a + f) + s) = p * (a + f) + r) :
    eval (coefA p q r s a j) (coefB p q r s a j) (coefC p q r s a j) x =
        ((q : ℝ) * x - p) ^ 2 * ((a + f) * f - j) ∧
      ((q : ℝ) * x - p) ^ 2 * ((q : ℝ) * (a + f) + s) ^ 2 = 1 := by
  have hdetR : ((p : ℝ) * s - q * r) ^ 2 = 1 := by exact_mod_cast hdet
  constructor
  · rw [eval_form]
    linear_combination (((s : ℝ) * x - r) - (a + f) * ((q : ℝ) * x - p) +
      a * ((q : ℝ) * x - p)) * hx
  · have hL : ((q : ℝ) * x - p) * ((q : ℝ) * (a + f) + s) = q * r - p * s := by
      linear_combination (q : ℝ) * hx
    calc ((q : ℝ) * x - p) ^ 2 * ((q : ℝ) * (a + f) + s) ^ 2
        = (((q : ℝ) * x - p) * ((q : ℝ) * (a + f) + s)) ^ 2 := by ring
      _ = ((q : ℝ) * r - p * s) ^ 2 := by rw [hL]
      _ = 1 := by linear_combination hdetR

/-- Catalog #170 for one admissible index `j`. -/
theorem properties_of_index (p q r s a j : ℤ) (hq : 1 ≤ q) (hs : 0 ≤ s) (hsq : s ≤ q)
    (ha : 2 ≤ a) (hj1 : 1 ≤ j) (hja : j ≤ a) (hdet : (p * s - q * r) ^ 2 = 1)
    {x f : ℝ} (hf0 : 0 < f) (hx : x * ((q : ℝ) * (a + f) + s) = p * (a + f) + r)
    (htj : |(a + f) * f - j| ≤ 2)
    (hlow : (q : ℝ) ^ 2 / 2 ≤ |(coefA p q r s a j : ℝ)|) :
    disc (coefA p q r s a j) (coefB p q r s a j) (coefC p q r s a j) = a ^ 2 + 4 * j ∧
      ¬ IsSquare (disc (coefA p q r s a j) (coefB p q r s a j) (coefC p q r s a j)) ∧
      (∀ y : ℚ, eval (coefA p q r s a j) (coefB p q r s a j) (coefC p q r s a j) (y : ℝ) ≠ 0) ∧
      (q : ℝ) ^ 2 / 2 ≤ |(coefA p q r s a j : ℝ)| ∧
      |(coefA p q r s a j : ℝ)| ≤ (2 * a + 1) * (q : ℝ) ^ 2 ∧
      |(coefA p q r s a j : ℝ) *
          eval (coefA p q r s a j) (coefB p q r s a j) (coefC p q r s a j) x| ≤
        2 * (2 * a + 1) / (a : ℝ) ^ 2 := by
  have hDisc : disc (coefA p q r s a j) (coefB p q r s a j) (coefC p q r s a j) =
      a ^ 2 + 4 * j := by
    rw [disc_form, hdet, one_mul]
  have hNS := not_isSquare_sq_add_four_mul hj1 hja
  have hUpZ := abs_coefA_le p q r s a j (by omega) hs hsq (by omega) hj1 hja
  have hUp : |(coefA p q r s a j : ℝ)| ≤ (2 * a + 1) * (q : ℝ) ^ 2 := by
    exact_mod_cast hUpZ
  have hNS' : ¬ IsSquare (disc (coefA p q r s a j) (coefB p q r s a j) (coefC p q r s a j)) := by
    rw [hDisc]
    exact hNS
  refine ⟨hDisc, hNS', eval_rat_ne_zero_of_not_isSquare _ _ _ hNS', hlow, hUp, ?_⟩
  obtain ⟨hEval, hLsq⟩ := eval_at_point p q r s a j hdet hx
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hsR : (0 : ℝ) ≤ s := by exact_mod_cast hs
  have hqa : 0 < (q : ℝ) * a := mul_pos (by linarith) (by linarith)
  have hden : (q : ℝ) * a ≤ (q : ℝ) * (a + f) + s := by
    nlinarith [mul_pos (by linarith : (0 : ℝ) < q) hf0]
  have hL2 : ((q : ℝ) * x - p) ^ 2 ≤ 1 / ((q : ℝ) * a) ^ 2 := by
    have hsq' : ((q : ℝ) * a) ^ 2 ≤ ((q : ℝ) * (a + f) + s) ^ 2 :=
      pow_le_pow_left₀ hqa.le hden 2
    rw [le_div_iff₀ (pow_pos hqa 2)]
    nlinarith [mul_le_mul_of_nonneg_left hsq' (sq_nonneg ((q : ℝ) * x - p))]
  rw [hEval, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ((q : ℝ) * x - p))]
  calc |(coefA p q r s a j : ℝ)| * (((q : ℝ) * x - p) ^ 2 * |(a + f) * f - j|)
      ≤ ((2 * a + 1) * (q : ℝ) ^ 2) * (1 / ((q : ℝ) * a) ^ 2 * 2) :=
        mul_le_mul hUp (mul_le_mul hL2 htj (abs_nonneg _) (by positivity))
          (mul_nonneg (sq_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans hUp)
    _ = 2 * (2 * a + 1) / (a : ℝ) ^ 2 := by
        have hq0 : (q : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < q).ne'
        have ha0 : (a : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < a).ne'
        field_simp <;> ring

/-- Catalog #170. Let `p/q` and `r/s` be consecutive convergents of `x`
(`p/q` the later one), with next complete quotient `τ = a + f`, `a ≥ 2`,
`0 < f < 1`. Then some `j ∈ [1, a]` gives `P_j = M^2 + aLM - jL^2` with
`D_j = a^2 + 4j` not a square (so `P_j` has no rational root),
`q^2/2 ≤ |A_j| ≤ (2a+1) q^2` and `|A_j P_j(x)| ≤ 2(2a+1)/a^2`. -/
theorem exists_irreducible_quadratic (p q r s a : ℤ) (hq : 1 ≤ q) (hs : 0 ≤ s)
    (hsq : s ≤ q) (ha : 2 ≤ a) (hdet : (p * s - q * r) ^ 2 = 1)
    {x f : ℝ} (hf0 : 0 < f) (hf1 : f < 1)
    (hx : x * ((q : ℝ) * (a + f) + s) = p * (a + f) + r) :
    ∃ j : ℤ, 1 ≤ j ∧ j ≤ a ∧
      disc (coefA p q r s a j) (coefB p q r s a j) (coefC p q r s a j) = a ^ 2 + 4 * j ∧
      ¬ IsSquare (disc (coefA p q r s a j) (coefB p q r s a j) (coefC p q r s a j)) ∧
      (∀ y : ℚ, eval (coefA p q r s a j) (coefB p q r s a j) (coefC p q r s a j) (y : ℝ) ≠ 0) ∧
      (q : ℝ) ^ 2 / 2 ≤ |(coefA p q r s a j : ℝ)| ∧
      |(coefA p q r s a j : ℝ)| ≤ (2 * a + 1) * (q : ℝ) ^ 2 ∧
      |(coefA p q r s a j : ℝ) *
          eval (coefA p q r s a j) (coefB p q r s a j) (coefC p q r s a j) x| ≤
        2 * (2 * a + 1) / (a : ℝ) ^ 2 := by
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hτ : 0 < (a : ℝ) + f := by linarith
  have ht0 : 0 < ((a : ℝ) + f) * f := mul_pos hτ hf0
  have ht1 : ((a : ℝ) + f) * f < a + 1 := by
    have := mul_lt_mul_of_pos_left hf1 hτ
    linarith
  obtain ⟨m, hm1, hma, hdm, hdm1⟩ := choose_pair ha ht0 ht1
  rcases half_le_abs_or (coefA p q r s a m : ℝ) ((q : ℝ) ^ 2) (sq_nonneg _) with h | h
  · exact ⟨m, hm1, by omega, properties_of_index p q r s a m hq hs hsq ha hm1 (by omega)
      hdet hf0 hx hdm h⟩
  · have hcast : ((coefA p q r s a (m + 1) : ℤ) : ℝ) = (coefA p q r s a m : ℝ) - (q : ℝ) ^ 2 := by
      rw [coefA_succ, Int.cast_sub, Int.cast_pow]
    have htj : |((a : ℝ) + f) * f - ((m + 1 : ℤ) : ℝ)| ≤ 2 := by
      rw [Int.cast_add, Int.cast_one]
      exact hdm1
    refine ⟨m + 1, by omega, hma, properties_of_index p q r s a (m + 1) hq hs hsq ha
      (by omega) hma hdet hf0 hx htj ?_⟩
    rw [hcast]
    exact h

/-- Catalog #170, `log |A_j| ≥ 2 log q - log 2`. -/
theorem log_lower_of_half_sq_le {q A : ℝ} (hq : 0 < q) (h : q ^ 2 / 2 ≤ A) :
    2 * Real.log q - Real.log 2 ≤ Real.log A := by
  have hpow := Real.log_pow q 2
  push_cast at hpow
  have hdiv : Real.log (q ^ 2 / 2) = Real.log (q ^ 2) - Real.log 2 :=
    Real.log_div (by positivity) (by norm_num)
  have hle : Real.log (q ^ 2 / 2) ≤ Real.log A := Real.log_le_log (by positivity) h
  linarith

/-! ## Catalog #171: the integer basis -/

/-- Coefficient rows (`Y^2, Y, 1`) of `L^2`, `L(M + aL)` and `M^2 + aLM - jL^2`. -/
def basisMatrix (p q r s a j : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![q ^ 2, -(2 * p * q), p ^ 2;
     q * s + a * q ^ 2, -(q * r + p * s) - 2 * a * p * q, p * r + a * p ^ 2;
     coefA p q r s a j, coefB p q r s a j, coefC p q r s a j]

/-- Catalog #171, the second row is `L(M + aL)`. -/
theorem second_row_eval (p q r s a : ℤ) (y : ℝ) :
    ((q * s + a * q ^ 2 : ℤ) : ℝ) * y ^ 2 + ((-(q * r + p * s) - 2 * a * p * q : ℤ) : ℝ) * y +
        ((p * r + a * p ^ 2 : ℤ) : ℝ) =
      ((q : ℝ) * y - p) * (((s : ℝ) * y - r) + a * ((q : ℝ) * y - p)) := by
  push_cast <;> ring

/-- Catalog #171, the determinant is `(ps - qr)^3`. -/
theorem basisMatrix_det (p q r s a j : ℤ) :
    (basisMatrix p q r s a j).det = (p * s - q * r) ^ 3 := by
  rw [Matrix.det_fin_three]
  simp [basisMatrix, coefA, coefB, coefC]
  ring

/-- Catalog #171, the three polynomials form an integer basis: the coefficient
matrix is invertible over `ℤ`. -/
theorem basisMatrix_isUnit (p q r s a j : ℤ) (hdet : (p * s - q * r) ^ 2 = 1) :
    IsUnit (basisMatrix p q r s a j) := by
  rw [Matrix.isUnit_iff_isUnit_det, basisMatrix_det]
  have hu : IsUnit (p * s - q * r) :=
    IsUnit.of_mul_eq_one (p * s - q * r) (by rw [← sq]; exact hdet)
  exact hu.pow 3

/-- Catalog #171, `P_0 = L^2` vanishes only at `p/q`. -/
theorem L_sq_eq_zero_iff (p q : ℤ) (hq : q ≠ 0) (y : ℝ) :
    ((q : ℝ) * y - p) ^ 2 = 0 ↔ y = (p : ℝ) / q := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [pow_eq_zero_iff two_ne_zero, sub_eq_zero, eq_div_iff hq', mul_comm]

/-- Catalog #171, `P_2(p/q) = 1/q^2`, so `P_0` and `P_2` have no common root. -/
theorem eval_at_convergent (p q r s a j : ℤ) (hq : q ≠ 0)
    (hdet : (p * s - q * r) ^ 2 = 1) :
    eval (coefA p q r s a j) (coefB p q r s a j) (coefC p q r s a j) ((p : ℝ) / q) =
      1 / (q : ℝ) ^ 2 := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hd : ((p : ℝ) * s - q * r) ^ 2 = 1 := by exact_mod_cast hdet
  have hqy : (q : ℝ) * ((p : ℝ) / q) = p := mul_div_cancel₀ (p : ℝ) hq'
  have key : (q : ℝ) ^ 2 *
      eval (coefA p q r s a j) (coefB p q r s a j) (coefC p q r s a j) ((p : ℝ) / q) = 1 := by
    rw [eval_form]
    linear_combination
      ((s : ℝ) * ((q : ℝ) * s * ((p : ℝ) / q) + p * s - 2 * q * r) +
        (a : ℝ) * (q : ℝ) ^ 2 * ((s : ℝ) * ((p : ℝ) / q) - r) -
        (j : ℝ) * (q : ℝ) ^ 2 * ((q : ℝ) * ((p : ℝ) / q) - p)) * hqy + hd
  rw [eq_div_iff (pow_ne_zero 2 hq')]
  linarith

end EPi.SmallDiscriminant

#print axioms EPi.SmallDiscriminant.eval_rat_ne_zero_of_not_isSquare
#print axioms EPi.SmallDiscriminant.root_error_lower_bound
#print axioms EPi.SmallDiscriminant.criterion_164
#print axioms EPi.SmallDiscriminant.criterion_165
#print axioms EPi.SmallDiscriminant.exists_irreducible_quadratic
#print axioms EPi.SmallDiscriminant.log_lower_of_half_sq_le
#print axioms EPi.SmallDiscriminant.basisMatrix_isUnit
#print axioms EPi.SmallDiscriminant.eval_at_convergent
