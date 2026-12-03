import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic
import Diaz.LindemannWeierstrass

namespace EPi.TrigonometricCriteria

open Polynomial.Chebyshev

/-- Catalog #4, the displayed Chebyshev equivalence. The two disjuncts
explicitly represent the signs in the rational linear relation. -/
theorem chebyshev_cos_iff (p q : ℤ) (hq : q ≠ 0) (x : ℝ) :
    (T ℝ q).eval (Real.cos x) = (-1 : ℝ) ^ q * (T ℝ p).eval (Real.cos 1) ↔
      ∃ k : ℤ,
        x = (p : ℝ) / q + (1 + 2 * (k : ℝ) / q) * Real.pi ∨
        x = -(p : ℝ) / q + (1 + 2 * (k : ℝ) / q) * Real.pi := by
  have hqReal : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [T_real_cos, T_real_cos, mul_one, ← Real.cos_add_int_mul_pi, eq_comm,
    Real.cos_eq_cos_iff]
  constructor
  · rintro ⟨k, hp | hp⟩
    · refine ⟨k, Or.inl ?_⟩
      apply mul_left_cancel₀ hqReal
      rw [hp]
      field_simp [hqReal]
      ring
    · refine ⟨k - q, Or.inr ?_⟩
      apply mul_left_cancel₀ hqReal
      rw [hp]
      push_cast
      field_simp [hqReal]
      ring
  · rintro ⟨k, hp | hp⟩
    · refine ⟨k, Or.inl ?_⟩
      rw [hp]
      field_simp [hqReal]
      ring
    · refine ⟨k + q, Or.inr ?_⟩
      rw [hp]
      push_cast
      field_simp [hqReal]
      ring

/-- Catalog #4, a rational sum forces the Chebyshev relation. -/
theorem chebyshev_cos_of_rational_sum (p q : ℤ) (hq : q ≠ 0)
    (h : Real.exp 1 + Real.pi = (p : ℝ) / q) :
    (T ℝ q).eval (Real.cos (Real.exp 1)) =
      (-1 : ℝ) ^ q * (T ℝ p).eval (Real.cos 1) := by
  apply (chebyshev_cos_iff p q hq _).mpr
  refine ⟨-q, Or.inl ?_⟩
  have hqReal : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  push_cast
  field_simp [hqReal] at h ⊢
  linarith

/-- Catalog #7, exact equality of errors under reflection of a rational
approximant through a fixed rational sum. -/
theorem abs_error_reflect (a b p q : ℝ) (hb : b ≠ 0) (hq : q ≠ 0) :
    |(a / b - Real.exp 1) - (a * q - b * p) / (b * q)| =
      |Real.exp 1 - p / q| := by
  rw [show (a / b - Real.exp 1) - (a * q - b * p) / (b * q) =
      -(Real.exp 1 - p / q) by field_simp [hb, hq]; ring, abs_neg]

end EPi.TrigonometricCriteria

namespace EPi.TrigonometricCriteria

open Polynomial.Chebyshev

private theorem rat_affine_pi_unique (a b c d : ℚ)
    (h : (a : ℝ) + (b : ℝ) * Real.pi = (c : ℝ) + (d : ℝ) * Real.pi) :
    a = c ∧ b = d := by
  have hBD : b = d := by
    by_contra hne
    have hSub : (b : ℝ) - (d : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    have hPi : Real.pi = (((c - a) / (b - d) : ℚ) : ℝ) := by
      push_cast
      apply (eq_div_iff hSub).2
      linear_combination h
    exact irrational_pi ⟨_, hPi.symm⟩
  subst d
  exact ⟨by exact_mod_cast (add_right_cancel h), rfl⟩

private theorem rat_part_eq_of_signed_affines {a b c d : ℚ} {x : ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (h₁ : x = (a : ℝ) + (b : ℝ) * Real.pi ∨ x = ((-a : ℚ) : ℝ) + (b : ℝ) * Real.pi)
    (h₂ : x = (c : ℝ) + (d : ℝ) * Real.pi ∨ x = ((-c : ℚ) : ℝ) + (d : ℝ) * Real.pi) :
    a = c := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact (rat_affine_pi_unique a b c d (h₁.symm.trans h₂)).1
  · have h := (rat_affine_pi_unique a b (-c) d (h₁.symm.trans h₂)).1
    linarith
  · have h := (rat_affine_pi_unique (-a) b c d (h₁.symm.trans h₂)).1
    linarith
  · exact neg_inj.mp (rat_affine_pi_unique (-a) b (-c) d (h₁.symm.trans h₂)).1

/-- Catalog #4. There is at most one positive reduced candidate pair. -/
theorem chebyshev_positive_coprime_candidate_unique (p q p' q' : ℤ)
    (hp : 0 < p) (hq : 0 < q) (hp' : 0 < p') (hq' : 0 < q')
    (hCoprime : Nat.Coprime p.natAbs q.natAbs)
    (hCoprime' : Nat.Coprime p'.natAbs q'.natAbs)
    (h : (T ℝ q).eval (Real.cos (Real.exp 1)) = (-1 : ℝ) ^ q * (T ℝ p).eval (Real.cos 1))
    (h' : (T ℝ q').eval (Real.cos (Real.exp 1)) = (-1 : ℝ) ^ q' * (T ℝ p').eval (Real.cos 1)) :
    p = p' ∧ q = q' := by
  obtain ⟨k, hk⟩ := (chebyshev_cos_iff p q hq.ne' _).mp h
  obtain ⟨k', hk'⟩ := (chebyshev_cos_iff p' q' hq'.ne' _).mp h'
  apply Rat.div_int_inj hq hq' hCoprime hCoprime'
  apply rat_part_eq_of_signed_affines
    (b := 1 + 2 * (k : ℚ) / q) (d := 1 + 2 * (k' : ℚ) / q') (x := Real.exp 1)
  · exact div_pos (by exact_mod_cast hp) (by exact_mod_cast hq)
  · exact div_pos (by exact_mod_cast hp') (by exact_mod_cast hq')
  · push_cast
    simpa only [neg_div] using hk
  · push_cast
    simpa only [neg_div] using hk'

private theorem real_pi_transcendental : Transcendental ℚ Real.pi := by
  intro hPi
  have hPiC : IsAlgebraic ℚ (Real.pi : ℂ) :=
    hPi.algHom ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)
  have hI : IsAlgebraic ℚ Complex.I := by
    apply IsAlgebraic.of_pow (by decide : 0 < (2 : ℕ))
    rw [Complex.I_sq]
    exact isAlgebraic_one.neg
  have hPiNonzero : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hL := transcendental_exp (mul_ne_zero hPiNonzero Complex.I_ne_zero)
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr (hPiC.mul hI))
  apply hL
  rw [Complex.exp_pi_mul_I]
  exact isAlgebraic_one.neg

private theorem transcendental_rat_affine_pi (a b : ℚ) (hb : b ≠ 0) :
    Transcendental ℚ ((a : ℝ) + (b : ℝ) * Real.pi) := by
  intro h
  have hbReal : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  apply real_pi_transcendental
  have hPi : Real.pi = (((a : ℝ) + (b : ℝ) * Real.pi) - (a : ℝ)) / (b : ℝ) := by
    apply (eq_div_iff hbReal).2
    ring
  rw [hPi]
  exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℝ).div_mem
    (mem_algebraicClosure_iff.mpr (h.sub (isAlgebraic_ratCast ℚ a)))
    (mem_algebraicClosure_iff.mpr (isAlgebraic_ratCast ℚ b)))

private theorem sum_classify_from_affine (a : ℚ) (q k : ℤ) (hq : q ≠ 0)
    (h : Real.exp 1 + Real.pi = (a : ℝ) + ((2 + 2 * (k : ℚ) / q : ℚ) : ℝ) * Real.pi) :
    (k = -q → ∃ r : ℚ, Real.exp 1 + Real.pi = (r : ℝ)) ∧
      (k ≠ -q → Transcendental ℚ (Real.exp 1 + Real.pi)) := by
  have hqRat : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  constructor
  · intro hk
    refine ⟨a, ?_⟩
    rw [h, hk, Int.cast_neg]
    have hZero : (2 + 2 * -(q : ℚ) / q : ℚ) = 0 := by
      field_simp [hqRat]
      ring
    rw [hZero, Rat.cast_zero, zero_mul, add_zero]
  · intro hk
    rw [h]
    apply transcendental_rat_affine_pi
    intro hZero
    apply hk
    have hZero' : (k : ℚ) = -(q : ℚ) := by
      field_simp [hqRat] at hZero
      linarith
    exact_mod_cast hZero'

/-- Catalog #4. The period index `-q` gives a rational sum, and all
other branches give a transcendental sum. -/
theorem sum_classify_of_chebyshev_branch (p q k : ℤ) (hq : q ≠ 0)
    (h :
      Real.exp 1 = (p : ℝ) / q + (1 + 2 * (k : ℝ) / q) * Real.pi ∨
      Real.exp 1 = -(p : ℝ) / q + (1 + 2 * (k : ℝ) / q) * Real.pi) :
    (k = -q → ∃ r : ℚ, Real.exp 1 + Real.pi = (r : ℝ)) ∧
      (k ≠ -q → Transcendental ℚ (Real.exp 1 + Real.pi)) := by
  rcases h with h | h
  · apply sum_classify_from_affine ((p : ℚ) / q) q k hq
    push_cast
    rw [h]
    ring
  · apply sum_classify_from_affine (-(p : ℚ) / q) q k hq
    push_cast
    rw [h]
    ring

/-- Catalog #4. If every positive reduced candidate is ruled out, the sum
is irrational. -/
theorem irrational_sum_of_no_chebyshev_candidate
    (hNone : ∀ p q : ℤ, 0 < p → 0 < q → Nat.Coprime p.natAbs q.natAbs →
      (T ℝ q).eval (Real.cos (Real.exp 1)) ≠ (-1 : ℝ) ^ q * (T ℝ p).eval (Real.cos 1)) :
    Irrational (Real.exp 1 + Real.pi) := by
  rintro ⟨r, hr⟩
  have hq : 0 < (r.den : ℤ) := by exact_mod_cast r.den_pos
  have hqReal : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hCast : (r.num : ℝ) / r.den = (r : ℝ) := by exact_mod_cast r.num_div_den
  have hSum : Real.exp 1 + Real.pi = (r.num : ℝ) / (r.den : ℤ) := by
    exact hr.symm.trans (by simpa using hCast.symm)
  have hpReal : 0 < (r.num : ℝ) := by
    have hRatio : 0 < (r.num : ℝ) / r.den := by rw [hCast, hr]; positivity
    simpa using (lt_div_iff₀ hqReal).mp hRatio
  have hp : 0 < r.num := by exact_mod_cast hpReal
  exact hNone r.num r.den hp hq (by simpa using r.reduced)
    (chebyshev_cos_of_rational_sum r.num r.den hq.ne' hSum)

end EPi.TrigonometricCriteria

#print axioms EPi.TrigonometricCriteria.chebyshev_cos_iff
#print axioms EPi.TrigonometricCriteria.chebyshev_cos_of_rational_sum
#print axioms EPi.TrigonometricCriteria.abs_error_reflect
#print axioms EPi.TrigonometricCriteria.chebyshev_positive_coprime_candidate_unique
#print axioms EPi.TrigonometricCriteria.sum_classify_of_chebyshev_branch
#print axioms EPi.TrigonometricCriteria.irrational_sum_of_no_chebyshev_candidate
