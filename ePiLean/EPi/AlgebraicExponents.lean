import EPi.ExpSumCriteria

/-! Algebraic consequences of the formalized Hermite–Lindemann theorem. -/

noncomputable section

namespace EPi.AlgebraicExponents

open ExpSumCriteria

/-- If the sum and product of two complex numbers are algebraic, so is the
first number. The square of their difference is the discriminant. -/
private theorem algebraic_of_sum_and_product {u v : ℂ}
    (hSum : IsAlgebraic ℚ (u + v)) (hProd : IsAlgebraic ℚ (u * v)) :
    IsAlgebraic ℚ u := by
  have hFour : IsAlgebraic ℚ (4 : ℂ) := by
    simpa using (isAlgebraic_algebraMap (A := ℂ) (4 : ℚ))
  have hDiffSq : IsAlgebraic ℚ ((u - v) ^ 2) := by
    rw [show (u - v) ^ 2 = (u + v) ^ 2 - 4 * (u * v) by ring]
    exact (hSum.pow 2).sub (hFour.mul hProd)
  have hDiff := IsAlgebraic.of_pow (by decide : 0 < 2) hDiffSq
  have hTwo : IsAlgebraic ℚ (2 : ℂ) := by
    simpa using (isAlgebraic_algebraMap (A := ℂ) (2 : ℚ))
  rw [show u = ((u + v) + (u - v)) / 2 by ring]
  exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).div_mem
    (mem_algebraicClosure_iff.mpr (hSum.add hDiff)) (mem_algebraicClosure_iff.mpr hTwo))

/-- Catalog #1. At least one of the sum and product of e and π is
transcendental over ℚ. -/
theorem sum_or_product_transcendental :
    Transcendental ℚ sumEP ∨ Transcendental ℚ (Complex.exp 1 * (Real.pi : ℂ)) := by
  by_cases h : IsAlgebraic ℚ sumEP
  · right
    intro hp
    exact transcendental_e ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr
      (algebraic_of_sum_and_product h hp))
  · exact Or.inl h

/-- An algebraic exponential remains algebraic when its exponent is
multiplied by a rational number. -/
private theorem exp_rat_mul_isAlgebraic (K : Type*) [Field K] [Algebra K ℂ]
    (q : ℚ) {z : ℂ} (hz : IsAlgebraic K (Complex.exp z)) :
    IsAlgebraic K (Complex.exp ((q : ℂ) * z)) := by
  have hDen : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hRat : (q.den : ℂ) * (q : ℂ) = (q.num : ℂ) := by
    rw [Rat.cast_def]
    field_simp [hDen]
  apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero q.den_ne_zero)
  rw [← Complex.exp_nat_mul, ← mul_assoc, hRat, Complex.exp_int_mul]
  exact mem_algebraicClosure_iff.mp
    ((algebraicClosure K ℂ).pow_mem (mem_algebraicClosure_iff.mpr hz) q.num)

/-- Catalog #154, the algebraicity step in passing from basis phases to
their whole rational span. It holds for any finite family of exponents. -/
theorem exponential_algebraic_on_span {n : ℕ} (v : Fin n → ℂ) {x : ℂ}
    (hx : x ∈ Submodule.span ℚ (Set.range v)) :
    IsAlgebraic (phaseField v) (Complex.exp x) := by
  refine Submodule.span_induction (p := fun z _ => IsAlgebraic (phaseField v) (Complex.exp z))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    let y : phaseField v := ⟨_, IntermediateField.subset_adjoin Alg _ ⟨i, rfl⟩⟩
    exact isAlgebraic_algebraMap y
  · rw [Complex.exp_zero]
    exact isAlgebraic_one
  · intro a b _ _ ha hb
    rw [Complex.exp_add]
    exact ha.mul hb
  · intro q z _ hz
    simpa [Algebra.smul_def] using exp_rat_mul_isAlgebraic (phaseField v) q hz

/-- Catalog #147 and its converse. For algebraic exponents, algebraicity
over the exponential field of an independent family is exactly rational
span membership. -/
theorem exponential_algebraic_iff_mem_span {n : ℕ} (v : Fin n → ℂ)
    (hAlg : ∀ i, IsAlgebraic ℚ (v i)) (hLin : LinearIndependent ℚ v)
    {x : ℂ} (hx : IsAlgebraic ℚ x) :
    IsAlgebraic (phaseField v) (Complex.exp x) ↔ x ∈ Submodule.span ℚ (Set.range v) :=
  ⟨exponent_mem_span v hAlg hLin hx, exponential_algebraic_on_span v⟩

end EPi.AlgebraicExponents

#print axioms EPi.AlgebraicExponents.sum_or_product_transcendental
#print axioms EPi.AlgebraicExponents.exponential_algebraic_on_span
#print axioms EPi.AlgebraicExponents.exponential_algebraic_iff_mem_span
