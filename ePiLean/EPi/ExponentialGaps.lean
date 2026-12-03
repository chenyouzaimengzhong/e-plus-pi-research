import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic

/-! Algebraic and combinatorial steps in the exponential gap criterion. -/

namespace EPi.ExponentialGaps

private theorem algebraic_of_positive_zpow {L : ℂ} {d : ℤ} (hd : 0 < d)
    (h : IsAlgebraic ℚ (L ^ d)) : IsAlgebraic ℚ L := by
  have hNat : 0 < d.toNat := by omega
  apply IsAlgebraic.of_pow hNat
  rwa [← zpow_natCast, Int.toNat_of_nonneg hd.le]

/-- Catalog #106, distinct integer powers of a transcendental number
cannot be rational multiples of each other. -/
theorem index_eq_of_power_mem_span {L : ℂ} (hL : Transcendental ℚ L)
    {m n : ℤ} (h : L ^ m ∈ Submodule.span ℚ ({L ^ n} : Set ℂ)) :
    m = n := by
  have hL₀ : L ≠ 0 := by
    intro hz
    apply hL
    rw [hz]
    exact isAlgebraic_zero
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h
  change (q : ℂ) * L ^ n = L ^ m at hq
  have hDiv : L ^ (m - n) = (q : ℂ) := by
    rw [zpow_sub₀ hL₀, ← hq, mul_div_cancel_right₀ _ (zpow_ne_zero _ hL₀)]
  have hAlg : IsAlgebraic ℚ (L ^ (m - n)) := by
    rw [hDiv]
    exact isAlgebraic_algebraMap q
  rcases lt_trichotomy n m with hnm | hEq | hmn
  · exact (hL (algebraic_of_positive_zpow (sub_pos.mpr hnm) hAlg)).elim
  · exact hEq.symm
  · have hInv : IsAlgebraic ℚ (L ^ (-(m - n))) := by
      rw [zpow_neg]
      exact mem_algebraicClosure_iff.mp
        ((algebraicClosure ℚ ℂ).inv_mem (mem_algebraicClosure_iff.mpr hAlg))
    exact (hL (algebraic_of_positive_zpow (by omega) hInv)).elim

/-- Catalog #106, uniqueness of a starting index assuming the
one-dimensional exponent overlap. The overlap is the input supplied by
the Waldschmidt argument in the research notes. -/
theorem unique_gap_of_span_overlap {L : ℂ} (hL : Transcendental ℚ L)
    (A : Submodule ℚ ℂ) (a d : ℤ)
    (hOverlap : ∀ z ∈ A, L ^ d * z ∈ A → z ∈ Submodule.span ℚ ({L ^ a} : Set ℂ))
    {n : ℤ} (hn : L ^ n ∈ A) (hnd : L ^ (n + d) ∈ A) :
    n = a := by
  have hL₀ : L ≠ 0 := by
    intro hz
    apply hL
    rw [hz]
    exact isAlgebraic_zero
  apply index_eq_of_power_mem_span hL
  apply hOverlap _ hn
  rw [mul_comm, ← zpow_add₀ hL₀]
  exact hnd

/-- Catalog #106, the adjacent-index implication from gap uniqueness.
A known pair in the absolute algebraic set rules out index zero in the
relative algebraic set. -/
theorem zero_not_mem_of_adjacent_gap (I J : Set ℤ) (hOne : (1 : ℤ) ∈ I)
    (hZeroJ : (0 : ℤ) ∉ J)
    (hUnique : ∀ a b, a ∈ J → b ∈ J → a < b →
      ∀ n ∈ I, n + (b - a) ∈ I → n = a)
    (hAdjacent : ∃ a : ℤ, a ∈ J ∧ a + 1 ∈ J) :
    (0 : ℤ) ∉ I := by
  intro hZeroI
  obtain ⟨a, ha, haNext⟩ := hAdjacent
  have hz : 0 = a := hUnique a (a + 1) ha haNext (by omega) 0 hZeroI (by
    convert hOne using 1
    omega)
  exact hZeroJ (hz.symm ▸ ha)

end EPi.ExponentialGaps

#print axioms EPi.ExponentialGaps.index_eq_of_power_mem_span
#print axioms EPi.ExponentialGaps.unique_gap_of_span_overlap
#print axioms EPi.ExponentialGaps.zero_not_mem_of_adjacent_gap
