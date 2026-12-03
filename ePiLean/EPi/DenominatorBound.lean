import Mathlib.Tactic

/-!
Denominator lower bound lemma (drafted by Claude, compiled with Lean 4.36.0).

If x = p / q and a / b ≠ x, then q * b * |x - a / b| ≥ 1.
Hence q ≥ 1 / (b * |x - a / b|).

The numerical step (an Arb ball enclosure of e + π and a convergent a / b
with about 501,211 digits) is done in `epi_bound.py` and is NOT formalized here.
-/

namespace EPi.DenominatorBound

theorem one_le_mul_abs_sub {x : ℝ} {p a : ℤ} {q b : ℕ} (hq : 0 < q) (hb : 0 < b)
    (hx : x = p / q) (hne : x ≠ a / b) :
    1 ≤ (q : ℝ) * b * |x - a / b| := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hqb : (0 : ℝ) < (q : ℝ) * b := by positivity
  have hkey : (q : ℝ) * b * (x - a / b) = ((p * b - a * q : ℤ) : ℝ) := by
    subst hx
    push_cast
    field_simp
  have hz : (p * b - a * q : ℤ) ≠ 0 := by
    intro h
    apply hne
    have h0 : (q : ℝ) * b * (x - a / b) = 0 := by
      rw [hkey]; exact_mod_cast h
    have := (mul_eq_zero.mp h0).resolve_left hqb.ne'
    linarith
  have h1 : (1 : ℝ) ≤ |((p * b - a * q : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz
  calc (1 : ℝ) ≤ |((p * b - a * q : ℤ) : ℝ)| := h1
    _ = |(q : ℝ) * b * (x - a / b)| := by rw [hkey]
    _ = (q : ℝ) * b * |x - a / b| := by rw [abs_mul, abs_of_pos hqb]

/-- Form used with a certified upper bound δ for |x - a / b|. -/
theorem lt_den_of_close {x δ : ℝ} {p a : ℤ} {q b : ℕ} (hq : 0 < q) (hb : 0 < b)
    (hx : x = p / q) (hne : x ≠ a / b) (hδ : |x - a / b| < δ) :
    1 / ((b : ℝ) * δ) < q := by
  have hmain := one_le_mul_abs_sub hq hb hx hne
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have habs : 0 < |x - a / b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hδpos : 0 < δ := lt_trans habs hδ
  rw [div_lt_iff₀ (by positivity)]
  calc (1 : ℝ) ≤ (q : ℝ) * b * |x - a / b| := hmain
    _ < (q : ℝ) * b * δ := by
      exact mul_lt_mul_of_pos_left hδ (by positivity)
    _ = (q : ℝ) * ((b : ℝ) * δ) := by ring

end EPi.DenominatorBound

#print axioms EPi.DenominatorBound.one_le_mul_abs_sub
#print axioms EPi.DenominatorBound.lt_den_of_close
