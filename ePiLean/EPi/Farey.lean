import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! The denominator certificate used in the factorial prefix calculations. -/

namespace EPi.Farey

/-- Catalog #25, the denominator identity for a fraction strictly between
unimodular neighbors, including the equality case. -/
theorem denominator_bound (a b c d p q : ℤ) (hb : 0 < b) (hd : 0 < d)
    (hDet : b * c - a * d = 1) (hLeft : a * q < b * p) (hRight : d * p < c * q) :
    b + d ≤ q ∧ (q = b + d → p = a + c) := by
  let left := b * p - a * q
  let right := c * q - d * p
  have hLeftPos : 1 ≤ left := by dsimp [left]; omega
  have hRightPos : 1 ≤ right := by dsimp [right]; omega
  have hIdentity : d * left + b * right = q := by
    calc
      _ = (b * c - a * d) * q := by dsimp [left, right]; ring
      _ = _ := by rw [hDet, one_mul]
  have hD : d ≤ d * left := by
    simpa using mul_le_mul_of_nonneg_left hLeftPos hd.le
  have hB : b ≤ b * right := by
    simpa using mul_le_mul_of_nonneg_left hRightPos hb.le
  refine ⟨by omega, ?_⟩
  intro hq
  have hOne : left = 1 := by
    by_contra h
    have hTwo : 2 ≤ left := by omega
    have hDouble := mul_le_mul_of_nonneg_left hTwo hd.le
    nlinarith
  have hpEq : b * p - a * q = 1 := hOne
  apply mul_left_cancel₀ hb.ne'
  linear_combination hpEq - hDet + a * hq

private theorem denominator_bound_for_rat (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d)
    (hDet : b * c - a * d = 1) {r : ℚ}
    (hLeft : (a : ℚ) / b < r) (hRight : r < (c : ℚ) / d) :
    b + d ≤ (r.den : ℤ) ∧ ((r.den : ℤ) = b + d → r.num = a + c) := by
  have hbQ : 0 < (b : ℚ) := by exact_mod_cast hb
  have hdQ : 0 < (d : ℚ) := by exact_mod_cast hd
  have hrQ : 0 < (r.den : ℚ) := by exact_mod_cast r.den_pos
  rw [← r.num_div_den] at hLeft hRight
  refine denominator_bound a b c d r.num r.den hb hd hDet ?_ ?_
  · have h := (div_lt_div_iff₀ hbQ hrQ).mp hLeft
    rw [mul_comm (r.num : ℚ) (b : ℚ)] at h
    exact_mod_cast h
  · have h := (div_lt_div_iff₀ hrQ hdQ).mp hRight
    rw [mul_comm (r.num : ℚ) (d : ℚ)] at h
    exact_mod_cast h

/-- Catalog #25. The mediant is the unique rational with smallest reduced
denominator in any subset strictly between Farey neighbors that contains
the mediant. -/
theorem mediant_has_unique_minimum_denominator (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d)
    (hDet : b * c - a * d = 1) (I : Set ℚ)
    (hInterval : I ⊆ Set.Ioo ((a : ℚ) / b) ((c : ℚ) / d))
    (hMediant : ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ) ∈ I) :
    let r₀ : ℚ := ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ)
    (r₀.den : ℤ) = b + d ∧
      ∀ r ∈ I, r₀.den ≤ r.den ∧ (r₀.den = r.den → r₀ = r) := by
  dsimp only
  let r₀ : ℚ := ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ)
  change (r₀.den : ℤ) = b + d ∧ ∀ r ∈ I, r₀.den ≤ r.den ∧ (r₀.den = r.den → r₀ = r)
  have hBounds₀ := hInterval hMediant
  have hLower :=
    (denominator_bound_for_rat a b c d hb hd hDet hBounds₀.1 hBounds₀.2).1
  have hDvd : (r₀.den : ℤ) ∣ b + d := by
    simpa [r₀, Rat.divInt_eq_div] using Rat.den_dvd (a + c) (b + d)
  have hExact : (r₀.den : ℤ) = b + d :=
    (Int.le_of_dvd (by omega : 0 < b + d) hDvd).antisymm hLower
  refine ⟨hExact, ?_⟩
  intro r hr
  have hBounds := hInterval hr
  have ⟨hDen, hNum⟩ :=
    denominator_bound_for_rat a b c d hb hd hDet hBounds.1 hBounds.2
  constructor
  · exact_mod_cast hExact.le.trans hDen
  · intro h
    have hDen' : (r.den : ℤ) = b + d := by rw [← h, hExact]
    calc
      r₀ = (r.num : ℚ) / (r.den : ℚ) := by
        have hDenQ : ((r.den : ℕ) : ℚ) = ((b + d : ℤ) : ℚ) := by exact_mod_cast hDen'
        dsimp [r₀]
        rw [hDenQ, hNum hDen']
      _ = r := r.num_div_den

end EPi.Farey

#print axioms EPi.Farey.denominator_bound
#print axioms EPi.Farey.mediant_has_unique_minimum_denominator
