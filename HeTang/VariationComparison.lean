module

public import HeTang.ArcIntegral
public import HeTang.VariationNumbers

public section

namespace HeTang

open MeasureTheory Set

/-- Passing from a boundary integral bound to the corresponding comparison
of the two capacity increments. The common normalization of the boundary
integrals is represented by `m`. -/
theorem capacity_increment_le_of_boundary_change {S W : Set ℝ}
    (hS : MeasurableSet S) (hW : MeasurableSet W) {u v T T' : ℝ → ℝ}
    (hu : IntegrableOn u S) (hv : IntegrableOn v W)
    (hder : ∀ x ∈ S, HasDerivWithinAt T (T' x) S x) (hinj : InjOn T S) (hmap : MapsTo T S W)
    {a b c d m ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcd : c ≤ d)
    (hm : 0 < m) (hε : 0 ≤ ε)
    (huMean : (∫ x in S, u x) = m * Real.log (b / a))
    (hvMean : (∫ y in W, v y) = m * Real.log (d / c)) (hv₀ : ∀ y ∈ W, 0 ≤ v y)
    (hbound : ∀ x ∈ S, (√(d / b))⁻¹ ≤ |T' x|)
    (hcmp : ∀ x ∈ S, u x ≤ ((1 + ε) * √(c / a)) * v (T x))
    (hsmall : Real.sinh (Real.log (b / a) / 2) ≤ (1 + ε) * (Real.log (b / a) / 2)) :
    b - a ≤ (1 + ε) ^ 2 * (d - c) := by
  have hd := hc.trans_le hcd
  let A := (1 + ε) * √(c / a)
  let B := (√(d / b))⁻¹
  have hA : 0 ≤ A := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hB : 0 < B := inv_pos.mpr (Real.sqrt_pos.mpr (div_pos hd hb))
  have hi := setIntegral_le_of_injective_derivative_bound hS hW hu hv hder hinj hmap
    hA hB hbound hv₀ hcmp
  rw [huMean, hvMean] at hi
  have hlog : Real.log (b / a) ≤ (A / B) * Real.log (d / c) :=
    (mul_le_mul_iff_of_pos_left hm).mp (hi.trans_eq (by ring))
  have hs : √(a * b) * (A / B) = (1 + ε) * √(c * d) := by
    dsimp only [A, B]
    rw [div_inv_eq_mul, Real.sqrt_mul ha.le, Real.sqrt_mul hc.le,
      Real.sqrt_div hc.le, Real.sqrt_div hd.le]
    field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne'] <;> ring
  apply sub_le_of_weighted_log_ratio ha hb hc hcd hε hsmall
  calc
    √(a * b) * Real.log (b / a) ≤ √(a * b) * ((A / B) * Real.log (d / c)) :=
      mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)
    _ = (1 + ε) * (√(c * d) * Real.log (d / c)) := by rw [← mul_assoc, hs, mul_assoc]

end HeTang
