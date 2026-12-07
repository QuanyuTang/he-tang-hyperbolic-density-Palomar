module

public import Mathlib.MeasureTheory.Function.JacobianOneDim

public section

namespace HeTang

open Filter MeasureTheory Set

/-- An injective angular change of coordinates with derivative bounded away
from zero gives a comparison of the integrals over the corresponding arcs. -/
theorem setIntegral_le_of_injective_derivative_bound {S W : Set ℝ} (hS : MeasurableSet S)
    (hW : MeasurableSet W) {u v T T' : ℝ → ℝ} (hu : IntegrableOn u S) (hv : IntegrableOn v W)
    (hder : ∀ x ∈ S, HasDerivWithinAt T (T' x) S x) (hinj : InjOn T S) (hmap : MapsTo T S W)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hbound : ∀ x ∈ S, B ≤ |T' x|)
    (hv₀ : ∀ y ∈ W, 0 ≤ v y) (hcmp : ∀ x ∈ S, u x ≤ A * v (T x)) :
    (∫ x in S, u x) ≤ A / B * ∫ y in W, v y := by
  have hvImage : IntegrableOn v (T '' S) := hv.mono_set (image_subset_iff.mpr hmap)
  have hv' := (integrableOn_image_iff_integrableOn_abs_deriv_smul hS hder hinj v).mp hvImage
  calc
    (∫ x in S, u x) ≤ ∫ x in S, (A / B) * (|T' x| • v (T x)) := by
      apply setIntegral_mono_on hu (hv'.const_mul _) hS
      intro x hx
      calc
        u x ≤ A * v (T x) := hcmp x hx
        _ = (A / B) * (B * v (T x)) := by field_simp [hB.ne']
        _ ≤ (A / B) * (|T' x| • v (T x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hbound x hx) (hv₀ _ (hmap hx)))
            (div_nonneg hA hB.le)
    _ = (A / B) * ∫ y in T '' S, v y := by
      rw [integral_const_mul, integral_image_eq_integral_abs_deriv_smul hS hder hinj v]
    _ ≤ (A / B) * ∫ y in W, v y :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_set hv ((ae_restrict_mem hW).mono hv₀)
        (Eventually.of_forall (image_subset_iff.mpr hmap))) (div_nonneg hA hB.le)

end HeTang
