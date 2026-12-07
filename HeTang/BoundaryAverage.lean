module

public import HeTang.Density
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

namespace HeTang

open Filter MeasureTheory Metric Set Topology

/-- A bounded function with constant circle averages has the corresponding
boundary average whenever its radial values converge almost everywhere. -/
theorem integral_boundary_eq_of_circle_averages {f : ℂ → ℝ} {b : ℝ → ℝ} {r : ℕ → ℝ} {M m : ℝ}
    (hf : ContinuousOn f unitDisk) (hM : ∀ z ∈ unitDisk, ‖f z‖ ≤ M)
    (hr : ∀ n, 0 < r n ∧ r n < 1) (hmean : ∀ n, Real.circleAverage f 0 (r n) = m)
    (hlim : ∀ᵐ θ ∂volume.restrict (Ioc (-Real.pi) Real.pi),
      Tendsto (fun n ↦ f (circleMap 0 (r n) θ)) atTop (𝓝 (b θ))) :
    (∫ θ in Ioc (-Real.pi) Real.pi, b θ) = (2 * Real.pi) * m := by
  let μ := volume.restrict (Ioc (-Real.pi) Real.pi)
  let F (n : ℕ) (θ : ℝ) := f (circleMap 0 (r n) θ)
  have hab : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hmap (n : ℕ) (θ : ℝ) : circleMap 0 (r n) θ ∈ unitDisk :=
    sphere_subset_ball (hr n).2 (circleMap_mem_sphere 0 (hr n).1.le θ)
  have hF (n : ℕ) : Continuous (F n) := continuousOn_univ.mp
    (hf.comp (continuous_circleMap _ _).continuousOn (fun θ _ ↦ hmap n θ))
  have hInt : Integrable (fun _ : ℝ ↦ M) μ :=
    (continuousOn_const.intervalIntegrable_of_Icc hab).1
  have hdom : Tendsto (fun n ↦ ∫ θ, F n θ ∂μ) atTop (𝓝 (∫ θ, b θ ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M) (fun n ↦ (hF n).aestronglyMeasurable)
      hInt (fun n ↦ Eventually.of_forall fun θ ↦ hM _ (hmap n θ)) hlim
  have hc (n : ℕ) : (∫ θ, F n θ ∂μ) = (2 * Real.pi) * m := by
    have h := hmean n
    rw [Real.circleAverage_eq_integral_add (-Real.pi), smul_eq_mul,
      intervalIntegral.integral_comp_add_right (fun θ ↦ f (circleMap 0 (r n) θ)) (-Real.pi),
      show 2 * Real.pi + -Real.pi = Real.pi by ring, zero_add, intervalIntegral.integral_of_le hab] at h
    change (2 * Real.pi)⁻¹ * (∫ θ, F n θ ∂μ) = m at h
    rw [← h]
    field_simp [Real.pi_ne_zero]
  have hconst : Tendsto (fun n ↦ ∫ θ, F n θ ∂μ) atTop (𝓝 ((2 * Real.pi) * m)) := by
    simp only [hc]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hdom hconst

end HeTang
