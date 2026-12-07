module

public import HeTang.KoebeComparison
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

open Complex Filter Function Metric Set Topology

namespace HeTang

/-- Comparison of the Green values of two nested exteriors using their
centered disk coordinates in the chart at infinity. -/
theorem sinh_green_le_of_nested_disk_coordinates {U V : Set ℂ} (hVU : V ⊆ U)
    (hoU : IsOpen U) (hoV : IsOpen V)
    {f g p : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hfi : InjOn f U)
    (hfm : MapsTo f U (ball 0 1)) (hf₀ : f 0 = 0)
    (hg : DifferentiableOn ℂ g V) (hgm : MapsTo g V (ball 0 1))
    (hp : DifferentiableOn ℂ p (ball 0 1)) (hpm : MapsTo p (ball 0 1) V)
    (hgp : LeftInvOn g p (ball 0 1)) (hpg : LeftInvOn p g V) (hp₀ : p 0 = 0)
    (z : ℂ) (hz : z ∈ V) (hz₀ : z ≠ 0) :
    Real.sinh (-Real.log ‖g z‖ / 2) ≤ √(‖deriv f 0‖ / ‖deriv g 0‖) *
      Real.sinh (-Real.log ‖f z‖ / 2) := by
  have hD₀ : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hV₀ : (0 : ℂ) ∈ V := hp₀ ▸ hpm hD₀
  have hU₀ : (0 : ℂ) ∈ U := hVU hV₀
  let φ := f ∘ p
  have hφ : DifferentiableOn ℂ φ (ball 0 1) := hf.comp hp (hpm.mono_right hVU)
  have hφi : InjOn φ (ball 0 1) := hfi.comp hgp.injOn (hpm.mono_right hVU)
  have hφm : MapsTo φ (ball 0 1) (ball 0 1) := hfm.comp (hpm.mono_right hVU)
  have hφ₀ : φ 0 = 0 := by simp [φ, hp₀, hf₀]
  have hp' := (hp.differentiableAt (isOpen_ball.mem_nhds hD₀)).hasDerivAt
  have hf' : HasDerivAt f (deriv f 0) (p 0) :=
    hp₀.symm ▸ (hf.differentiableAt (hoU.mem_nhds hU₀)).hasDerivAt
  have hg' : HasDerivAt g (deriv g 0) (p 0) :=
    hp₀.symm ▸ (hg.differentiableAt (hoV.mem_nhds hV₀)).hasDerivAt
  have hφd : deriv φ 0 = deriv f 0 * deriv p 0 := (hf'.comp 0 hp').deriv
  have hid : g ∘ p =ᶠ[𝓝 (0 : ℂ)] id := by
    have hd : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) 1 := isOpen_ball.mem_nhds hD₀
    exact hd.mono fun w hw ↦ hgp hw
  have hprod : deriv g 0 * deriv p 0 = 1 :=
    ((hg'.comp 0 hp').congr_of_eventuallyEq hid.symm).deriv.symm.trans (deriv_id 0)
  have hnorm : ‖deriv g 0‖ * ‖deriv p 0‖ = 1 := by
    simpa only [norm_mul, norm_one] using congrArg norm hprod
  have hgnd : ‖deriv g 0‖ ≠ 0 := fun h ↦ by simp [h] at hnorm
  have hpn : ‖deriv p 0‖ = 1 / ‖deriv g 0‖ := (eq_div_iff hgnd).mpr (by rwa [mul_comm])
  have hφn : ‖deriv φ 0‖ = ‖deriv f 0‖ / ‖deriv g 0‖ := by
    rw [hφd, norm_mul, hpn, mul_one_div]
  have hgz : g z ≠ 0 := by
    intro h
    apply hz₀
    calc
      z = p (g z) := (hpg hz).symm
      _ = 0 := by rw [h, hp₀]
  have hgzD : ‖g z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hgm hz
  have hval : φ (g z) = f z := by
    change f (p (g z)) = f z
    rw [hpg hz]
  simpa only [hφn, hval] using koebe_sinh_log_comparison hφ hφi hφm hφ₀ hgzD hgz

/-- The Green-value comparison gives the same bound on the normal
derivatives at a common smooth boundary point. The functions here are the
restrictions of the reflected Green values to the inward normal line. -/
theorem normal_derivative_le_of_sinh_comparison {u v : ℝ → ℝ} {du dv a : ℝ}
    (hu : HasDerivAt u du 0) (hv : HasDerivAt v dv 0) (hu₀ : u 0 = 0) (hv₀ : v 0 = 0)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.sinh (v t / 2) ≤ a * Real.sinh (u t / 2)) :
    dv ≤ a * du := by
  let U (t : ℝ) := a * Real.sinh (u t / 2)
  let V (t : ℝ) := Real.sinh (v t / 2)
  have hU : HasDerivAt U (a * (du / 2)) 0 := by
    have h := ((Real.hasDerivAt_sinh (u 0 / 2)).comp 0 (hu.div_const 2)).const_mul a
    simpa [U, hu₀, Function.comp_def] using h
  have hV : HasDerivAt V (dv / 2) 0 := by
    simpa [V, hv₀, Function.comp_def] using (Real.hasDerivAt_sinh (v 0 / 2)).comp 0 (hv.div_const 2)
  have hright : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun _ ht ↦
    mem_compl_singleton_iff.mpr (ne_of_gt ht)
  have hlim := le_of_tendsto_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.mp hV).mono_left hright)
    ((hasDerivAt_iff_tendsto_slope.mp hU).mono_left hright) (by
      filter_upwards [h, self_mem_nhdsWithin] with t ht ht₀
      simp only [slope_def_field, V, U, hv₀, hu₀, zero_div, Real.sinh_zero, mul_zero, sub_zero]
      exact div_le_div_of_nonneg_right ht ht₀.le)
  linarith only [hlim]


end HeTang
