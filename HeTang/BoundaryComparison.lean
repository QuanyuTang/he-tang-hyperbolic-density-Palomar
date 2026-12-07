module

public import HeTang.RelativeGreen
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

open Complex Filter Metric Set Topology

namespace HeTang

/-- At a contact point with the unit circle, the Koebe comparison bounds
the inward derivative of the logarithmic norm. -/
theorem koebe_boundary_radial_derivative_bound {f : ℂ → ℂ} {ξ d : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) (hf₀ : f 0 = 0)
    (hξ : ‖ξ‖ = 1) (hfb : ‖f ξ‖ = 1) (hd : HasDerivAt f d ξ) :
    (1 : ℝ) ≤ √‖deriv f 0‖ * (d * ξ / f ξ).re := by
  let q (t : ℝ) := (1 - (t : ℂ)) * ξ
  let u (t : ℝ) := -Real.log ‖f (q t)‖
  let v (t : ℝ) := -Real.log (1 - t)
  have hq₀ : q 0 = ξ := by simp [q]
  have hfn : f ξ ≠ 0 := norm_pos_iff.mp (by rw [hfb]; exact zero_lt_one)
  have hLine : HasDerivAt (fun z : ℂ ↦ (1 - z) * ξ) (-ξ) 0 := by
    have h := ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (0 : ℂ))).mul_const ξ
    simpa only [Pi.sub_apply, id_eq, zero_sub, neg_one_mul] using h
  have hfc : HasDerivAt f d ((1 - (0 : ℂ)) * ξ) := by simpa using hd
  have hfr : HasDerivAt (fun t : ℝ ↦ f (q t)) (d * (-ξ)) 0 :=
    (hfc.comp 0 hLine).comp_ofReal
  have hu : HasDerivAt u (d * ξ / f ξ).re 0 := by
    have h := (OAI.StrictInverseFirstPower.hasDerivAt_log_norm hfr (by rwa [hq₀])).neg
    simpa only [u, hq₀, Pi.neg_def, mul_neg, neg_div, Complex.neg_re, neg_neg] using h
  have hv : HasDerivAt v 1 0 := by
    have hlin := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
    have h := ((Real.hasDerivAt_log (x := (1 - id (0 : ℝ))) (by simp)).comp 0 hlin).neg
    simpa [v, Pi.neg_def, Function.comp_def] using h
  have hcmp : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.sinh (v t / 2) ≤
      √‖deriv f 0‖ * Real.sinh (u t / 2) := by
    have ht₁ : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, ht₁] with t ht₀ ht₁
    have hqt : ‖q t‖ = 1 - t := by
      change ‖(1 - (t : ℂ)) * ξ‖ = 1 - t
      rw [norm_mul, hξ, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr ht₁.le)]
    have hq : ‖q t‖ < 1 := by rw [hqt]; exact sub_lt_self _ ht₀
    have hqn : q t ≠ 0 := norm_pos_iff.mp (by rw [hqt]; exact sub_pos.mpr ht₁)
    simpa only [u, v, hqt] using koebe_sinh_log_comparison hf hi hm hf₀ hq hqn
  exact normal_derivative_le_of_sinh_comparison hu hv (by simp [u, hq₀, hfb]) (by simp [v]) hcmp

/-- The derivative of the angular coordinate of the image circle arc is the
same real part that occurs in the radial derivative comparison. -/
theorem hasDerivAt_arg_circle_comp {f : ℂ → ℂ} {d : ℂ} {t : ℝ}
    (hd : HasDerivAt f d (Complex.exp ((t : ℂ) * Complex.I)))
    (hslit : f (Complex.exp ((t : ℂ) * Complex.I)) ∈ Complex.slitPlane) :
    HasDerivAt (fun θ : ℝ ↦ Complex.arg (f (Complex.exp ((θ : ℂ) * Complex.I))))
      (d * Complex.exp ((t : ℂ) * Complex.I) / f (Complex.exp ((t : ℂ) * Complex.I))).re t := by
  let q (z : ℂ) := Complex.exp (z * Complex.I)
  have hqc : HasDerivAt q (q t * Complex.I) (t : ℂ) := by
    simpa only [q, id_eq, one_mul] using ((hasDerivAt_id (t : ℂ)).mul_const Complex.I).cexp
  have hqr : HasDerivAt (fun θ : ℝ ↦ q θ) (q t * Complex.I) t := hqc.comp_ofReal
  have hx := ((Complex.hasDerivAt_log hslit).comp t (hd.comp t hqr))
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hx
  have hprod : (f (q t))⁻¹ * (d * (q t * Complex.I)) = (d * q t / f (q t)) * Complex.I := by
    rw [div_eq_mul_inv]
    ring
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im, hprod, Complex.mul_I_im, q]
    using him


end HeTang
