module

public import HeTang.Density
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

public section

namespace HeTang

open Filter InnerProductSpace Metric Set Topology

private theorem dslope_zero_ne_zero {V : Set ℂ} {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ V)
    (hzero : f 0 = 0) (hder : deriv f 0 ≠ 0) (hn : ∀ x ∈ V, x ≠ 0 → f x ≠ 0) :
    dslope f 0 z ≠ 0 := by
  rcases eq_or_ne z 0 with rfl | hne
  · rwa [dslope_same]
  · rw [dslope_of_ne _ hne, slope_def_field, hzero, sub_zero, sub_zero]
    exact div_ne_zero (hn z hz hne) hne

/-- The Green function difference in a centered disk coordinate has circle
average equal to the logarithm of the ratio of the conformal derivatives. -/
theorem circleAverage_log_norm_difference {V : Set ℂ} (hV : IsOpen V) (h₀ : 0 ∈ V)
    {f g p : ℂ → ℂ} (hf : DifferentiableOn ℂ f V) (hg : DifferentiableOn ℂ g V)
    (hpf : DifferentiableOn ℂ p unitDisk) (hpmap : MapsTo p unitDisk V)
    (hpinj : InjOn p unitDisk) (hp₀ : p 0 = 0) (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (hfd : deriv f 0 ≠ 0) (hgd : deriv g 0 ≠ 0)
    (hfn : ∀ x ∈ V, x ≠ 0 → f x ≠ 0) (hgn : ∀ x ∈ V, x ≠ 0 → g x ≠ 0)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    Real.circleAverage (fun w ↦ Real.log ‖g (p w)‖ - Real.log ‖f (p w)‖) 0 r =
      Real.log (‖deriv g 0‖ / ‖deriv f 0‖) := by
  let R (w : ℂ) := dslope g 0 (p w) / dslope f 0 (p w)
  have hfds := (Complex.differentiableOn_dslope (hV.mem_nhds h₀)).mpr hf
  have hgds := (Complex.differentiableOn_dslope (hV.mem_nhds h₀)).mpr hg
  have hdR : DifferentiableOn ℂ R unitDisk := (hgds.comp hpf hpmap).div (hfds.comp hpf hpmap)
    fun w hw ↦ dslope_zero_ne_zero (hpmap hw) hf₀ hfd hfn
  have hball : closedBall (0 : ℂ) |r| ⊆ unitDisk := by
    intro w hw
    exact (mem_closedBall.mp hw).trans_lt ((abs_of_pos hr).symm ▸ hr₁)
  have hh : HarmonicOnNhd (fun w ↦ Real.log ‖R w‖) (closedBall (0 : ℂ) |r|) := by
    intro w hw
    exact (hdR.analyticAt (isOpen_ball.mem_nhds (hball hw))).harmonicAt_log_norm
      (div_ne_zero (dslope_zero_ne_zero (hpmap (hball hw)) hg₀ hgd hgn)
        (dslope_zero_ne_zero (hpmap (hball hw)) hf₀ hfd hfn))
  have he : EqOn (fun w ↦ Real.log ‖g (p w)‖ - Real.log ‖f (p w)‖)
      (fun w ↦ Real.log ‖R w‖) (sphere (0 : ℂ) |r|) := by
    intro w hw
    have hwD := hball (sphere_subset_closedBall hw)
    have hwn : w ≠ 0 := fun he ↦ hr.ne' (by simpa [he, abs_of_pos hr] using (mem_sphere.mp hw).symm)
    have hpw : p w ≠ 0 := fun he ↦ hwn (hpinj hwD zero_mem_unitDisk (he.trans hp₀.symm))
    have heq : R w = g (p w) / f (p w) := by
      simp only [R, dslope_of_ne _ hpw, slope_def_field, hg₀, hf₀, sub_zero]
      field_simp [hpw, hfn _ (hpmap hwD) hpw]
    change Real.log ‖g (p w)‖ - Real.log ‖f (p w)‖ = Real.log ‖R w‖
    rw [heq, norm_div, Real.log_div (norm_pos_iff.mpr (hgn _ (hpmap hwD) hpw)).ne'
      (norm_pos_iff.mpr (hfn _ (hpmap hwD) hpw)).ne']
  rw [Real.circleAverage_congr_sphere he, hh.circleAverage_eq]
  simp only [R, hp₀, dslope_same, norm_div]

/-- In inverted coordinates the Green function of an exterior is bounded by
the logarithmic potential of any closed disk omitted by that exterior. -/
theorem neg_log_norm_le_of_exterior_disk {V : Set ℂ} {f p : ℂ → ℂ} {c w : ℂ} {r : ℝ}
    (hp : DifferentiableOn ℂ p unitDisk) (hpmap : MapsTo p unitDisk V)
    (hfmap : MapsTo f V unitDisk) (hpf : LeftInvOn p f V) (hp₀ : p 0 = 0)
    (hr : 0 < r) (hdisk : ∀ z ∈ V, z ≠ 0 → r < dist z⁻¹ c) (hw : w ∈ V) (hw₀ : w ≠ 0) :
    -Real.log ‖f w‖ ≤ Real.log (dist w⁻¹ c / r) := by
  let φ (z : ℂ) := (r : ℂ) * z / (1 - c * z)
  have hden (z : ℂ) (hz : z ∈ V) : 1 - c * z ≠ 0 := by
    intro he
    by_cases hz₀ : z = 0
    · simp [hz₀] at he
    have hcz : c * z = 1 := (sub_eq_zero.mp he).symm
    have heq : z⁻¹ = c := by
      calc
        z⁻¹ = (c * z) * z⁻¹ := by rw [hcz, one_mul]
        _ = c := by simp [hz₀]
    have hd := hdisk z hz hz₀
    rw [heq, dist_self] at hd
    exact (not_lt_of_ge hr.le) hd
  have hφ : DifferentiableOn ℂ φ V :=
    (differentiableOn_id.const_mul (r : ℂ)).div
      ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul c)) hden
  have hval (z : ℂ) (hz : z ∈ V) (hz₀ : z ≠ 0) : ‖φ z‖ = r / dist z⁻¹ c := by
    have hpos := hr.trans (hdisk z hz hz₀)
    have hne : z⁻¹ - c ≠ 0 := by simpa only [dist_eq_norm, norm_pos_iff] using hpos
    have he : φ z = (r : ℂ) / (z⁻¹ - c) := by
      apply (div_eq_div_iff (hden z hz) hne).mpr
      field_simp [hz₀]
    rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, dist_eq_norm]
  have hφmap : MapsTo φ V unitDisk := by
    intro z hz
    by_cases hz₀ : z = 0
    · simp [hz₀, φ]
    change φ z ∈ ball (0 : ℂ) 1
    rw [mem_ball, dist_zero_right, hval z hz hz₀]
    exact (div_lt_one (hr.trans (hdisk z hz hz₀))).mpr (hdisk z hz hz₀)
  have hfw : ‖f w‖ < 1 := by simpa [unitDisk, mem_ball, dist_zero_right] using hfmap hw
  have hSchwarz := Complex.norm_le_norm_of_mapsTo_ball (hφ.comp hp hpmap)
    ((hφmap.comp hpmap).mono_right ball_subset_closedBall) (by simp [φ, hp₀]) hfw
  change ‖φ (p (f w))‖ ≤ ‖f w‖ at hSchwarz
  rw [hpf hw, hval w hw hw₀] at hSchwarz
  have hd := hr.trans (hdisk w hw hw₀)
  have hlog := Real.log_le_log (div_pos hr hd) hSchwarz
  rw [Real.log_div hr.ne' hd.ne'] at hlog
  rw [Real.log_div hd.ne' hr.ne']
  linarith

/-- A harmonic continuation of the logarithm of the norm of a nonvanishing
holomorphic function on a connected open set gives a holomorphic continuation
of the function to the ball. -/
theorem exists_analytic_extension_of_harmonic_log_norm {U : Set ℂ} {c : ℂ} {r : ℝ}
    (hU : IsOpen U) (hconn : IsConnected U) (hsub : U ⊆ ball c r)
    {f : ℂ → ℂ} {u : ℂ → ℝ} (hf : AnalyticOnNhd ℂ f U) (hfn : ∀ z ∈ U, f z ≠ 0)
    (hlog : ∀ z ∈ U, Real.log ‖f z‖ = u z) (hu : HarmonicOnNhd u (ball c r)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball c r) ∧ EqOn F f U ∧
      ∀ z ∈ ball c r, ‖F z‖ = Real.exp (u z) := by
  obtain ⟨H, hH, hRe⟩ := hu.exists_analyticOnNhd_ball_re_eq
  obtain ⟨a, ha⟩ := hconn.nonempty
  let R (z : ℂ) := f z * Complex.exp (-H z)
  have hRa : AnalyticOnNhd ℂ R U := fun z hz ↦
    (hf z hz).mul ((hH z (hsub hz)).neg.cexp)
  have hRn (z : ℂ) (hz : z ∈ U) : ‖R z‖ = 1 := by
    change ‖f z * Complex.exp (-H z)‖ = 1
    have hre : (H z).re = u z := hRe (hsub hz)
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, hre, ← hlog z hz,
      Real.exp_neg, Real.exp_log (norm_pos_iff.mpr (hfn z hz)),
      mul_inv_cancel₀ (norm_pos_iff.mpr (hfn z hz)).ne']
  have hRmax : IsLocalMax (norm ∘ R) a := by
    filter_upwards [hU.mem_nhds ha] with z hz
    exact ((hRn z hz).trans (hRn a ha).symm).le
  have hUnear : ∀ᶠ z in 𝓝 a, z ∈ U := hU.mem_nhds ha
  have hRloc := Complex.eventually_eq_of_isLocalMax_norm
    (hUnear.mono fun z hz ↦ (hRa z hz).differentiableAt) hRmax
  have hReq : EqOn R (fun _ ↦ R a) U :=
    hRa.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconn.isPreconnected ha hRloc
  refine ⟨fun z ↦ R a * Complex.exp (H z), fun z hz ↦ ?_, ?_, ?_⟩
  · exact analyticAt_const.mul (hH z hz).cexp
  · intro z hz
    change R a * Complex.exp (H z) = f z
    have hReqz : R z = R a := hReq hz
    rw [← hReqz]
    change (f z * Complex.exp (-H z)) * Complex.exp (H z) = f z
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · intro z hz
    have hre : (H z).re = u z := hRe hz
    rw [norm_mul, hRn a ha, one_mul, Complex.norm_exp, hre]

end HeTang
