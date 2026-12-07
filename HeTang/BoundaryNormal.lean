module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson

public section

namespace HeTang

open Complex Filter InnerProductSpace Metric Set Topology

/-- The lower Harnack bound obtained by integrating the lower bound for the
Poisson kernel against nonnegative boundary values. -/
theorem harmonic_harnack_lower_bound {u : ℂ → ℝ} {c w : ℂ} {r : ℝ}
    (hr : 0 < r) (hu : HarmonicOnNhd u (closedBall c r))
    (hn : ∀ z ∈ sphere c r, 0 ≤ u z) (hw : w ∈ ball c r) :
    (r - dist w c) / (r + dist w c) * u c ≤ u w := by
  let k := (r - dist w c) / (r + dist w c)
  let P (z : ℂ) := (herglotzRieszKernel c w z).re
  have hs : ContinuousOn u (sphere c |r|) :=
    hu.continuousOn.mono (by rw [abs_of_pos hr]; exact sphere_subset_closedBall)
  have hP : ContinuousOn P (sphere c |r|) := continuous_re.comp_continuousOn
    (continuousOn_herglotzRieszKernel_sphere (by
      rw [abs_of_pos hr]
      intro hws
      exact (ne_of_lt (mem_ball.mp hw)) (mem_sphere.mp hws)))
  have hu' : HarmonicOnNhd u (closedBall c |r|) := by simpa only [abs_of_pos hr] using hu
  have hmean := hu'.circleAverage_eq
  calc
    k * u c = Real.circleAverage (fun z ↦ k * u z) c r := by
      change k * u c = Real.circleAverage (k • u) c r
      simp only [Real.circleAverage_smul, hmean, smul_eq_mul]
    _ ≤ Real.circleAverage (fun z ↦ P z * u z) c r := by
      apply Real.circleAverage_mono (hs.const_mul _).circleIntegrable' (hP.mul hs).circleIntegrable'
      intro z hz
      rw [abs_of_pos hr] at hz
      exact mul_le_mul_of_nonneg_right (by
        simpa only [k, P, dist_eq_norm, herglotzRieszKernel_def] using le_re_herglotzRieszKernel hz hw)
        (hn z hz)
    _ = u w := hu.circleAverage_re_herglotzRieszKernel_smul hw

/-- A harmonic function which vanishes at the origin and is positive on the
upper side of a neighborhood has strictly positive inward normal derivative. -/
theorem positive_normal_derivative_of_harmonic {u : ℂ → ℝ} {R d : ℝ}
    (hR : 0 < R) (hu : HarmonicOnNhd u (ball 0 R)) (hu₀ : u 0 = 0)
    (hn : ∀ z ∈ ball (0 : ℂ) R, 0 ≤ z.im → 0 ≤ u z)
    (hp : ∀ z ∈ ball (0 : ℂ) R, 0 < z.im → 0 < u z)
    (hd : HasDerivAt (fun t : ℝ ↦ u ((t : ℂ) * Complex.I)) d 0) : 0 < d := by
  let q (t : ℝ) := (t : ℂ) * Complex.I
  let s := R / 3
  have hs : 0 < s := by dsimp [s]; positivity
  have hq₀ : q 0 = 0 := by simp [q]
  have hqim (t : ℝ) : (q t).im = t := by simp [q, Complex.mul_im]
  have hqdist (t a : ℝ) : dist (q t) (q a) = |t - a| := by
    rw [dist_eq_norm]
    change ‖(t : ℂ) * Complex.I - (a : ℂ) * Complex.I‖ = _
    rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have hsub : closedBall (q s) s ⊆ ball (0 : ℂ) R := by
    apply closedBall_subset_ball'
    rw [← hq₀, hqdist, sub_zero, abs_of_pos hs]
    dsimp [s]
    linarith
  have hposC : 0 < u (q s) := hp _ (hsub (mem_closedBall_self hs.le)) (by rw [hqim]; exact hs)
  have hnS (z : ℂ) (hz : z ∈ sphere (q s) s) : 0 ≤ u z := by
    apply hn z (hsub (sphere_subset_closedBall hz))
    have hi := Complex.abs_im_le_norm (z - q s)
    rw [Complex.sub_im, hqim, ← dist_eq_norm, mem_sphere.mp hz] at hi
    linarith [(abs_le.mp hi).1]
  have hright : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun _ ht ↦
    mem_compl_singleton_iff.mpr (ne_of_gt ht)
  have hd' : HasDerivAt (fun t ↦ u (q t)) d 0 := hd
  have hle : u (q s) / (2 * s) ≤ d := by
    apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd').mono_left hright)
    have htS : Iio s ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds hs)
    filter_upwards [self_mem_nhdsWithin, htS] with t ht₀ htS
    have htpos : 0 < t := ht₀
    have hts : t < s := htS
    have hqts : dist (q t) (q s) = s - t := by
      rw [hqdist, abs_of_nonpos (sub_nonpos.mpr hts.le), neg_sub]
    have ht : q t ∈ ball (q s) s := by rw [mem_ball, hqts]; exact sub_lt_self _ htpos
    have hb := harmonic_harnack_lower_bound hs (hu.mono hsub) hnS ht
    rw [hqts, show s - (s - t) = t by ring] at hb
    have hcmp : t / (2 * s) ≤ t / (s + (s - t)) :=
      div_le_div_of_nonneg_left htpos.le (by linarith [hts.le]) (by linarith [htpos.le])
    rw [slope_def_field, hq₀, hu₀, sub_zero, sub_zero]
    apply (le_div_iff₀ htpos).mpr
    calc
      u (q s) / (2 * s) * t = t / (2 * s) * u (q s) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcmp hposC.le).trans hb
  exact (div_pos hposC (mul_pos (by norm_num) hs)).trans_le hle

end HeTang
