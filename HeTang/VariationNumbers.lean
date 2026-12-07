module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue

public section

namespace HeTang

open Filter Metric Set Topology

theorem le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  let f (t : ℝ) := Real.sinh t - t
  have h (t : ℝ) : HasDerivAt f (Real.cosh t - 1) t :=
    (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
  have hm : Monotone f := monotone_of_deriv_nonneg (fun t ↦ (h t).differentiableAt) fun t ↦ by
    rw [(h t).deriv]
    exact sub_nonneg.mpr (Real.one_le_cosh t)
  have hle := hm hx
  simpa [f, sub_nonneg] using hle

/-- The upper linear estimate for `sinh` is uniform on a sufficiently small
nonnegative interval. -/
theorem exists_pos_sinh_le_linear {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc 0 δ, Real.sinh x ≤ (1 + ε) * x := by
  have hd : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
  have hlim := hasDerivAt_iff_tendsto_slope.mp hd
  obtain ⟨δ, hδ, hnear⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hlim) ε hε
  refine ⟨δ / 2, half_pos hδ, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with he | hpos
  · simp [← he]
  · have hxδ : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact hx.2.trans_lt (half_lt_self hδ)
    have hs := hnear (mem_compl_singleton_iff.mpr hpos.ne') hxδ
    rw [Real.dist_eq, slope_def_field, Real.sinh_zero, sub_zero, sub_zero] at hs
    exact ((div_lt_iff₀ hpos).mp (by linarith only [(abs_lt.mp hs).2])).le

private theorem exp_log_half_eq_sqrt {a : ℝ} (ha : 0 < a) :
    Real.exp (Real.log a / 2) = √a := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha]
  congr 1
  ring

theorem diff_eq_mul_sinh_log_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b - a = 2 * √(a * b) * Real.sinh (Real.log (b / a) / 2) := by
  have has := Real.sqrt_pos.mpr ha
  have hbs := Real.sqrt_pos.mpr hb
  symm
  calc
    _ = 2 * (√a * √b) * ((√b / √a - (√b / √a)⁻¹) / 2) := by
      rw [Real.sinh_eq, Real.exp_neg, exp_log_half_eq_sqrt (div_pos hb ha),
        Real.sqrt_div hb.le, Real.sqrt_mul ha.le]
    _ = (√b) ^ 2 - (√a) ^ 2 := by field_simp [has.ne', hbs.ne']
    _ = b - a := by rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

/-- A comparison of weighted logarithmic increments yields a comparison of
increments of capacity when the first logarithmic increment is small. -/
theorem sub_le_of_weighted_log_ratio {a b c d ε : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcd : c ≤ d) (hε : 0 ≤ ε)
    (hsmall : Real.sinh (Real.log (b / a) / 2) ≤ (1 + ε) * (Real.log (b / a) / 2))
    (hcmp : √(a * b) * Real.log (b / a) ≤ (1 + ε) * (√(c * d) * Real.log (d / c))) :
    b - a ≤ (1 + ε) ^ 2 * (d - c) := by
  have hd := hc.trans_le hcd
  have hlog : 0 ≤ Real.log (d / c) := Real.log_nonneg ((one_le_div hc).mpr hcd)
  have hlow : √(c * d) * Real.log (d / c) ≤ d - c := by
    calc
      _ = (2 * √(c * d)) * (Real.log (d / c) / 2) := by ring
      _ ≤ (2 * √(c * d)) * Real.sinh (Real.log (d / c) / 2) :=
        mul_le_mul_of_nonneg_left (le_sinh_of_nonneg (div_nonneg hlog (by norm_num))) (by positivity)
      _ = d - c := (diff_eq_mul_sinh_log_ratio hc hd).symm
  calc
    b - a = 2 * √(a * b) * Real.sinh (Real.log (b / a) / 2) := diff_eq_mul_sinh_log_ratio ha hb
    _ ≤ 2 * √(a * b) * ((1 + ε) * (Real.log (b / a) / 2)) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = (1 + ε) * (√(a * b) * Real.log (b / a)) := by ring
    _ ≤ (1 + ε) * ((1 + ε) * (√(c * d) * Real.log (d / c))) :=
      mul_le_mul_of_nonneg_left hcmp (by positivity)
    _ = (1 + ε) ^ 2 * (√(c * d) * Real.log (d / c)) := by ring
    _ ≤ (1 + ε) ^ 2 * (d - c) := mul_le_mul_of_nonneg_left hlow (sq_nonneg _)

end HeTang
