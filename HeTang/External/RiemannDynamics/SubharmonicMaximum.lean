/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/

-- From RiemannDynamics b3fa37cc0f18a23ea66b654ea3f73eb472129010.
-- The local port uses the HeTang.RiemannDynamics namespace.

module

public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open MeasureTheory Set Filter Metric Topology Complex
open scoped Real Topology

namespace HeTang.RiemannDynamics

/-- A continuous function `f : ℂ → ℝ` is **subharmonic** on an open set `U` when it satisfies the
sub-mean-value inequality `f c ≤ Real.circleAverage f c r` for every centre `c ∈ U` and radius
`r > 0` whose closed disk lies in `U`. (Continuity is imposed as part of the definition; the general
upper-semicontinuous theory is not needed for the bounded potentials built here.) -/
def SubharmonicOn (f : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ContinuousOn f U ∧ ∀ c ∈ U, ∀ r : ℝ, 0 < r → Metric.closedBall c r ⊆ U →
    f c ≤ Real.circleAverage f c r

/-- **Harmonic functions are subharmonic.** A function harmonic on an open neighbourhood of `U`
satisfies the mean-value *equality*, hence the sub-mean-value inequality. -/
theorem HarmonicOnNhd.subharmonicOn {f : ℂ → ℝ} {U : Set ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f U) : SubharmonicOn f U := by
  refine ⟨hf.continuousOn, ?_⟩
  intro c _ r hr hsub
  have habs : |r| = r := abs_of_pos hr
  have hmono : InnerProductSpace.HarmonicOnNhd f (Metric.closedBall c |r|) := by
    rw [habs]; exact hf.mono hsub
  rw [InnerProductSpace.HarmonicOnNhd.circleAverage_eq hmono]

/-- **The maximum principle for continuous subharmonic functions.** A continuous subharmonic
function on a nonempty bounded open set `U`, continuous up to the closure, is bounded throughout `U`
by any bound it satisfies on the frontier. (If `f ≤ M` on `∂U` then `f ≤ M` on `U`: an interior
point where `f` exceeds its frontier supremum would be a strict interior maximum, contradicting the
sub-mean-value inequality on a small circle.) -/
theorem SubharmonicOn.le_of_frontier_le {f : ℂ → ℝ} {U : Set ℂ} (hUopen : IsOpen U)
    (hUbdd : Bornology.IsBounded U) (hf : SubharmonicOn f U)
    (hfc : ContinuousOn f (closure U)) {M : ℝ} (hle : ∀ z ∈ frontier U, f z ≤ M) :
    ∀ z ∈ U, f z ≤ M := by
  obtain ⟨hfcU, hfmv⟩ := hf
  -- `K = closure U` is compact (`U` bounded), and `frontier U = K \ U`.
  have hKcl : IsClosed (closure U) := isClosed_closure
  have hKcompact : IsCompact (closure U) :=
    isCompact_of_isClosed_isBounded hKcl hUbdd.closure
  have hfront : frontier U = closure U \ U := hUopen.frontier_eq
  intro c₀ hc₀
  by_contra hcon
  rw [not_le] at hcon
  -- The strictly subharmonic perturbation `q z = ‖z - c₀‖²` (with `q c₀ = 0`).
  set q : ℂ → ℝ := fun z => ‖z - c₀‖ ^ 2 with hq
  -- Exact circle average of `q`: `⨍_{sphere a ρ} q = ‖a - c₀‖² + ρ²`.
  have hqavg : ∀ (a : ℂ) (ρ : ℝ),
      Real.circleAverage q a ρ = ‖a - c₀‖ ^ 2 + ρ ^ 2 := by
    intro a ρ
    have hcm : ∀ θ : ℝ, ‖circleMap a ρ θ - c₀‖ ^ 2
        = (‖a - c₀‖ ^ 2 + ρ ^ 2) + 2 * ρ * (a - c₀).re * Real.cos θ
          + 2 * ρ * (a - c₀).im * Real.sin θ := by
      intro θ
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [circleMap, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [Real.circleAverage_def]
    have hinteq : (∫ θ in (0 : ℝ)..(2 * π), q (circleMap a ρ θ))
        = ∫ θ in (0 : ℝ)..(2 * π), ((‖a - c₀‖ ^ 2 + ρ ^ 2)
            + 2 * ρ * (a - c₀).re * Real.cos θ + 2 * ρ * (a - c₀).im * Real.sin θ) :=
      intervalIntegral.integral_congr (fun θ _ => hcm θ)
    rw [hinteq]
    have hc1 : IntervalIntegrable (fun _ : ℝ => ‖a - c₀‖ ^ 2 + ρ ^ 2) volume 0 (2 * π) :=
      continuous_const.intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun θ : ℝ => 2 * ρ * (a - c₀).re * Real.cos θ)
        volume 0 (2 * π) := by
      have : Continuous fun θ : ℝ => 2 * ρ * (a - c₀).re * Real.cos θ := by fun_prop
      exact this.intervalIntegrable _ _
    have hc3 : IntervalIntegrable (fun θ : ℝ => 2 * ρ * (a - c₀).im * Real.sin θ)
        volume 0 (2 * π) := by
      have : Continuous fun θ : ℝ => 2 * ρ * (a - c₀).im * Real.sin θ := by fun_prop
      exact this.intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hc1.add hc2) hc3, intervalIntegral.integral_add hc1 hc2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos, integral_sin]
    simp only [Real.sin_zero, Real.sin_two_pi, Real.cos_zero, Real.cos_two_pi, smul_eq_mul]
    have hpi : (2 * π) ≠ 0 := by positivity
    field_simp
    ring
  -- `q` is continuous everywhere.
  have hqcont : Continuous q := by rw [hq]; fun_prop
  -- A uniform bound `0 ≤ ‖q z‖ ≤ C` on `closure U`.
  obtain ⟨C, hC⟩ := hKcompact.exists_bound_of_continuousOn (f := q) hqcont.continuousOn
  have hC0 : (0 : ℝ) ≤ C := le_trans (norm_nonneg _) (hC c₀ (subset_closure hc₀))
  have hqle : ∀ z ∈ closure U, q z ≤ C := fun z hz => le_trans (le_abs_self _)
    (by simpa [Real.norm_eq_abs] using hC z hz)
  -- Choose `ε > 0` so small that `f c₀ > M + ε C`.
  set ε : ℝ := (f c₀ - M) / (C + 1) with hε
  have hεpos : 0 < ε := by
    rw [hε]; apply div_pos (by linarith [hcon]) (by positivity)
  have hperturb : M + ε * C < f c₀ := by
    rw [hε]
    have hCC : C / (C + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have : (f c₀ - M) / (C + 1) * C = (f c₀ - M) * (C / (C + 1)) := by ring
    rw [this]
    nlinarith [hcon, hCC]
  -- The perturbed function `g = f + ε q` is continuous on the compact `closure U`.
  set g : ℂ → ℝ := fun z => f z + ε * q z with hg
  have hgcont : ContinuousOn g (closure U) := by
    apply ContinuousOn.add hfc
    exact continuousOn_const.mul hqcont.continuousOn
  -- `g` attains its maximum on `closure U` at some `p`.
  obtain ⟨p, hpK, hpmax⟩ := hKcompact.exists_isMaxOn
    ⟨c₀, subset_closure hc₀⟩ hgcont
  -- The maximum point `p` cannot lie in the open set `U`.
  have hpU : p ∉ U := by
    intro hpUmem
    -- A small circle `closedBall p ρ ⊆ U`.
    obtain ⟨ρ, hρpos, hρsub⟩ := Metric.isOpen_iff.1 hUopen p hpUmem
    set r := ρ / 2 with hr
    have hrpos : 0 < r := by rw [hr]; linarith
    have hballsub : Metric.closedBall p r ⊆ U := by
      intro z hz
      apply hρsub
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hz
      have : r < ρ := by rw [hr]; linarith
      linarith
    have hspheresub : Metric.sphere p r ⊆ U :=
      (Metric.sphere_subset_closedBall).trans hballsub
    -- `f` and `q` are circle-integrable on this circle.
    have hfci : CircleIntegrable f p r := (hfcU.mono hspheresub).circleIntegrable hrpos.le
    have hgci : CircleIntegrable g p r := by
      apply ((hfcU.mono hspheresub).add (continuousOn_const.mul
        hqcont.continuousOn)).circleIntegrable hrpos.le
    -- Strict sub-mean-value inequality for `g`: `g p < ⨍ g`.
    have hfmean : f p ≤ Real.circleAverage f p r := hfmv p hpUmem r hrpos hballsub
    have hqmean : Real.circleAverage q p r = q p + r ^ 2 := by
      rw [hqavg p r, hq]
    have hgavg : Real.circleAverage g p r
        = Real.circleAverage f p r + ε * (q p + r ^ 2) := by
      rw [hg]
      rw [show (fun z => f z + ε * q z) = f + (fun z => ε * q z) from rfl]
      rw [Real.circleAverage_add hfci (by
        apply (((continuousOn_const).mul hqcont.continuousOn).circleIntegrable hrpos.le))]
      rw [show (fun z => ε * q z) = (fun z => ε • q z) from funext fun z => by simp [smul_eq_mul]]
      rw [Real.circleAverage_fun_smul, hqmean, smul_eq_mul]
    have hgstrict : g p < Real.circleAverage g p r := by
      rw [hgavg, hg]
      have : ε * q p < ε * (q p + r ^ 2) := by
        apply mul_lt_mul_of_pos_left _ hεpos
        nlinarith [hrpos]
      simp only
      linarith [hfmean]
    -- But `p` is a maximum, so `⨍ g ≤ g p`.
    have hgmax_avg : Real.circleAverage g p r ≤ g p := by
      apply Real.circleAverage_mono_on_of_le_circle hgci
      intro x hx
      have hxU : x ∈ closure U := subset_closure (hspheresub (by
        rwa [abs_of_pos hrpos] at hx))
      exact hpmax hxU
    linarith [hgstrict, hgmax_avg]
  -- Hence `p ∈ frontier U`, so `f p ≤ M`.
  have hpfront : p ∈ frontier U := by rw [hfront]; exact ⟨hpK, hpU⟩
  have hfpM : f p ≤ M := hle p hpfront
  -- `g c₀ ≤ g p` gives `f c₀ ≤ M + ε C`, contradicting the choice of `ε`.
  have hmaxc₀ : g c₀ ≤ g p := hpmax (subset_closure hc₀)
  have hgc₀ : g c₀ = f c₀ := by
    rw [hg]; simp only [hq, sub_self, norm_zero]; ring
  have hgp : g p ≤ M + ε * C := by
    rw [hg]; simp only
    have hqpC : q p ≤ C := hqle p hpK
    nlinarith [hfpM, mul_le_mul_of_nonneg_left hqpC hεpos.le, hεpos]
  rw [hgc₀] at hmaxc₀
  linarith [hmaxc₀, hgp, hperturb]

end HeTang.RiemannDynamics
