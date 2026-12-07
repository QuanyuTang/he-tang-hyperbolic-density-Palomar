module

public import HeTang.DiskGreen
import HeTang.BoundaryNormal
import HeTang.ExteriorChart
import HeTang.StraightReflection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

public section

namespace HeTang

open Complex Filter Function InnerProductSpace Metric Set Topology

/-- A nonsingular boundary germ of a disk coordinate, with its inside side
specified in the physical coordinate. -/
structure BoundaryDiskCoordinate {V : Set ℂ} (f : CenteredDiskCoordinate V 0) (w : ℂ) where
  extend : ℂ → ℂ
  analyticAt : AnalyticAt ℂ extend w
  deriv_ne_zero : deriv extend w ≠ 0
  norm_one : ‖extend w‖ = 1
  agree : extend =ᶠ[𝓝[V] w] f.toFun
  side : ∀ᶠ z in 𝓝 w, extend z ∈ unitDisk ↔ z ∈ V

namespace BoundaryDiskCoordinate

variable {V : Set ℂ} {f : CenteredDiskCoordinate V 0} {w : ℂ} (e : BoundaryDiskCoordinate f w)

noncomputable def inverse : ℂ → ℂ :=
  e.analyticAt.hasStrictDerivAt.localInverse e.extend (deriv e.extend w) w e.deriv_ne_zero

theorem inverse_analyticAt : AnalyticAt ℂ e.inverse (e.extend w) :=
  e.analyticAt.analyticAt_localInverse e.deriv_ne_zero

theorem inverse_apply : e.inverse (e.extend w) = w :=
  (e.analyticAt.hasStrictDerivAt.eventually_left_inverse e.deriv_ne_zero).self_of_nhds

theorem tendsto_toFun : Tendsto f.toFun (𝓝[V] w) (𝓝 (e.extend w)) := by
  have h : Tendsto e.extend (𝓝[V] w) (𝓝 (e.extend w)) := e.analyticAt.continuousAt.continuousWithinAt
  exact h.congr' e.agree

theorem inverse_eventually_eq : e.inverse =ᶠ[𝓝[unitDisk] (e.extend w)] f.invFun := by
  have hloc : Tendsto e.inverse (𝓝 (e.extend w)) (𝓝 w) := by
    have h : Tendsto e.inverse (𝓝 (e.extend w)) (𝓝 (e.inverse (e.extend w))) :=
      e.inverse_analyticAt.continuousAt
    rwa [e.inverse_apply] at h
  have hright := e.analyticAt.hasStrictDerivAt.eventually_right_inverse e.deriv_ne_zero
  have hmem : ∀ᶠ z in 𝓝[unitDisk] (e.extend w), e.inverse z ∈ V := by
    filter_upwards [nhdsWithin_le_nhds (hloc.eventually e.side),
      nhdsWithin_le_nhds hright, self_mem_nhdsWithin] with z hz he hD
    change e.extend (e.inverse z) = z at he
    exact hz.mp (he.symm ▸ hD)
  have ht : Tendsto e.inverse (𝓝[unitDisk] (e.extend w)) (𝓝[V] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨hloc.mono_left nhdsWithin_le_nhds, hmem⟩
  filter_upwards [ht.eventually e.agree, hmem, nhdsWithin_le_nhds hright] with z hz hV he
  change e.extend (e.inverse z) = z at he
  have h := f.left_inv hV
  rw [← hz, he] at h
  exact h.symm

theorem tendsto_invFun : Tendsto f.invFun (𝓝[unitDisk] (e.extend w)) (𝓝 w) := by
  have h : Tendsto e.inverse (𝓝[unitDisk] (e.extend w)) (𝓝 (e.inverse (e.extend w))) :=
    e.inverse_analyticAt.continuousAt.continuousWithinAt
  rw [e.inverse_apply] at h
  exact h.congr' e.inverse_eventually_eq

theorem extend_injective {v : ℂ} (e' : BoundaryDiskCoordinate f v)
    (h : e.extend w = e'.extend v) : w = v := by
  have hw : e.extend w ∈ closure unitDisk := by
    rw [unitDisk, closure_ball _ one_ne_zero]
    simpa only [mem_closedBall, dist_zero_right, e.norm_one] using (le_rfl : (1 : ℝ) ≤ 1)
  have : NeBot (𝓝[unitDisk] (e.extend w)) := mem_closure_iff_nhdsWithin_neBot.mp hw
  exact tendsto_nhds_unique e.tendsto_invFun (h.symm ▸ e'.tendsto_invFun)

end BoundaryDiskCoordinate

private theorem deriv_ne_zero_of_exp_reflection {F : ℂ → ℂ} {u : ℂ → ℝ} {R : ℝ}
    (hR : 0 < R) (hFa : AnalyticAt ℂ F 0) (hu : HarmonicOnNhd u (ball 0 R)) (hu₀ : u 0 = 0)
    (hFn : ∀ z ∈ ball (0 : ℂ) R, ‖F z‖ = Real.exp (-u z))
    (hn : ∀ z ∈ ball (0 : ℂ) R, 0 ≤ z.im → 0 ≤ u z)
    (hp : ∀ z ∈ ball (0 : ℂ) R, 0 < z.im → 0 < u z) : deriv F 0 ≠ 0 := by
  let q (t : ℝ) : ℂ := (t : ℂ) * I
  have hq₀ : q 0 = 0 := by simp [q]
  have hqc : HasDerivAt (fun z : ℂ ↦ z * I) I 0 := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℂ)).mul_const I
  have hqr : HasDerivAt q I 0 := hqc.comp_ofReal
  have hU : DifferentiableAt ℝ u 0 := (hu 0 (mem_ball_self hR)).1.differentiableAt (by simp)
  have hud : DifferentiableAt ℝ (u ∘ q) 0 := (hq₀.symm ▸ hU).comp 0 hqr.differentiableAt
  have hpos := positive_normal_derivative_of_harmonic hR hu hu₀ hn hp hud.hasDerivAt
  have hFn₀ : F 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hFn 0 (mem_ball_self hR), hu₀]; simp)
  intro hder
  have hfr : HasDerivAt (F ∘ q) (0 : ℂ) 0 := by
    have hFd : HasDerivAt F (deriv F 0) ((0 : ℂ) * I) := by simpa using hFa.differentiableAt.hasDerivAt
    simpa only [Function.comp_def, q, hder, zero_mul] using (hFd.comp 0 hqc).comp_ofReal
  have hn' : HasDerivAt (fun t ↦ ‖F (q t)‖) 0 0 := by
    have hn : DifferentiableAt ℝ (norm : ℂ → ℝ) ((F ∘ q) 0) :=
      differentiableAt_id.norm ℂ (by simpa only [id_eq, Function.comp_apply, hq₀] using hFn₀)
    simpa only [Function.comp_def, map_zero] using hn.hasFDerivAt.comp_hasDerivAt 0 hfr
  have he : HasDerivAt (fun t ↦ Real.exp (-u (q t))) (-(deriv (u ∘ q) 0)) 0 := by
    simpa only [Function.comp_def, Pi.neg_def, hq₀, hu₀, neg_zero, Real.exp_zero, one_mul] using
      (Real.hasDerivAt_exp (-(u ∘ q) 0)).comp 0 hud.hasDerivAt.neg
  have heq : (fun t ↦ Real.exp (-u (q t))) =ᶠ[𝓝 0] (fun t ↦ ‖F (q t)‖) := by
    have hq : Tendsto q (𝓝 0) (𝓝 0) := hq₀ ▸ hqr.continuousAt
    exact (hq.eventually (ball_mem_nhds _ hR)).mono fun t ht ↦ (hFn _ ht).symm
  have hzero := (he.congr_of_eventuallyEq heq.symm).unique hn'
  linarith only [hpos, hzero]

/-- On the part of the new circular boundary inside the old exterior,
Schwarz reflection extends a centered disk coordinate with nonzero derivative. -/
theorem nonempty_boundaryDiskCoordinate_of_added_disk {K : Set ℂ} {c w : ℂ} {r : ℝ}
    (hK : IsFiniteUnionOfClosedDisks K) (hr : 0 < r)
    (f : CenteredDiskCoordinate (invertedExterior (K ∪ closedBall c r)) 0)
    (hw : w ∈ frontier (invertedExterior (K ∪ closedBall c r))) (hwK : w ∈ invertedExterior K) :
    Nonempty (BoundaryDiskCoordinate f w) := by
  let V := invertedExterior (K ∪ closedBall c r)
  have hn : w ≠ 0 := (inverted_exterior_frontier_disk hK.isCompact hw hwK).1
  obtain ⟨φ, ψ, R, hφ, hφ₀, hφd, hR, hψ₀, hψ, hside, hleft⟩ :=
    exists_inverted_exterior_halfDisk_chart hK.isCompact hr hw hwK
  have hψ0a := hψ 0 (mem_closedBall_self hR.le)
  have hB : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ closedBall (0 : ℂ) R := closedBall_mem_nhds _ hR
  obtain ⟨ρ, hρ, hnear⟩ := exists_pos_closedBall_subset_of_mem_nhds
    (hB.and (hψ0a.continuousAt.eventually_ne (hψ₀.symm ▸ hn)))
  have hψa : AnalyticOnNhd ℂ ψ (closedBall 0 ρ) := fun z hz ↦ hψ z (hnear hz).1
  have hψside (z : ℂ) (hz : z ∈ closedBall 0 ρ) : ψ z ∈ V ↔ 0 < z.im := hside z (hnear hz).1
  let P : Set ℂ := ball 0 ρ ∩ {z | 0 < z.im}
  have hPo : IsOpen P := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hPconn : IsConnected P := by
    apply ((convex_ball (0 : ℂ) ρ).inter (convex_halfSpace_im_gt 0)).isConnected
    refine ⟨((ρ / 2 : ℝ) : ℂ) * I, ?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg (half_pos hρ).le]
      exact half_lt_self hρ
    · simpa only [mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, I_re, I_im,
        mul_one, mul_zero, add_zero] using half_pos hρ
  let u := f.green ∘ ψ
  have hcont : ContinuousOn u (closedBall 0 ρ) := fun z hz ↦
    ((f.continuousAt_green_of_finiteDisks (hK.union_closedBall hr) (hnear hz).2).comp
      (hψa z hz).continuousAt).continuousWithinAt
  let T := f.toFun ∘ ψ
  have hTa : AnalyticOnNhd ℂ T P := fun z hz ↦ by
    have h := f.differentiableOn.analyticAt (f.isOpen.mem_nhds ((hψside z (ball_subset_closedBall hz.1)).mpr hz.2))
    exact h.comp (hψa z (ball_subset_closedBall hz.1))
  have hTn (z : ℂ) (hz : z ∈ P) : T z ≠ 0 := f.apply_ne_zero
    ((hψside z (ball_subset_closedBall hz.1)).mpr hz.2) (hnear (ball_subset_closedBall hz.1)).2
  have heq (z : ℂ) (hz : z ∈ P) : Real.log ‖T z‖ = -u z := by
    simp only [T, u, Function.comp_apply, f.green_eq ((hψside z (ball_subset_closedBall hz.1)).mpr hz.2), neg_neg]
  have hzero (z : ℂ) (hz : z ∈ closedBall 0 ρ) (hzi : z.im = 0) : u z = 0 :=
    f.green_eq_zero (fun hzV ↦ (ne_of_gt ((hψside z hz).mp hzV)) hzi)
  have hh : HarmonicOnNhd u P := fun z hz ↦ by
    refine (harmonicAt_congr_nhds ?_).mp ((hTa z hz).harmonicAt_log_norm (hTn z hz)).neg
    have hn : ∀ᶠ y in 𝓝 z, y ∈ P := hPo.mem_nhds hz
    exact hn.mono fun y hy ↦ by simp [heq y hy]
  let v := RiemannDynamics.reflectReal u
  have hv : HarmonicOnNhd v (ball 0 ρ) := harmonicOnNhd_reflectReal hρ hcont hh hzero
  have hv₀ : v 0 = 0 := (RiemannDynamics.reflectReal_of_im_nonneg (by simp : 0 ≤ (0 : ℂ).im)).trans
    (hzero 0 (mem_closedBall_self hρ.le) (by simp))
  have hv_nonneg (z : ℂ) (hz : z ∈ ball 0 ρ) (hi : 0 ≤ z.im) : 0 ≤ v z := by
    change 0 ≤ RiemannDynamics.reflectReal u z
    rw [RiemannDynamics.reflectReal_of_im_nonneg hi]
    exact f.green_nonneg _
  have hv_pos (z : ℂ) (hz : z ∈ ball 0 ρ) (hi : 0 < z.im) : 0 < v z := by
    change 0 < RiemannDynamics.reflectReal u z
    rw [RiemannDynamics.reflectReal_of_im_nonneg hi.le]
    exact f.green_pos ((hψside z (ball_subset_closedBall hz)).mpr hi) (hnear (ball_subset_closedBall hz)).2
  have hv_sign (z : ℂ) (hz : z ∈ ball 0 ρ) : 0 < v z ↔ 0 < z.im := by
    refine ⟨fun hp ↦ lt_of_not_ge fun hi ↦ ?_, hv_pos z hz⟩
    rcases eq_or_lt_of_le hi with he | he
    · have hz0 : v z = 0 := (RiemannDynamics.reflectReal_of_im_nonneg he.ge).trans
        (hzero z (ball_subset_closedBall hz) he)
      exact hp.ne' hz0
    · have hn : v z ≤ 0 := (if_neg (not_le_of_gt he)).trans_le (neg_nonpos.mpr (f.green_nonneg _))
      exact (not_lt_of_ge hn) hp
  obtain ⟨F, hF, hFT, hFn⟩ := exists_analytic_extension_of_harmonic_log_norm hPo hPconn
    (show P ⊆ ball 0 ρ from inter_subset_left) hTa hTn
    (fun z hz ↦ (heq z hz).trans (by
      change -u z = -RiemannDynamics.reflectReal u z
      rw [RiemannDynamics.reflectReal_of_im_nonneg hz.2.le]))
    (fun z hz ↦ (hv z hz).neg)
  have hF₀a := hF 0 (mem_ball_self hρ)
  have hFd := deriv_ne_zero_of_exp_reflection hρ hF₀a hv hv₀ hFn hv_nonneg hv_pos
  let G := F ∘ φ
  have hFwa : AnalyticAt ℂ F (φ w) := hφ₀.symm ▸ hF₀a
  have hGd : deriv G w ≠ 0 := by
    rw [(hFwa.differentiableAt.hasDerivAt.comp w hφ.differentiableAt.hasDerivAt).deriv, hφ₀]
    exact mul_ne_zero hFd hφd
  have hG₀ : ‖G w‖ = 1 := by simp [G, hφ₀, hFn 0 (mem_ball_self hρ), hv₀]
  have hφt : Tendsto φ (𝓝 w) (𝓝 0) := hφ₀ ▸ hφ.continuousAt
  have hφB := hφt.eventually (ball_mem_nhds (0 : ℂ) hρ)
  refine ⟨⟨G, hFwa.comp hφ, hGd, hG₀, ?_, ?_⟩⟩
  · filter_upwards [nhdsWithin_le_nhds hφB, nhdsWithin_le_nhds hleft, self_mem_nhdsWithin]
      with z hz hψφ hzV
    have hzP : φ z ∈ P := ⟨hz, (hψside _ (ball_subset_closedBall hz)).mp (hψφ.symm ▸ hzV)⟩
    exact (hFT hzP).trans (congrArg f.toFun hψφ)
  · filter_upwards [hφB, hleft] with z hz hψφ
    change F (φ z) ∈ ball (0 : ℂ) 1 ↔ z ∈ V
    rw [mem_ball, dist_zero_right, hFn _ hz, ← Real.exp_zero, Real.exp_lt_exp, Pi.neg_apply, neg_lt_zero,
      hv_sign _ hz, ← hψside _ (ball_subset_closedBall hz), hψφ]

end HeTang
