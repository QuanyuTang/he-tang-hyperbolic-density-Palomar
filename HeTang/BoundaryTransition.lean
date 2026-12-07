module

public import HeTang.BoundaryTrace
public import HeTang.BoundaryComparison
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

public section

namespace HeTang

open Complex Filter Function Metric Set Topology

theorem circlePoint_eq_exp (θ : ℝ) : circlePoint θ = Complex.exp ((θ : ℂ) * I) := by
  simp [circlePoint, circleMap]

theorem arg_circlePoint {θ : ℝ} (hθ : θ ∈ angleInterval) : (circlePoint θ).arg = θ := by
  rw [circlePoint_eq_exp, Complex.arg_exp_mul_I, toIocMod_eq_self]
  simpa only [angleInterval, two_mul, neg_add_cancel_left] using hθ

theorem circlePoint_arg_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : circlePoint z.arg = z := by
  rw [circlePoint_eq_exp]
  simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

theorem BoundaryDiskCoordinate.extend_eq_of_tendsto_invFun {V : Set ℂ}
    {g : CenteredDiskCoordinate V 0} {ξ w : ℂ} (e : BoundaryDiskCoordinate g w)
    (hξ : ξ ∈ closure unitDisk) (hlim : Tendsto g.invFun (𝓝[unitDisk] ξ) (𝓝 w)) : e.extend w = ξ := by
  haveI : NeBot (𝓝[unitDisk] ξ) := mem_closure_iff_nhdsWithin_neBot.mp hξ
  have hlim' : Tendsto g.invFun (𝓝[unitDisk] ξ) (𝓝[V] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, (eventually_mem_unitDisk_nhdsWithin ξ).mono fun _ hz ↦ g.inv_mapsTo hz⟩
  have ht : Tendsto (g.toFun ∘ g.invFun) (𝓝[unitDisk] ξ) (𝓝 ξ) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
      ((eventually_mem_unitDisk_nhdsWithin ξ).mono fun _ hz ↦ (g.right_inv hz).symm)
  exact tendsto_nhds_unique (e.tendsto_toFun.comp hlim') ht

theorem BoundaryDiskCoordinate.eventually_tendsto_toFun {V : Set ℂ}
    {g : CenteredDiskCoordinate V 0} {w : ℂ} (e : BoundaryDiskCoordinate g w) :
    ∀ᶠ x in 𝓝 w, Tendsto g.toFun (𝓝[V] x) (𝓝 (e.extend x)) := by
  filter_upwards [(eventually_nhdsWithin_iff.mp e.agree).eventually_nhds,
    e.analyticAt.eventually_analyticAt] with x hx ha
  have h : Tendsto e.extend (𝓝[V] x) (𝓝 (e.extend x)) := ha.continuousAt.continuousWithinAt
  exact h.congr' (eventually_nhdsWithin_iff.mpr hx)

theorem BoundaryDiskCoordinate.eventually_tendsto_invFun {V : Set ℂ}
    {g : CenteredDiskCoordinate V 0} {w : ℂ} (e : BoundaryDiskCoordinate g w) :
    ∀ᶠ ξ in 𝓝 (e.extend w), Tendsto g.invFun (𝓝[unitDisk] ξ) (𝓝 (e.inverse ξ)) := by
  filter_upwards [(eventually_nhdsWithin_iff.mp e.inverse_eventually_eq).eventually_nhds,
    e.inverse_analyticAt.eventually_analyticAt] with ξ hξ ha
  have h : Tendsto e.inverse (𝓝[unitDisk] ξ) (𝓝 (e.inverse ξ)) := ha.continuousAt.continuousWithinAt
  exact h.congr' (eventually_nhdsWithin_iff.mpr hξ)

/-- The transition between nested disk coordinates is holomorphic across a
common regular boundary arc. -/
theorem exists_analytic_boundary_transition {V W : Set ℂ} {w : ℂ}
    (f : CenteredDiskCoordinate V 0) (g : CenteredDiskCoordinate W 0) (hsub : W ⊆ V)
    (e : BoundaryDiskCoordinate f w) (d : BoundaryDiskCoordinate g w) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (d.extend w) ∧
      EqOn F (f.toFun ∘ g.invFun) unitDisk ∧
      (∀ z ∉ unitDisk, F z = e.extend (d.inverse z)) ∧
      ‖deriv F 0‖ = ‖deriv f.toFun 0‖ / ‖deriv g.toFun 0‖ := by
  classical
  let G := f.toFun ∘ g.invFun
  let H := e.extend ∘ d.inverse
  let F (z : ℂ) := if z ∈ unitDisk then G z else H z
  have heq : EqOn F G unitDisk := fun z hz ↦ if_pos hz
  have hnot : ∀ z ∉ unitDisk, F z = H z := fun z hz ↦ if_neg hz
  have he : AnalyticAt ℂ e.extend (d.inverse (d.extend w)) := by
    rw [d.inverse_apply]
    exact e.analyticAt
  have hH : AnalyticAt ℂ H (d.extend w) := he.comp d.inverse_analyticAt
  have hInv : Tendsto g.invFun (𝓝[unitDisk] (d.extend w)) (𝓝[V] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨d.tendsto_invFun,
      (eventually_mem_unitDisk_nhdsWithin (d.extend w)).mono fun _ hz ↦ hsub (g.inv_mapsTo hz)⟩
  have hHG : H =ᶠ[𝓝[unitDisk] (d.extend w)] G := by
    filter_upwards [d.inverse_eventually_eq, hInv.eventually e.agree] with z hde he
    exact (congrArg e.extend hde).trans he
  have hHF : H =ᶠ[𝓝 (d.extend w)] F := by
    filter_upwards [eventually_nhdsWithin_iff.mp hHG] with z hz
    by_cases hzD : z ∈ unitDisk
    · exact (hz hzD).trans (heq hzD).symm
    · exact (hnot z hzD).symm
  refine ⟨F, hH.congr hHF, heq, hnot, ?_⟩
  have hdF : F =ᶠ[𝓝 (0 : ℂ)] G := eventuallyEq_of_mem (isOpen_ball.mem_nhds zero_mem_unitDisk) heq
  have hdg := (g.inv_differentiableOn.differentiableAt (isOpen_ball.mem_nhds zero_mem_unitDisk)).hasDerivAt
  have hdf : HasDerivAt f.toFun (deriv f.toFun 0) (g.invFun 0) := g.inv_zero.symm ▸
    (f.differentiableOn.differentiableAt (f.isOpen.mem_nhds f.mem)).hasDerivAt
  rw [((hdf.comp 0 hdg).congr_of_eventuallyEq hdF).deriv, norm_mul]
  have hn := congrArg norm (g.deriv_mul g.mem)
  rw [g.map_point, norm_mul, norm_one] at hn
  apply (eq_div_iff (g.norm_deriv_pos g.mem).ne').mpr
  calc
    (‖deriv f.toFun 0‖ * ‖deriv g.invFun 0‖) * ‖deriv g.toFun 0‖ =
        ‖deriv g.invFun 0‖ * ‖deriv g.toFun 0‖ * ‖deriv f.toFun 0‖ := by ring
    _ = ‖deriv f.toFun 0‖ := by rw [hn, one_mul]

/-- On the boundary of a common added disk, a regular point of the smaller
exterior that belongs to its old exterior is a regular point of the larger
exterior as well. -/
theorem frontier_transfer_of_added_disk {K L : Set ℂ} {c w : ℂ} {r : ℝ}
    (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ L)
    (hw : w ∈ frontier (invertedExterior (L ∪ closedBall c r))) (hwL : w ∈ invertedExterior L) :
    w ∈ frontier (invertedExterior (K ∪ closedBall c r)) ∧ w ∈ invertedExterior K := by
  have h := inverted_exterior_frontier_disk hL hw hwL
  have hdis : w ∉ invertedExterior (K ∪ closedBall c r) := fun hw' ↦ by
    have hE : w ∈ invertedComplement (K ∪ closedBall c r) := connectedComponentIn_subset _ _ hw'
    exact ((mem_insert_iff.mp hE).resolve_left h.1) (Or.inr (sphere_subset_closedBall h.2.1))
  refine ⟨?_, invertedExterior_anti hKL hwL⟩
  rw [(isOpen_invertedExterior (hK.union (isCompact_closedBall _ _))).frontier_eq]
  exact ⟨closure_mono (invertedExterior_anti (union_subset_union hKL Subset.rfl)) hw.1, hdis⟩

end HeTang
