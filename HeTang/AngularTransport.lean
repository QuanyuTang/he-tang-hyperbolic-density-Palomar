module

public import HeTang.BoundaryTransition
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

public section

namespace HeTang

open Complex Filter Function MeasureTheory Metric Set Topology

/-- The common part of the moving boundary is parametrized by the angle
of either disk coordinate. The derivative estimate comes from Koebe's
distortion theorem on the transition map. -/
theorem exists_angular_transport_of_added_disk {K L : Set ℂ} {c : ℂ} {r : ℝ}
    (hK : IsFiniteUnionOfClosedDisks K) (hL : IsFiniteUnionOfClosedDisks L) (hKL : K ⊆ L) (hr : 0 < r)
    {fK : CenteredDiskCoordinate (invertedExterior K) 0} {fL : CenteredDiskCoordinate (invertedExterior L) 0}
    {gK : CenteredDiskCoordinate (invertedExterior (K ∪ closedBall c r)) 0}
    {gL : CenteredDiskCoordinate (invertedExterior (L ∪ closedBall c r)) 0}
    (bK : GreenBoundaryTrace fK gK) (bL : GreenBoundaryTrace fL gL) :
    ∃ (S : Set ℝ) (T T' : ℝ → ℝ), MeasurableSet S ∧ S ⊆ angleInterval ∧
      (∫ θ in S, bL.value θ) = (∫ θ in angleInterval, bL.value θ) ∧
      InjOn T S ∧ MapsTo T S angleInterval ∧
      (∀ θ ∈ S, HasDerivWithinAt T (T' θ) S θ ∧
        (√(analyticCapacity (K ∪ closedBall c r) / analyticCapacity (L ∪ closedBall c r)))⁻¹ ≤ |T' θ|) ∧
      ∀ θ ∈ S, bL.point θ ∈ frontier (invertedExterior (L ∪ closedBall c r)) ∧
        bL.point θ ∈ invertedExterior L ∧ bL.value θ = fL.green (bL.point θ) ∧
        bK.value (T θ) = fK.green (bL.point θ) := by
  classical
  let P : Set ℝ := angleInterval ∩ {θ | 0 < bL.value θ}
  have hPm : MeasurableSet P := measurableSet_Ioc.inter (measurableSet_lt measurable_const bL.measurable_value)
  have hLpoint (θ : ℝ) (hθ : θ ∈ P) := bL.positive_point θ hθ.2
  have hKpoint (θ : ℝ) (hθ : θ ∈ P) := frontier_transfer_of_added_disk hK.isCompact hL.isCompact hKL
    (hLpoint θ hθ).1 (hLpoint θ hθ).2.1
  let eK (θ : ℝ) (hθ : θ ∈ P) : BoundaryDiskCoordinate gK (bL.point θ) :=
    (nonempty_boundaryDiskCoordinate_of_added_disk hK hr gK (hKpoint θ hθ).1 (hKpoint θ hθ).2).some
  let eL (θ : ℝ) (hθ : θ ∈ P) : BoundaryDiskCoordinate gL (bL.point θ) :=
    (nonempty_boundaryDiskCoordinate_of_added_disk hL hr gL (hLpoint θ hθ).1 (hLpoint θ hθ).2.1).some
  have hLangle (θ : ℝ) (hθ : θ ∈ P) : (eL θ hθ).extend (bL.point θ) = circlePoint θ :=
    (eL θ hθ).extend_eq_of_tendsto_invFun (circlePoint_mem_closure_unitDisk θ) (hLpoint θ hθ).2.2.2
  let ζ (θ : ℝ) : ℂ := if hθ : θ ∈ P then (eK θ hθ).extend (bL.point θ) else 0
  let T (θ : ℝ) := (ζ θ).arg
  have hζ (θ : ℝ) (hθ : θ ∈ P) : ζ θ = (eK θ hθ).extend (bL.point θ) := dif_pos hθ
  have hζn (θ : ℝ) (hθ : θ ∈ P) : ‖ζ θ‖ = 1 := (congrArg norm (hζ θ hθ)).trans (eK θ hθ).norm_one
  have hTinj : InjOn T P := by
    intro θ hθ η hη hT
    have h := Complex.ext_norm_arg ((hζn θ hθ).trans (hζn η hη).symm) hT
    have hpt := (eK θ hθ).extend_injective (eK η hη) ((hζ θ hθ).symm.trans (h.trans (hζ η hη)))
    have hξ : (eL θ hθ).extend (bL.point θ) = circlePoint η :=
      (eL θ hθ).extend_eq_of_tendsto_invFun (circlePoint_mem_closure_unitDisk η)
        (hpt.symm ▸ (hLpoint η hη).2.2.2)
    exact (arg_circlePoint hθ.1).symm.trans
      ((congrArg Complex.arg ((hLangle θ hθ).symm.trans hξ)).trans (arg_circlePoint hη.1))
  let B : Set ℝ := P ∩ {θ | T θ = Real.pi}
  have hB : B.Subsingleton := fun θ hθ η hη ↦ hTinj hθ.1 hη.1 (hθ.2.trans hη.2.symm)
  let S := P \ B
  have hSm : MeasurableSet S := hPm.diff hB.finite.measurableSet
  have hSP : S ⊆ P := sdiff_subset
  have hI : (∫ θ in S, bL.value θ) = ∫ θ in angleInterval, bL.value θ := by
    calc
      (∫ θ in S, bL.value θ) = ∫ θ in P, bL.value θ := by
        apply setIntegral_congr_set (sdiff_ae_eq_self.mpr ?_)
        exact measure_mono_null inter_subset_right (hB.finite.measure_zero volume)
      _ = ∫ θ in angleInterval, bL.value θ := by
        symm
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc inter_subset_left
        intro θ hθ
        exact le_antisymm (le_of_not_gt fun hp ↦ hθ.2 ⟨hθ.1, hp⟩) (bL.value_nonneg θ)
  have hsub : invertedExterior (L ∪ closedBall c r) ⊆ invertedExterior (K ∪ closedBall c r) :=
    invertedExterior_anti (union_subset_union hKL Subset.rfl)
  have hder (θ : ℝ) (hθ : θ ∈ S) : ∃ a : ℝ, HasDerivWithinAt T a S θ ∧
      (√(analyticCapacity (K ∪ closedBall c r) / analyticCapacity (L ∪ closedBall c r)))⁻¹ ≤ |a| := by
    let w := bL.point θ
    let ξ := circlePoint θ
    let d := eL θ hθ.1
    let e := eK θ hθ.1
    have hξ : d.extend w = ξ := hLangle θ hθ.1
    obtain ⟨F, hFa, hFdisk, hFout, hFd⟩ := exists_analytic_boundary_transition gK gL hsub e d
    have hξout : ξ ∉ unitDisk := by simp [ξ, unitDisk, mem_ball, dist_zero_right, norm_circlePoint]
    have hFξ : F ξ = ζ θ := by
      rw [hFout ξ hξout, ← hξ, d.inverse_apply, hζ θ hθ.1]
    have hFξn : ‖F ξ‖ = 1 := hFξ.symm ▸ hζn θ hθ.1
    have hFa' : AnalyticAt ℂ F ξ := hξ ▸ hFa
    have hG : DifferentiableOn ℂ (gK.toFun ∘ gL.invFun) unitDisk :=
      gK.differentiableOn.comp gL.inv_differentiableOn (gL.inv_mapsTo.mono_right hsub)
    have hGi : InjOn (gK.toFun ∘ gL.invFun) unitDisk := gK.injOn.comp gL.inv_injOn
      (gL.inv_mapsTo.mono_right hsub)
    have hGm := gK.mapsTo.comp (gL.inv_mapsTo.mono_right hsub)
    have hFz : F 0 = 0 := by rw [hFdisk zero_mem_unitDisk, Function.comp_apply, gL.inv_zero, gK.map_point]
    let a := (deriv F ξ * ξ / F ξ).re
    have hlow := koebe_boundary_radial_derivative_bound (hG.congr hFdisk)
      (hGi.congr hFdisk.symm) (hGm.congr hFdisk.symm) hFz (norm_circlePoint θ) hFξn hFa'.differentiableAt.hasDerivAt
    have hpos : 0 < √‖deriv F 0‖ := by
      rw [hFd]
      exact Real.sqrt_pos.mpr (div_pos (gK.norm_deriv_pos gK.mem) (gL.norm_deriv_pos gL.mem))
    have habs : (√‖deriv F 0‖)⁻¹ ≤ |a| :=
      (by rw [← one_div, div_le_iff₀ hpos, mul_comm]; exact hlow : (√‖deriv F 0‖)⁻¹ ≤ a).trans (le_abs_self _)
    rw [hFd, ← gK.analyticCapacity_eq, ← gL.analyticCapacity_eq] at habs
    have hsl : F ξ ∈ slitPlane := (mem_slitPlane_iff_arg.mpr ⟨fun he ↦ hθ.2 ⟨hθ.1, by rwa [hFξ] at he⟩,
      norm_pos_iff.mp (hFξn.symm ▸ zero_lt_one)⟩)
    have hAng : HasDerivAt (fun t : ℝ ↦ (F (circlePoint t)).arg) a θ := by
      simpa only [← circlePoint_eq_exp] using hasDerivAt_arg_circle_comp
        (show HasDerivAt F (deriv F ξ) (Complex.exp ((θ : ℂ) * I)) from
          circlePoint_eq_exp θ ▸ hFa'.differentiableAt.hasDerivAt)
        (circlePoint_eq_exp θ ▸ hsl)
    have hc : Continuous circlePoint := by simp only [funext circlePoint_eq_exp]; fun_prop
    have hNear := (hc.tendsto θ).eventually (hξ ▸ d.eventually_tendsto_invFun)
    have hdCont : Tendsto d.inverse (𝓝 ξ) (𝓝 w) := by
      have h : Tendsto d.inverse (𝓝 (d.extend w)) (𝓝 (d.inverse (d.extend w))) :=
        d.inverse_analyticAt.continuousAt
      rwa [d.inverse_apply, hξ] at h
    have hNear' := (hdCont.comp (hc.tendsto θ)).eventually e.eventually_tendsto_toFun
    have hEq : (fun t : ℝ ↦ (F (circlePoint t)).arg) =ᶠ[𝓝[S] θ] T := by
      filter_upwards [nhdsWithin_le_nhds hNear, nhdsWithin_le_nhds hNear', self_mem_nhdsWithin]
        with t hinv hf ht
      have htP : t ∈ P := ht.1
      haveI : NeBot (𝓝[unitDisk] (circlePoint t)) :=
        mem_closure_iff_nhdsWithin_neBot.mp (circlePoint_mem_closure_unitDisk t)
      have hwEq : d.inverse (circlePoint t) = bL.point t :=
        tendsto_nhds_unique hinv (hLpoint t htP).2.2.2
      haveI : NeBot (𝓝[invertedExterior (K ∪ closedBall c r)] (bL.point t)) :=
        mem_closure_iff_nhdsWithin_neBot.mp (hKpoint t htP).1.1
      change Tendsto gK.toFun (𝓝[invertedExterior (K ∪ closedBall c r)] (d.inverse (circlePoint t)))
        (𝓝 (e.extend (d.inverse (circlePoint t)))) at hf
      rw [hwEq] at hf
      have heq := tendsto_nhds_unique hf (eK t htP).tendsto_toFun
      have htout : circlePoint t ∉ unitDisk := by simp [unitDisk, mem_ball, dist_zero_right, norm_circlePoint]
      change (F (circlePoint t)).arg = (ζ t).arg
      rw [hFout _ htout, hwEq, heq, hζ t htP]
    exact ⟨a, hAng.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hEq.symm hθ, habs⟩
  choose A hA using hder
  let T' (θ : ℝ) := if hθ : θ ∈ S then A θ hθ else 0
  refine ⟨S, T, T', hSm, hSP.trans inter_subset_left, hI, hTinj.mono hSP, fun θ _ ↦ arg_mem_Ioc _, ?_, ?_⟩
  · intro θ hθ
    simpa only [T', dif_pos hθ] using hA θ hθ
  · intro θ hθ
    refine ⟨(hLpoint θ hθ.1).1, (hLpoint θ hθ.1).2.1, (hLpoint θ hθ.1).2.2.1.symm, ?_⟩
    apply bK.value_eq_at_boundary hK (hK.union_closedBall hr) (hKpoint θ hθ.1).1 (eK θ hθ.1)
    exact (hζ θ hθ.1).symm.trans (circlePoint_arg_of_norm_one (hζn θ hθ.1)).symm

end HeTang
