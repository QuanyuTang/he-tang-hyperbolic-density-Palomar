module

public import HeTang.BoundaryCoordinate
public import HeTang.BoundaryAverage
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Compactness.Compact

@[expose] public section

namespace HeTang

open Complex Filter Function MeasureTheory Metric Set Topology

def angleInterval : Set ℝ := Ioc (-Real.pi) Real.pi

noncomputable def circlePoint (θ : ℝ) : ℂ := circleMap 0 1 θ

theorem norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 := by
  simpa only [circlePoint, mem_sphere, dist_zero_right] using circleMap_mem_sphere (0 : ℂ) zero_le_one θ

theorem circlePoint_mem_closure_unitDisk (θ : ℝ) : circlePoint θ ∈ closure unitDisk := by
  rw [unitDisk, closure_ball _ one_ne_zero, mem_closedBall, dist_zero_right, norm_circlePoint]

theorem eventually_mem_unitDisk_nhdsWithin (ξ : ℂ) : ∀ᶠ z in 𝓝[unitDisk] ξ, z ∈ unitDisk :=
  self_mem_nhdsWithin

theorem CenteredDiskCoordinate.ne_zero_of_mem_frontier {V : Set ℂ} (f : CenteredDiskCoordinate V 0) {w : ℂ}
    (hw : w ∈ frontier V) : w ≠ 0 := by
  intro h
  rw [f.isOpen.frontier_eq] at hw
  exact hw.2 (h.symm ▸ f.mem)

private theorem tendsto_coordinate_on_inverse_filter {V : Set ℂ} (f : CenteredDiskCoordinate V 0)
    (ξ : ℂ) : Tendsto f.toFun (map f.invFun (𝓝[unitDisk] ξ)) (𝓝 ξ) := by
  rw [tendsto_map'_iff]
  refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
  exact (eventually_mem_unitDisk_nhdsWithin ξ).mono fun z hz ↦ (f.right_inv hz).symm

private theorem inverse_cluster_mem_frontier {V : Set ℂ} (f : CenteredDiskCoordinate V 0)
    {ξ w : ℂ} (hξ : ‖ξ‖ = 1) (hw : w ∈ closure V)
    (hc : ClusterPt w (map f.invFun (𝓝[unitDisk] ξ))) : w ∈ frontier V := by
  rw [f.isOpen.frontier_eq]
  refine ⟨hw, fun hwV ↦ ?_⟩
  let l := map f.invFun (𝓝[unitDisk] ξ)
  let m := 𝓝 w ⊓ l
  letI : NeBot m := hc
  have hm : m ≤ 𝓝[V] w := le_inf inf_le_left
    (inf_le_right.trans (le_principal_iff.mpr (mem_map.mpr
      ((eventually_mem_unitDisk_nhdsWithin ξ).mono fun _ hz ↦ f.inv_mapsTo hz))))
  have hA : Tendsto f.toFun m (𝓝 (f.toFun w)) := (f.differentiableOn.continuousOn w hwV).mono_left hm
  have hB : Tendsto f.toFun m (𝓝 ξ) := (tendsto_coordinate_on_inverse_filter f ξ).mono_left inf_le_right
  exact (f.norm_lt_one hwV).ne (tendsto_nhds_unique hA hB ▸ hξ)

/-- A boundary value of the Green difference comes from a regular point of
the added circle if it is positive. The compactness argument also gives the
zero boundary values without a continuous extension of the whole inverse. -/
theorem exists_tendsto_greenDifference_boundary {K : Set ℂ} {c ξ : ℂ} {r : ℝ}
    (hK : IsFiniteUnionOfClosedDisks K) (hbase : closedBall (0 : ℂ) 1 ⊆ K) (hr : 0 < r)
    (f : CenteredDiskCoordinate (invertedExterior K) 0)
    (g : CenteredDiskCoordinate (invertedExterior (K ∪ closedBall c r)) 0) (hξ : ‖ξ‖ = 1) :
    ∃ b : ℝ, 0 ≤ b ∧ Tendsto (f.greenDifference g ∘ g.invFun) (𝓝[unitDisk] ξ) (𝓝 b) ∧
      (0 < b → ∃ w ∈ frontier (invertedExterior (K ∪ closedBall c r)),
        w ∈ invertedExterior K ∧ f.green w = b ∧ Tendsto g.invFun (𝓝[unitDisk] ξ) (𝓝 w)) := by
  let V := invertedExterior (K ∪ closedBall c r)
  let L := map g.invFun (𝓝[unitDisk] ξ)
  let G := f.greenDifference g
  have hG : Continuous G := f.continuous_greenDifference_of_finiteDisks g hK (hK.union_closedBall hr)
  have hV : closure V ⊆ closedBall (0 : ℂ) 1 := closure_minimal
    ((invertedExterior_subset_unitDisk (hbase.trans subset_union_left)).trans ball_subset_closedBall)
    isClosed_closedBall
  have hcompact : IsCompact (closure V) := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hV
  have hL : closure V ∈ L := mem_map.mpr
    ((eventually_mem_unitDisk_nhdsWithin ξ).mono fun _ hz ↦ subset_closure (g.inv_mapsTo hz))
  have hfr (w : ℂ) (hw : w ∈ closure V) (hwL : ClusterPt w L) : w ∈ frontier V :=
    inverse_cluster_mem_frontier g hξ hw hwL
  have hGfr (w : ℂ) (hw : w ∈ frontier V) : G w = f.green w := by
    have hnot : w ∉ V := by
      have h := hw
      rw [g.isOpen.frontier_eq] at h
      exact h.2
    change f.greenDifference g w = f.green w
    rw [f.greenDifference_of_ne g (g.ne_zero_of_mem_frontier hw), g.green_eq_zero hnot, sub_zero]
  by_cases he : ∃ w ∈ closure V, ClusterPt w L ∧ w ∈ invertedExterior K
  · obtain ⟨w, hw, hwL, hwK⟩ := he
    have hwfr := hfr w hw hwL
    obtain ⟨e⟩ := nonempty_boundaryDiskCoordinate_of_added_disk hK hr g hwfr hwK
    let M := 𝓝 w ⊓ L
    letI : NeBot M := hwL
    have hm : M ≤ 𝓝[V] w := le_inf inf_le_left
      (inf_le_right.trans (le_principal_iff.mpr (mem_map.mpr
        ((eventually_mem_unitDisk_nhdsWithin ξ).mono fun _ hz ↦ g.inv_mapsTo hz))))
    have hval : e.extend w = ξ := tendsto_nhds_unique (e.tendsto_toFun.mono_left hm)
      ((tendsto_coordinate_on_inverse_filter g ξ).mono_left inf_le_right)
    have hlim : Tendsto g.invFun (𝓝[unitDisk] ξ) (𝓝 w) := hval ▸ e.tendsto_invFun
    have hGc : Tendsto G (𝓝 w) (𝓝 (G w)) := hG.continuousAt
    rw [hGfr w hwfr] at hGc
    exact ⟨f.green w, f.green_nonneg w, hGc.comp hlim,
      fun _ ↦ ⟨w, hwfr, hwK, rfl, hlim⟩⟩
  · have hzero : Tendsto G L (𝓝 0) := by
      apply (hG.tendsto_nhdsSet_nhds (s := {w | G w = 0}) (b := 0) (fun _ hw ↦ hw)).mono_left
      refine hcompact.le_nhdsSet_of_clusterPt hL (fun w hw hc ↦ ?_)
      exact (hGfr w (hfr w hw hc)).trans (f.green_eq_zero fun hk ↦ he ⟨w, hw, hc, hk⟩)
    exact ⟨0, le_rfl, tendsto_map'_iff.mp hzero, fun h ↦ (lt_irrefl _ h).elim⟩

/-- The boundary integral of a Green difference and the points where its
positive values occur. -/
structure GreenBoundaryTrace {K L : Set ℂ} (f : CenteredDiskCoordinate (invertedExterior K) 0)
    (g : CenteredDiskCoordinate (invertedExterior L) 0) where
  value : ℝ → ℝ
  point : ℝ → ℂ
  measurable_value : Measurable value
  integrable_value : IntegrableOn value angleInterval
  value_nonneg : ∀ θ, 0 ≤ value θ
  integral_eq : (∫ θ in angleInterval, value θ) = (2 * Real.pi) * Real.log (analyticCapacity L / analyticCapacity K)
  tendsto_value : ∀ θ, Tendsto (f.greenDifference g ∘ g.invFun)
    (𝓝[unitDisk] (circlePoint θ)) (𝓝 (value θ))
  positive_point : ∀ θ, 0 < value θ →
    point θ ∈ frontier (invertedExterior L) ∧ point θ ∈ invertedExterior K ∧
      f.green (point θ) = value θ ∧ Tendsto g.invFun (𝓝[unitDisk] (circlePoint θ)) (𝓝 (point θ))

theorem GreenBoundaryTrace.value_eq_at_boundary {K L : Set ℂ}
    {f : CenteredDiskCoordinate (invertedExterior K) 0} {g : CenteredDiskCoordinate (invertedExterior L) 0}
    (b : GreenBoundaryTrace f g) (hK : IsFiniteUnionOfClosedDisks K) (hL : IsFiniteUnionOfClosedDisks L)
    {θ : ℝ} {w : ℂ} (hw : w ∈ frontier (invertedExterior L)) (e : BoundaryDiskCoordinate g w)
    (he : e.extend w = circlePoint θ) : b.value θ = f.green w := by
  have hw₀ := g.ne_zero_of_mem_frontier hw
  have hwV : w ∉ invertedExterior L := (g.isOpen.frontier_eq ▸ hw).2
  have hG : Tendsto (f.greenDifference g) (𝓝 w) (𝓝 (f.greenDifference g w)) :=
    (f.continuous_greenDifference_of_finiteDisks g hK hL).continuousAt
  have hval : f.greenDifference g w = f.green w := by
    rw [f.greenDifference_of_ne g hw₀, g.green_eq_zero hwV, sub_zero]
  have hξ : NeBot (𝓝[unitDisk] (circlePoint θ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (circlePoint_mem_closure_unitDisk θ)
  exact tendsto_nhds_unique (b.tendsto_value θ) (hval ▸ hG.comp (he ▸ e.tendsto_invFun))

theorem nonempty_greenBoundaryTrace_of_added_disk {K : Set ℂ} {c : ℂ} {r : ℝ}
    (hK : IsFiniteUnionOfClosedDisks K) (hbase : closedBall (0 : ℂ) 1 ⊆ K) (hr : 0 < r)
    (f : CenteredDiskCoordinate (invertedExterior K) 0)
    (g : CenteredDiskCoordinate (invertedExterior (K ∪ closedBall c r)) 0) :
    Nonempty (GreenBoundaryTrace f g) := by
  classical
  choose b hb₀ hbLim hbPt using fun θ : ℝ ↦
    exists_tendsto_greenDifference_boundary hK hbase hr f g (norm_circlePoint θ)
  let p (θ : ℝ) := if hp : 0 < b θ then (hbPt θ hp).choose else 0
  let G := f.greenDifference g
  let D := G ∘ g.invFun
  have hGc : Continuous G := f.continuous_greenDifference_of_finiteDisks g hK (hK.union_closedBall hr)
  have hDc : ContinuousOn D unitDisk := hGc.comp_continuousOn g.inv_differentiableOn.continuousOn
  have hsub : invertedExterior (K ∪ closedBall c r) ⊆ unitDisk :=
    invertedExterior_subset_unitDisk (hbase.trans subset_union_left)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) 1).image (hGc.norm)).bddAbove
  have hDb (z : ℂ) (hz : z ∈ unitDisk) : ‖D z‖ ≤ M :=
    hM (mem_image_of_mem _ (ball_subset_closedBall (hsub (g.inv_mapsTo hz))))
  let a (n : ℕ) := 1 - (1 / ((n : ℝ) + 1)) / 2
  have ha (n : ℕ) : 0 < a n ∧ a n < 1 := by
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    dsimp [a]; constructor <;> linarith
  have haLim : Tendsto a atTop (𝓝 1) := by
    simpa only [zero_div, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat.div_const 2)
  have hmaps (n : ℕ) (θ : ℝ) : circleMap 0 (a n) θ ∈ unitDisk :=
    sphere_subset_ball (ha n).2 (circleMap_mem_sphere _ (ha n).1.le _)
  have hl (θ : ℝ) : Tendsto (fun n ↦ D (circleMap 0 (a n) θ)) atTop (𝓝 (b θ)) := by
    apply (hbLim θ).comp
    have hC : Continuous (fun s : ℝ ↦ circleMap (0 : ℂ) s θ) := by unfold circleMap; fun_prop
    exact tendsto_nhdsWithin_iff.mpr ⟨(hC.tendsto 1).comp haLim,
      Eventually.of_forall fun n ↦ hmaps n θ⟩
  have hFm (n : ℕ) : Measurable (fun θ ↦ D (circleMap 0 (a n) θ)) :=
    (continuousOn_univ.mp (hDc.comp (continuous_circleMap _ _).continuousOn
      (fun θ _ ↦ hmaps n θ))).measurable
  have hbm := measurable_of_tendsto_metrizable hFm (tendsto_pi_nhds.mpr hl)
  have hbound (θ : ℝ) : ‖b θ‖ ≤ M := le_of_tendsto' ((hl θ).norm) (fun n ↦ hDb _ (hmaps n θ))
  have hbi : IntegrableOn b angleInterval := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ M) angleInterval :=
      (continuousOn_const.intervalIntegrable_of_Icc (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])).1
    exact hconst.mono' hbm.aestronglyMeasurable (Eventually.of_forall hbound)
  have hmean := integral_boundary_eq_of_circle_averages hDc hDb ha
    (fun n ↦ f.circleAverage_greenDifference_comp g (invertedExterior_anti subset_union_left) (ha n).1 (ha n).2)
    (Eventually.of_forall hl)
  rw [← f.analyticCapacity_eq, ← g.analyticCapacity_eq] at hmean
  refine ⟨⟨b, p, hbm, hbi, hb₀, hmean, hbLim, ?_⟩⟩
  intro θ hθ
  simpa only [p, dif_pos hθ] using (hbPt θ hθ).choose_spec

end HeTang
