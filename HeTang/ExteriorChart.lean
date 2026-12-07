module

public import HeTang.CircleChart
public import HeTang.DiskCoordinate
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

public section

namespace HeTang

open Complex Filter Function Metric Set Topology

theorem exists_pos_closedBall_subset_of_mem_nhds {x : ℂ} {s : Set ℂ} (hs : s ∈ 𝓝 x) :
    ∃ r > 0, closedBall x r ⊆ s := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hsub⟩

/-- A local coordinate that straightens an open set also straightens the
component abutting the boundary point. -/
theorem exists_inverse_halfDisk_chart {E : Set ℂ} {a w : ℂ} (hw : w ∈ closure (connectedComponentIn E a))
    {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ w) (hφ₀ : φ w = 0) (hφd : deriv φ w ≠ 0)
    (hside : ∀ᶠ z in 𝓝 w, z ∈ E ↔ 0 < (φ z).im) :
    ∃ (ψ : ℂ → ℂ) (R : ℝ), 0 < R ∧ ψ 0 = w ∧ AnalyticOnNhd ℂ ψ (closedBall 0 R) ∧
      (∀ z ∈ closedBall 0 R, ψ z ∈ connectedComponentIn E a ↔ 0 < z.im) ∧
      (∀ᶠ z in 𝓝 w, ψ (φ z) = z) := by
  let ψ := hφ.hasStrictDerivAt.localInverse φ (deriv φ w) w hφd
  have hψleft : ∀ᶠ z in 𝓝 w, ψ (φ z) = z := hφ.hasStrictDerivAt.eventually_left_inverse hφd
  have hψ₀ : ψ 0 = w := hφ₀ ▸ hψleft.self_of_nhds
  have hψa : AnalyticAt ℂ ψ 0 := hφ₀ ▸ hφ.analyticAt_localInverse hφd
  have hψright : ∀ᶠ z in 𝓝 (0 : ℂ), φ (ψ z) = z :=
    hφ₀ ▸ hφ.hasStrictDerivAt.eventually_right_inverse hφd
  have hψside : ∀ᶠ z in 𝓝 (0 : ℂ), ψ z ∈ E ↔ 0 < z.im := by
    have hψcont : Tendsto ψ (𝓝 (0 : ℂ)) (𝓝 w) := hψ₀ ▸ hψa.continuousAt
    filter_upwards [hψcont.eventually hside, hψright] with z hs hr
    rwa [hr] at hs
  obtain ⟨R, hR, hneigh⟩ := exists_pos_closedBall_subset_of_mem_nhds
    (hψa.eventually_analyticAt.and hψside)
  have hψA : AnalyticOnNhd ℂ ψ (closedBall 0 R) := fun z hz ↦ (hneigh hz).1
  let P : Set ℂ := closedBall 0 R ∩ {z | 0 < z.im}
  have hP : IsPreconnected P := ((convex_closedBall (0 : ℂ) R).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hPE : ψ '' P ⊆ E := by
    rintro _ ⟨z, hz, rfl⟩
    exact ((hneigh hz.1).2).mpr hz.2
  have hφcont : Tendsto φ (𝓝 w) (𝓝 0) := hφ₀ ▸ hφ.continuousAt
  have hB : ∀ᶠ z in 𝓝 w, φ z ∈ closedBall 0 R :=
    hφcont.eventually (closedBall_mem_nhds _ hR)
  obtain ⟨z, ⟨hzB, hzleft, hzside⟩, hzC⟩ :=
    (mem_closure_iff_nhds.mp hw) _ (hB.and (hψleft.and hside))
  have hzP : z ∈ ψ '' P := ⟨φ z, ⟨hzB, hzside.mp (connectedComponentIn_subset _ _ hzC)⟩, hzleft⟩
  have hPC : ψ '' P ⊆ connectedComponentIn E a := by
    rw [connectedComponentIn_eq hzC]
    exact (hP.image ψ (hψA.continuousOn.mono inter_subset_left)).subset_connectedComponentIn hzP hPE
  refine ⟨ψ, R, hR, hψ₀, hψA, fun z hz ↦ ⟨?_, ?_⟩, hψleft⟩
  · exact fun h ↦ (hneigh hz).2.mp (connectedComponentIn_subset _ _ h)
  · exact fun h ↦ hPC (mem_image_of_mem _ (show z ∈ P from ⟨hz, h⟩))

/-- A point on the newly exposed circular boundary of the inverted exterior
has a holomorphic half-disk chart. -/
theorem exists_inverted_exterior_halfDisk_chart {K : Set ℂ} {c w : ℂ} {r : ℝ}
    (hK : IsCompact K) (hr : 0 < r) (hw : w ∈ frontier (invertedExterior (K ∪ closedBall c r)))
    (hwK : w ∈ invertedExterior K) :
    ∃ (φ ψ : ℂ → ℂ) (R : ℝ), AnalyticAt ℂ φ w ∧ φ w = 0 ∧ deriv φ w ≠ 0 ∧
      0 < R ∧ ψ 0 = w ∧ AnalyticOnNhd ℂ ψ (closedBall 0 R) ∧
      (∀ z ∈ closedBall 0 R, ψ z ∈ invertedExterior (K ∪ closedBall c r) ↔ 0 < z.im) ∧
      (∀ᶠ z in 𝓝 w, ψ (φ z) = z) := by
  obtain ⟨hwn, hwS, hside⟩ := inverted_exterior_frontier_disk hK hw hwK
  obtain ⟨T, hT, hT₀, hTd, hTside⟩ := exists_circle_boundary_chart hr hwS
  let φ : ℂ → ℂ := T ∘ Inv.inv
  have hφ : AnalyticAt ℂ φ w := hT.comp (analyticAt_inv hwn)
  have hφ₀ : φ w = 0 := hT₀
  have hφd : deriv φ w ≠ 0 := by
    rw [(hT.differentiableAt.hasDerivAt.comp w (hasDerivAt_inv hwn)).deriv]
    exact mul_ne_zero hTd (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hwn)))
  have hφside : ∀ᶠ z in 𝓝 w, z ∈ invertedComplement (K ∪ closedBall c r) ↔ 0 < (φ z).im := by
    filter_upwards [hside, (continuousAt_inv₀ hwn).eventually hTside] with z hz ht
    exact hz.trans ht.1.symm
  obtain ⟨ψ, R, hR, hψ₀, hψ, hψside, hψφ⟩ := exists_inverse_halfDisk_chart hw.1 hφ hφ₀ hφd hφside
  exact ⟨φ, ψ, R, hφ, hφ₀, hφd, hR, hψ₀, hψ, hψside, hψφ⟩

end HeTang
