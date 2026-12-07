module

public import HeTang.DiskCoordinate
public import HeTang.DiskIncrements
public import HeTang.GreenDifference
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

@[expose] public section

namespace HeTang

open Filter InnerProductSpace Metric Set Topology

namespace CenteredDiskCoordinate

variable {V W : Set ℂ} (f : CenteredDiskCoordinate V 0)

/-- The Green function away from the pole in inverted coordinates, with
boundary value zero. The pole itself is assigned a dummy value. -/
noncomputable def green (w : ℂ) : ℝ := by
  classical
  exact if w ∈ V then -Real.log ‖f.toFun w‖ else 0

theorem green_eq {w : ℂ} (hw : w ∈ V) : f.green w = -Real.log ‖f.toFun w‖ := by
  classical
  simp [green, hw]

theorem green_eq_zero {w : ℂ} (hw : w ∉ V) : f.green w = 0 := by
  classical
  simp [green, hw]

theorem green_pos {w : ℂ} (hw : w ∈ V) (hw₀ : w ≠ 0) : 0 < f.green w := by
  rw [f.green_eq hw]
  exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr (f.apply_ne_zero hw hw₀)) (f.norm_lt_one hw))

theorem green_nonneg (w : ℂ) : 0 ≤ f.green w := by
  by_cases hw : w ∈ V
  · rcases eq_or_ne w 0 with rfl | hwn
    · rw [f.green_eq hw, f.map_point, norm_zero, Real.log_zero, neg_zero]
    · exact (f.green_pos hw hwn).le
  · rw [f.green_eq_zero hw]

theorem harmonicAt_green {w : ℂ} (hw : w ∈ V) (hw₀ : w ≠ 0) : HarmonicAt f.green w := by
  have h := (f.differentiableOn.analyticAt (f.isOpen.mem_nhds hw)).harmonicAt_log_norm
    (f.apply_ne_zero hw hw₀)
  refine (harmonicAt_congr_nhds ?_).mp h.neg
  have hn : ∀ᶠ z in 𝓝 w, z ∈ V := f.isOpen.mem_nhds hw
  exact hn.mono fun z hz ↦ (f.green_eq hz).symm

/-- The explicit Green bound associated with an omitted disk. -/
theorem green_le_of_closedBall_subset {K : Set ℂ} (f : CenteredDiskCoordinate (invertedExterior K) 0)
    {c w : ℂ} {r : ℝ} (hr : 0 < r) (hd : closedBall c r ⊆ K)
    (hw : w ∈ invertedExterior K) (hw₀ : w ≠ 0) : f.green w ≤ Real.log (dist w⁻¹ c / r) := by
  rw [f.green_eq hw]
  refine neg_log_norm_le_of_exterior_disk f.inv_differentiableOn f.inv_mapsTo f.mapsTo f.left_inv
    f.inv_zero hr (fun z hz hzne ↦ ?_) hw hw₀
  have hzE : z ∈ invertedComplement K := connectedComponentIn_subset _ _ hz
  have hzK : z⁻¹ ∉ K := (mem_insert_iff.mp hzE).resolve_left hzne
  exact lt_of_not_ge fun h ↦ hzK (hd (mem_closedBall.mpr h))

/-- For a finite union of disks the zero boundary values give a continuous
Green function away from the pole. -/
theorem continuousAt_green_of_finiteDisks {K : Set ℂ}
    (f : CenteredDiskCoordinate (invertedExterior K) 0) (hK : IsFiniteUnionOfClosedDisks K)
    {w : ℂ} (hw₀ : w ≠ 0) : ContinuousAt f.green w := by
  let U := invertedExterior K
  by_cases hw : w ∈ U
  · exact (f.harmonicAt_green hw hw₀).1.continuousAt
  by_cases hcl : w ∈ closure U
  · have hwfr : w ∈ frontier U := by rw [f.isOpen.frontier_eq]; exact ⟨hcl, hw⟩
    have hwE : w ∉ invertedComplement K := frontier_connectedComponentIn_disjoint (isOpen_invertedComplement hK.isCompact)
      (zero_mem_invertedComplement K) hwfr
    have hwK : w⁻¹ ∈ K := not_not.mp fun h ↦ hwE (mem_insert_of_mem _ h)
    obtain ⟨c, r, hr, hdw, hdK⟩ := hK.exists_closedBall_of_mem hwK
    have hdist : dist w⁻¹ c = r := by
      refine le_antisymm (mem_closedBall.mp hdw) (le_of_not_gt fun h ↦ ?_)
      have hNear : ∀ᶠ z in 𝓝 w, z ≠ 0 ∧ z⁻¹ ∈ ball c r :=
        ((continuousAt_id.eventually_ne hw₀).and
          ((continuousAt_inv₀ hw₀).preimage_mem_nhds (isOpen_ball.mem_nhds h)))
      obtain ⟨z, ⟨hzne, hzD⟩, hzU⟩ := (mem_closure_iff_nhds.mp hcl) _ hNear
      have hzE : z ∈ invertedComplement K := connectedComponentIn_subset _ _ hzU
      exact ((mem_insert_iff.mp hzE).resolve_left hzne) (hdK (ball_subset_closedBall hzD))
    let B (z : ℂ) := Real.log (dist z⁻¹ c / r)
    have hB₀ : B w = 0 := by simp [B, hdist, hr.ne']
    have hBc : ContinuousAt B w :=
      (((continuousAt_inv₀ hw₀).dist continuousAt_const).div_const r).log
        (by change dist w⁻¹ c / r ≠ 0; rw [hdist, div_self hr.ne']; exact one_ne_zero)
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hBc ε hε
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    have hBw := hnear hz
    rw [hB₀, Real.dist_eq, sub_zero] at hBw
    rw [f.green_eq_zero hw, Real.dist_eq, sub_zero, abs_of_nonneg (f.green_nonneg z)]
    by_cases hzU : z ∈ U
    · rcases eq_or_ne z 0 with rfl | hzne
      · simpa [f.green_eq f.mem, f.map_point] using hε
      · exact (f.green_le_of_closedBall_subset hr hdK hzU hzne).trans_lt (abs_lt.mp hBw).2
    · simpa [f.green_eq_zero hzU] using hε
  · have hn : ∀ᶠ z in 𝓝 w, z ∉ closure U := isClosed_closure.isOpen_compl.mem_nhds hcl
    exact continuousAt_const.congr
      (hn.mono fun z hz ↦ (f.green_eq_zero (fun hzU ↦ hz (subset_closure hzU))).symm)

/-- The difference of the Green functions of two nested domains, with the
removable value at their common pole. -/
noncomputable def greenDifference (g : CenteredDiskCoordinate W 0) (w : ℂ) : ℝ :=
  if w = 0 then Real.log (‖deriv g.toFun 0‖ / ‖deriv f.toFun 0‖) else f.green w - g.green w

theorem greenDifference_of_ne (g : CenteredDiskCoordinate W 0) {w : ℂ} (hw : w ≠ 0) :
    f.greenDifference g w = f.green w - g.green w := by simp [greenDifference, hw]

theorem continuousAt_greenDifference_zero (g : CenteredDiskCoordinate W 0) :
    ContinuousAt (f.greenDifference g) 0 := by
  let R (w : ℂ) := dslope g.toFun 0 w / dslope f.toFun 0 w
  have hdf := (Complex.differentiableOn_dslope (f.isOpen.mem_nhds f.mem)).mpr f.differentiableOn
  have hdg := (Complex.differentiableOn_dslope (g.isOpen.mem_nhds g.mem)).mpr g.differentiableOn
  have hR : ContinuousAt R 0 :=
    (hdg.continuousOn.continuousAt (g.isOpen.mem_nhds g.mem)).div
      (hdf.continuousOn.continuousAt (f.isOpen.mem_nhds f.mem))
      (by rw [dslope_same]; exact f.deriv_ne_zero f.mem)
  have hR₀ : R 0 ≠ 0 := by
    dsimp only [R]
    rw [dslope_same, dslope_same]
    exact div_ne_zero (g.deriv_ne_zero g.mem) (f.deriv_ne_zero f.mem)
  refine (hR.norm.log (norm_pos_iff.mpr hR₀).ne').congr ?_
  filter_upwards [f.isOpen.mem_nhds f.mem, g.isOpen.mem_nhds g.mem] with w hwV hwW
  rcases eq_or_ne w 0 with rfl | hw
  · simp [R, greenDifference, dslope_same]
  rw [f.greenDifference_of_ne g hw, f.green_eq hwV, g.green_eq hwW]
  have hfn := f.apply_ne_zero hwV hw
  have hgn := g.apply_ne_zero hwW hw
  have he : R w = g.toFun w / f.toFun w := by
    simp only [R, dslope_of_ne _ hw, slope_def_field, f.map_point, g.map_point, sub_zero]
    field_simp [hw, hfn]
  rw [he, norm_div, Real.log_div (norm_pos_iff.mpr hgn).ne' (norm_pos_iff.mpr hfn).ne']
  ring

theorem continuous_greenDifference_of_finiteDisks {K L : Set ℂ}
    (f : CenteredDiskCoordinate (invertedExterior K) 0) (g : CenteredDiskCoordinate (invertedExterior L) 0)
    (hK : IsFiniteUnionOfClosedDisks K) (hL : IsFiniteUnionOfClosedDisks L) :
    Continuous (f.greenDifference g) := by
  rw [continuous_iff_continuousAt]
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · exact f.continuousAt_greenDifference_zero g
  · have h := (f.continuousAt_green_of_finiteDisks hK hw).sub (g.continuousAt_green_of_finiteDisks hL hw)
    exact h.congr ((continuousAt_id.eventually_ne hw).mono fun z hz ↦ (f.greenDifference_of_ne g hz).symm)

theorem circleAverage_greenDifference_comp (g : CenteredDiskCoordinate W 0) (hsub : W ⊆ V)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    Real.circleAverage (f.greenDifference g ∘ g.invFun) 0 r =
      Real.log (‖deriv g.toFun 0‖ / ‖deriv f.toFun 0‖) := by
  rw [Real.circleAverage_congr_sphere (f₂ := fun z ↦ Real.log ‖g.toFun (g.invFun z)‖ -
    Real.log ‖f.toFun (g.invFun z)‖)]
  · exact circleAverage_log_norm_difference g.isOpen g.mem (f.differentiableOn.mono hsub)
      g.differentiableOn g.inv_differentiableOn g.inv_mapsTo g.inv_injOn g.inv_zero f.map_point g.map_point
      (f.deriv_ne_zero f.mem) (g.deriv_ne_zero g.mem)
      (fun _ hw ↦ f.apply_ne_zero (hsub hw)) (fun _ hw ↦ g.apply_ne_zero hw) hr hr₁
  · intro z hz
    rw [abs_of_pos hr] at hz
    have hzD : z ∈ unitDisk := sphere_subset_ball hr₁ hz
    have hzn : z ≠ 0 := fun h ↦ hr.ne' (by simpa [h] using (mem_sphere.mp hz).symm)
    have hpn : g.invFun z ≠ 0 := fun h ↦ hzn (g.inv_injOn hzD zero_mem_unitDisk (h.trans g.inv_zero.symm))
    rw [Function.comp_apply, f.greenDifference_of_ne g hpn, f.green_eq (hsub (g.inv_mapsTo hzD)),
      g.green_eq (g.inv_mapsTo hzD)]
    ring

end CenteredDiskCoordinate

end HeTang
