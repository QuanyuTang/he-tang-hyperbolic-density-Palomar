module

public import HeTang.AngularTransport
public import HeTang.DiskGrowth
public import HeTang.VariationComparison

public section

namespace HeTang

open Complex Filter Function Metric MeasureTheory Set Topology

private theorem GreenBoundaryTrace.log_ratio_le {K L : Set ℂ}
    {f : CenteredDiskCoordinate (invertedExterior K) 0} {g : CenteredDiskCoordinate (invertedExterior L) 0}
    (b : GreenBoundaryTrace f g) {M : ℝ} (h : ∀ θ, b.value θ ≤ M) :
    Real.log (analyticCapacity L / analyticCapacity K) ≤ M := by
  have hp : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hconst : IntegrableOn (fun _ : ℝ ↦ M) angleInterval :=
    (continuousOn_const.intervalIntegrable_of_Icc hp).1
  have hi := setIntegral_mono_on b.integrable_value hconst measurableSet_Ioc (fun θ _ ↦ h θ)
  rw [b.integral_eq, setIntegral_const, smul_eq_mul, angleInterval, Real.volume_real_Ioc_of_le hp,
    show Real.pi - -Real.pi = 2 * Real.pi by ring] at hi
  exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < 2 * Real.pi)).mp hi

private theorem value_le_of_disk_growth {K : Set ℂ} {p c : ℂ} {r s t : ℝ}
    (hK : IsCompact K) (hr : 0 < r) (hs : 0 < s) (hst : s ≤ t) (hp : p ∈ closedBall c r)
    (hKs : closedDiskFromPoint p c r s ⊆ K)
    {f : CenteredDiskCoordinate (invertedExterior K) 0}
    {g : CenteredDiskCoordinate (invertedExterior (K ∪ closedDiskFromPoint p c r t)) 0}
    (b : GreenBoundaryTrace f g) (θ : ℝ) : b.value θ ≤ 2 * (t - s) / s := by
  by_cases hθ : 0 < b.value θ
  · obtain ⟨hw, hwK, hv, _⟩ := b.positive_point θ hθ
    obtain ⟨hw₀, hwD, _⟩ := inverted_exterior_frontier_disk hK hw hwK
    let w := b.point θ
    let cₛ := p + (s : ℂ) * (c - p)
    have hsR : 0 < s * r := mul_pos hs hr
    have hd := mem_closedBall.mp (closedDiskFromPoint_subset_expanded hp hst (sphere_subset_closedBall hwD))
    have hwE : w ∈ invertedComplement K := connectedComponentIn_subset _ _ hwK
    have hwNot : w⁻¹ ∉ K := (mem_insert_iff.mp hwE).resolve_left hw₀
    have hdist : 0 < dist w⁻¹ cₛ := hsR.trans (lt_of_not_ge (fun h ↦ hwNot (hKs (mem_closedBall.mpr h))))
    rw [← hv]
    calc
      f.green w ≤ Real.log (dist w⁻¹ cₛ / (s * r)) := f.green_le_of_closedBall_subset hsR hKs hwK hw₀
      _ ≤ dist w⁻¹ cₛ / (s * r) - 1 := Real.log_le_sub_one_of_pos (div_pos hdist hsR)
      _ ≤ ((2 * t - s) * r) / (s * r) - 1 := sub_le_sub_right (div_le_div_of_nonneg_right hd hsR.le) _
      _ = 2 * (t - s) / s := by
        field_simp [hs.ne', hr.ne']
        ring
  · exact (le_of_not_gt hθ).trans (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hst)) hs.le)

/-- Koebe's distortion estimates for the Green values and for the angular
change of variables compare sufficiently short capacity increments. -/
theorem capacity_increment_le_of_small_green_values {K L : Set ℂ} {c : ℂ} {r ε : ℝ}
    (hK : IsFiniteUnionOfClosedDisks K) (hL : IsFiniteUnionOfClosedDisks L) (hKL : K ⊆ L) (hr : 0 < r)
    {fK : CenteredDiskCoordinate (invertedExterior K) 0} {fL : CenteredDiskCoordinate (invertedExterior L) 0}
    {gK : CenteredDiskCoordinate (invertedExterior (K ∪ closedBall c r)) 0}
    {gL : CenteredDiskCoordinate (invertedExterior (L ∪ closedBall c r)) 0}
    (bK : GreenBoundaryTrace fK gK) (bL : GreenBoundaryTrace fL gL) (hε : 0 ≤ ε)
    (hsmall : ∀ θ, Real.sinh (bK.value θ / 2) ≤ (1 + ε) * (bK.value θ / 2))
    (hlog : Real.sinh (Real.log (analyticCapacity (L ∪ closedBall c r) / analyticCapacity L) / 2) ≤
      (1 + ε) * (Real.log (analyticCapacity (L ∪ closedBall c r) / analyticCapacity L) / 2)) :
    analyticCapacity (L ∪ closedBall c r) - analyticCapacity L ≤
      (1 + ε) ^ 2 * (analyticCapacity (K ∪ closedBall c r) - analyticCapacity K) := by
  obtain ⟨S, T, T', hS, hSI, hMean, hi, hmap, hder, hpts⟩ :=
    exists_angular_transport_of_added_disk hK hL hKL hr bK bL
  have hcmp (θ : ℝ) (hθ : θ ∈ S) : bL.value θ ≤
      ((1 + ε) * √(analyticCapacity K / analyticCapacity L)) * bK.value (T θ) := by
    obtain ⟨hwfr, hw, hu, hv⟩ := hpts θ hθ
    let w := bL.point θ
    have hwn : w ≠ 0 := gL.ne_zero_of_mem_frontier hwfr
    have hVK : w ∈ invertedExterior K := invertedExterior_anti hKL hw
    have he := sinh_green_le_of_nested_disk_coordinates (invertedExterior_anti hKL) fK.isOpen fL.isOpen
      fK.differentiableOn fK.injOn fK.mapsTo fK.map_point fL.differentiableOn fL.mapsTo
      fL.inv_differentiableOn fL.inv_mapsTo fL.right_inv fL.left_inv fL.inv_zero w hw hwn
    rw [← fL.green_eq hw, ← fK.green_eq hVK, ← fK.analyticCapacity_eq, ← fL.analyticCapacity_eq,
      ← hu, ← hv] at he
    have hmono := mul_le_mul_of_nonneg_left (hsmall (T θ)) (Real.sqrt_nonneg (analyticCapacity K / analyticCapacity L))
    have h := (le_sinh_of_nonneg (div_nonneg (bL.value_nonneg θ) (by norm_num))).trans (he.trans hmono)
    calc
      bL.value θ = 2 * (bL.value θ / 2) := by ring
      _ ≤ 2 * (√(analyticCapacity K / analyticCapacity L) * ((1 + ε) * (bK.value (T θ) / 2))) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      _ = ((1 + ε) * √(analyticCapacity K / analyticCapacity L)) * bK.value (T θ) := by ring
  have hcap (U : Set ℂ) (f : CenteredDiskCoordinate (invertedExterior U) 0) : 0 < analyticCapacity U := by
    rw [f.analyticCapacity_eq]
    exact f.norm_deriv_pos f.mem
  exact capacity_increment_le_of_boundary_change hS measurableSet_Ioc (bL.integrable_value.mono_set hSI)
    bK.integrable_value (fun θ hθ ↦ (hder θ hθ).1) hi hmap (hcap _ fL) (hcap _ gL) (hcap _ fK)
    (analyticCapacity_mono (hK.union_closedBall hr).isCompact subset_union_left) (by positivity) hε
    (hMean.trans bL.integral_eq) bK.integral_eq (fun θ _ ↦ bK.value_nonneg θ) (fun θ hθ ↦ (hder θ hθ).2)
    hcmp hlog

/-- The comparison for an entire disk follows from the comparison for small
expansions of disks homothetic from a common point. -/
theorem single_disk_increment_of_exterior_coordinates
    (hcoord : ∀ K : Set ℂ, IsCompact K → IsConnected K → closedBall (0 : ℂ) 1 ⊆ K →
      Nonempty (CenteredDiskCoordinate (invertedExterior K) 0))
    {A C : Set ℂ} (hA : IsFiniteUnionOfClosedDisks A) (hC : IsFiniteUnionOfClosedDisks C)
    (hcA : IsConnected A) (hcC : IsConnected C) (hbaseA : closedBall (0 : ℂ) 1 ⊆ A)
    (hbaseC : closedBall (0 : ℂ) 1 ⊆ C) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hmeet : (C ∩ closedBall c r).Nonempty) :
    analyticCapacity (A ∪ (C ∪ closedBall c r)) + analyticCapacity C ≤
      analyticCapacity (A ∪ C) + analyticCapacity (C ∪ closedBall c r) := by
  obtain ⟨p, hpC, hp⟩ := hmeet
  refine capacity_increment_of_short_disk_growth_comparison hA.isCompact hC.isCompact hpC hp ?_
  have hAc : IsConnected (A ∪ C) := hcA.union
    ⟨0, hbaseA (mem_closedBall_self zero_le_one), hbaseC (mem_closedBall_self zero_le_one)⟩ hcC
  let D := closedDiskFromPoint p c r
  have hDp (v : ℝ) (hv : 0 ≤ v) : p ∈ D v := (closedDiskFromPoint_mono hp hv) (by simp)
  have hDconn (v : ℝ) (hv : 0 < v) : IsConnected (D v) :=
    (convex_closedBall _ _).isConnected ⟨p, hDp v hv.le⟩
  intro a ha ε hε
  let e := min (ε / 3) 1
  have he : 0 < e := lt_min (by positivity) zero_lt_one
  have he₁ : (1 + e) ^ 2 ≤ 1 + ε := by
    have he' := min_le_right (ε / 3) 1
    have he'' := min_le_left (ε / 3) 1
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr he')]
  obtain ⟨η, hη, hsinh⟩ := exists_pos_sinh_le_linear he
  refine ⟨a * η, mul_pos ha.1 hη, fun s hs t ht hstep ↦ ?_⟩
  have hs₀ : 0 < s := ha.1.trans_le hs.1
  have ht₀ : 0 < t := hs₀.trans_le ht.1
  have hst : D s ⊆ D t := closedDiskFromPoint_mono hp ht.1
  let K := C ∪ D s
  let L := (A ∪ C) ∪ D s
  have hK : IsFiniteUnionOfClosedDisks K := hC.union_closedBall (mul_pos hs₀ hr)
  have hL : IsFiniteUnionOfClosedDisks L := (hA.union hC).union_closedBall (mul_pos hs₀ hr)
  have hKL : K ⊆ L := union_subset_union subset_union_right Subset.rfl
  have hKbase : closedBall (0 : ℂ) 1 ⊆ K := hbaseC.trans subset_union_left
  have hLbase := hKbase.trans hKL
  have hKconn : IsConnected K := hcC.union ⟨p, hpC, hDp s hs₀.le⟩ (hDconn s hs₀)
  have hLconn : IsConnected L := hAc.union ⟨p, Or.inr hpC, hDp s hs₀.le⟩ (hDconn s hs₀)
  have hKtconn : IsConnected (K ∪ D t) := hKconn.union ⟨p, Or.inl hpC, hDp t ht₀.le⟩ (hDconn t ht₀)
  have hLtconn : IsConnected (L ∪ D t) := hLconn.union ⟨p, Or.inl (Or.inr hpC), hDp t ht₀.le⟩ (hDconn t ht₀)
  have hKt : IsFiniteUnionOfClosedDisks (K ∪ D t) := hK.union_closedBall (mul_pos ht₀ hr)
  have hLt : IsFiniteUnionOfClosedDisks (L ∪ D t) := hL.union_closedBall (mul_pos ht₀ hr)
  obtain ⟨fK⟩ := hcoord K hK.isCompact hKconn hKbase
  obtain ⟨fL⟩ := hcoord L hL.isCompact hLconn hLbase
  obtain ⟨gK⟩ := hcoord (K ∪ D t) hKt.isCompact hKtconn (hKbase.trans subset_union_left)
  obtain ⟨gL⟩ := hcoord (L ∪ D t) hLt.isCompact hLtconn (hLbase.trans subset_union_left)
  obtain ⟨bK⟩ := nonempty_greenBoundaryTrace_of_added_disk hK hKbase (mul_pos ht₀ hr) fK gK
  obtain ⟨bL⟩ := nonempty_greenBoundaryTrace_of_added_disk hL hLbase (mul_pos ht₀ hr) fL gL
  have hηbound : (t - s) / s ≤ η :=
    (div_le_iff₀ hs₀).mpr (hstep.trans ((mul_le_mul_of_nonneg_right hs.1 hη.le).trans_eq (mul_comm s η)))
  have hboundK (θ : ℝ) : bK.value θ / 2 ≤ η := by
    have hv := value_le_of_disk_growth hK.isCompact hr hs₀ ht.1 hp subset_union_right bK θ
    linarith only [hv, hηbound, show 2 * (t - s) / s = 2 * ((t - s) / s) by ring]
  have hboundL : Real.log (analyticCapacity (L ∪ D t) / analyticCapacity L) ≤ 2 * (t - s) / s :=
    bL.log_ratio_le (value_le_of_disk_growth hL.isCompact hr hs₀ ht.1 hp subset_union_right bL)
  have hlog₀ : 0 ≤ Real.log (analyticCapacity (L ∪ D t) / analyticCapacity L) := by
    apply Real.log_nonneg
    have hLpos : 0 < analyticCapacity L := fL.analyticCapacity_eq.symm ▸ fL.norm_deriv_pos fL.mem
    rw [one_le_div hLpos]
    exact analyticCapacity_mono hLt.isCompact subset_union_left
  have hlogη : Real.log (analyticCapacity (L ∪ D t) / analyticCapacity L) / 2 ≤ η := by
    linarith only [hboundL, hηbound, show 2 * (t - s) / s = 2 * ((t - s) / s) by ring]
  have hinc := capacity_increment_le_of_small_green_values hK hL hKL (mul_pos ht₀ hr) bK bL he.le
    (fun θ ↦ hsinh _ ⟨div_nonneg (bK.value_nonneg θ) (by norm_num), hboundK θ⟩)
    (hsinh _ ⟨div_nonneg hlog₀ (by norm_num), hlogη⟩)
  have hdiff : 0 ≤ analyticCapacity (K ∪ D t) - analyticCapacity K :=
    sub_nonneg.mpr (analyticCapacity_mono hKt.isCompact subset_union_left)
  have heqK : K ∪ D t = C ∪ D t := by
    change (C ∪ D s) ∪ D t = C ∪ D t
    rw [union_assoc, union_eq_right.mpr hst]
  have heqL : L ∪ D t = (A ∪ C) ∪ D t := by
    change ((A ∪ C) ∪ D s) ∪ D t = (A ∪ C) ∪ D t
    rw [union_assoc, union_eq_right.mpr hst]
  have hfin := hinc.trans (mul_le_mul_of_nonneg_right he₁ hdiff)
  simpa only [show (closedBall (p + (t : ℂ) * (c - p)) (t * r)) = D t from rfl, heqK, heqL] using hfin

end HeTang
