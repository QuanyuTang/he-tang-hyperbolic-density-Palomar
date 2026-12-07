module

public import HeTang.Density

@[expose] public section

namespace HeTang

open Bornology Metric Set Topology

/-- The derivative extremal for holomorphic functions into the unit disk
that vanish at the specified point. -/
noncomputable def derivativeExtremal (G : Set ℂ) (z : ℂ) : ℝ :=
  sSup {r | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f G ∧
    MapsTo f G unitDisk ∧ f z = 0 ∧ r = ‖deriv f z‖}

private theorem zero_mem_derivativeValues (G : Set ℂ) (z : ℂ) :
    (0 : ℝ) ∈ {r | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f G ∧
      MapsTo f G unitDisk ∧ f z = 0 ∧ r = ‖deriv f z‖} :=
  ⟨fun _ ↦ 0, differentiableOn_const 0, fun _ _ ↦ zero_mem_unitDisk, rfl, by simp⟩

private theorem derivativeValues_bddAbove {G : Set ℂ} {z : ℂ}
    (hG : IsOpen G) (hz : z ∈ G) : BddAbove
    {r | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f G ∧
      MapsTo f G unitDisk ∧ f z = 0 ∧ r = ‖deriv f z‖} := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG z hz
  refine ⟨1 / r, ?_⟩
  rintro _ ⟨f, hf, hmap, hzero, rfl⟩
  apply Complex.norm_deriv_le_div_of_mapsTo_ball (hf.mono hball) _ hr
  rw [hzero]
  exact (hmap.mono_left hball).mono_right ball_subset_closedBall

theorem derivativeExtremal_nonneg {G : Set ℂ} {z : ℂ} (hG : IsOpen G) (hz : z ∈ G) :
    0 ≤ derivativeExtremal G z :=
  le_csSup (derivativeValues_bddAbove hG hz) (zero_mem_derivativeValues G z)

theorem norm_deriv_le_derivativeExtremal {G : Set ℂ} {z : ℂ} {f : ℂ → ℂ}
    (hG : IsOpen G) (hz : z ∈ G) (hf : DifferentiableOn ℂ f G)
    (hmap : MapsTo f G unitDisk) (hzero : f z = 0) :
    ‖deriv f z‖ ≤ derivativeExtremal G z :=
  le_csSup (derivativeValues_bddAbove hG hz) ⟨f, hf, hmap, hzero, rfl⟩

theorem exists_lt_norm_deriv_of_lt_derivativeExtremal {G : Set ℂ} {z : ℂ} {a : ℝ}
    (hG : IsOpen G) (hz : z ∈ G) (ha : a < derivativeExtremal G z) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f G ∧ MapsTo f G unitDisk ∧
      f z = 0 ∧ a < ‖deriv f z‖ := by
  obtain ⟨_, ⟨f, hf, hmap, hzero, rfl⟩, hlt⟩ :=
    (lt_csSup_iff (derivativeValues_bddAbove hG hz) ⟨0, zero_mem_derivativeValues G z⟩).mp ha
  exact ⟨f, hf, hmap, hzero, hlt⟩

/-- Restricting the admissible functions reverses domain inclusion. -/
theorem derivativeExtremal_anti {G H : Set ℂ} {z : ℂ} (hG : IsOpen G)
    (hz : z ∈ G) (hsub : G ⊆ H) : derivativeExtremal H z ≤ derivativeExtremal G z := by
  apply csSup_le ⟨0, zero_mem_derivativeValues H z⟩
  rintro _ ⟨f, hf, hmap, hzero, rfl⟩
  exact norm_deriv_le_derivativeExtremal hG hz (hf.mono hsub) (hmap.mono_left hsub) hzero

/-- The disk-valued derivative extremal is bounded by the disk-source density. -/
theorem derivativeExtremal_le_hyperbolicDensity {G : Set ℂ} {z : ℂ}
    (hG : IsOpen G) (hz : z ∈ G) : derivativeExtremal G z ≤ hyperbolicDensity G z := by
  apply csSup_le
  · exact ⟨0, zero_mem_derivativeValues G z⟩
  · rintro _ ⟨f, hf, hfmap, hfz, rfl⟩
    simpa [hfz] using hyperbolicDensity_mul_norm_deriv_le hG hz hf hfmap

/-- The two derivative extremals agree at a point with a centered biholomorphic
coordinate onto the disk. -/
theorem derivativeExtremal_eq_hyperbolicDensity {G : Set ℂ} {z : ℂ} {f g : ℂ → ℂ}
    (hG : IsOpen G) (hz : z ∈ G) (hf : DifferentiableOn ℂ f G)
    (hg : DifferentiableOn ℂ g unitDisk) (hfmap : MapsTo f G unitDisk)
    (hgmap : MapsTo g unitDisk G) (hgf : LeftInvOn g f G) (hfz : f z = 0) :
    derivativeExtremal G z = hyperbolicDensity G z := by
  apply le_antisymm (derivativeExtremal_le_hyperbolicDensity hG hz)
  rw [hyperbolicDensity_eq_mul_norm_deriv hG isOpen_ball hz hf hg hfmap hgmap hgf,
    hfz, hyperbolicDensity_unitDisk_zero, one_mul]
  exact norm_deriv_le_derivativeExtremal hG hz hf hfmap hfz

/-- The finite points of the inverted spherical complement of a set
containing zero. The inserted zero is the image of the point at infinity. -/
def invertedComplement (G : Set ℂ) : Set ℂ :=
  insert 0 {w | w⁻¹ ∉ G}

theorem zero_mem_invertedComplement (G : Set ℂ) : (0 : ℂ) ∈ invertedComplement G :=
  mem_insert _ _

theorem invertedComplement_inter (G₁ G₂ : Set ℂ) :
    invertedComplement (G₁ ∩ G₂) = invertedComplement G₁ ∪ invertedComplement G₂ := by
  ext w
  simp only [invertedComplement, mem_insert_iff, mem_ofPred_eq, mem_inter_iff, mem_union,
    not_and_or]
  tauto

theorem invertedComplement_invertedComplement {G : Set ℂ} (hzero : 0 ∈ G) :
    invertedComplement (invertedComplement G) = G := by
  ext w
  by_cases hw : w = 0
  · simp [hw, hzero, invertedComplement]
  · simp [invertedComplement, hw]

theorem invertedComplement_anti : Antitone invertedComplement := by
  intro G H h w hw
  rcases (mem_insert_iff.mp hw) with rfl | hw
  · exact zero_mem_invertedComplement _
  · exact mem_insert_of_mem _ (fun hmem ↦ hw (h hmem))

theorem invertedComplement_unitDisk :
    invertedComplement unitDisk = closedBall (0 : ℂ) 1 := by
  ext w
  by_cases hw : w = 0
  · simp [hw, invertedComplement]
  · simp only [invertedComplement, mem_insert_iff, hw, false_or, mem_ofPred_eq, unitDisk,
      mem_ball, mem_closedBall, dist_zero_right, norm_inv, not_lt]
    exact one_le_inv₀ (norm_pos_iff.mpr hw)

theorem isOpen_invertedComplement {K : Set ℂ} (hK : IsCompact K) :
    IsOpen (invertedComplement K) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  have hsmall : ball (0 : ℂ) ((max R 0 + 1)⁻¹) ⊆ invertedComplement K := by
    intro z hz
    by_cases hz₀ : z = 0
    · exact hz₀ ▸ zero_mem_invertedComplement K
    · apply mem_insert_of_mem
      intro hzk
      have hz' : ‖z‖ < (max R 0 + 1)⁻¹ := by simpa [mem_ball, dist_zero_right] using hz
      have hlt : max R 0 + 1 < ‖z⁻¹‖ := by
        rw [norm_inv]
        have hpos : 0 < max R 0 + 1 := by positivity
        have hi := (inv_lt_inv₀ (inv_pos.mpr hpos) (norm_pos_iff.mpr hz₀)).mpr hz'
        simpa using hi
      have hle : R ≤ max R 0 + 1 := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
      exact (not_le_of_gt (hle.trans_lt hlt)) (hR _ hzk)
  rw [isOpen_iff_mem_nhds]
  intro z hz
  by_cases hz₀ : z = 0
  · subst z
    exact Filter.mem_of_superset (ball_mem_nhds 0 (inv_pos.mpr (by positivity))) hsmall
  · have hzK : z⁻¹ ∈ Kᶜ := (mem_insert_iff.mp hz).resolve_left hz₀
    exact Filter.mem_of_superset
      ((continuousAt_inv₀ hz₀).preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hzK))
      (fun _ hw ↦ mem_insert_of_mem _ hw)

theorem isCompact_invertedComplement {G : Set ℂ} (hG : IsOpen G) (hzero : 0 ∈ G) :
    IsCompact (invertedComplement G) := by
  have hinv : ContinuousOn (fun w : ℂ ↦ w⁻¹) ({0} : Set ℂ)ᶜ := continuousOn_inv₀
  have hopen : IsOpen (({0} : Set ℂ)ᶜ ∩ (fun w : ℂ ↦ w⁻¹) ⁻¹' G) :=
    hinv.isOpen_inter_preimage isClosed_singleton.isOpen_compl hG
  have hclosed : IsClosed (invertedComplement G) := by
    apply isOpen_compl_iff.mp
    convert hopen using 1
    ext w
    simp [invertedComplement, not_or]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG 0 hzero
  refine (isCompact_closedBall (0 : ℂ) r⁻¹).of_isClosed_subset hclosed ?_
  intro w hw
  rcases mem_insert_iff.mp hw with rfl | hw
  · exact mem_closedBall_self (inv_nonneg.mpr hr.le)
  · have hne : w ≠ 0 := by rintro rfl; exact hw (by simpa using hzero)
    have hge : r ≤ ‖w‖⁻¹ := by
      have hn : w⁻¹ ∉ ball (0 : ℂ) r := fun h ↦ hw (hball h)
      simpa only [mem_ball, dist_zero_right, norm_inv, not_lt] using hn
    rw [mem_closedBall, dist_zero_right]
    simpa using (inv_le_inv₀ (inv_pos.mpr (norm_pos_iff.mpr hne)) hr).mpr hge

/-- Analytic capacity in the inverted chart at infinity. For a compact set
containing zero the component in the definition is the image of the unbounded
exterior component under inversion. -/
noncomputable def analyticCapacity (K : Set ℂ) : ℝ :=
  derivativeExtremal (connectedComponentIn (invertedComplement K) 0) 0

theorem analyticCapacity_nonneg {K : Set ℂ} (hK : IsCompact K) : 0 ≤ analyticCapacity K :=
  derivativeExtremal_nonneg (isOpen_invertedComplement hK).connectedComponentIn
    (mem_connectedComponentIn (zero_mem_invertedComplement K))

theorem analyticCapacity_mono {K L : Set ℂ} (hL : IsCompact L) (hsub : K ⊆ L) :
    analyticCapacity K ≤ analyticCapacity L :=
  derivativeExtremal_anti (isOpen_invertedComplement hL).connectedComponentIn
    (mem_connectedComponentIn (zero_mem_invertedComplement L))
    (connectedComponentIn_mono 0 (invertedComplement_anti hsub))

theorem analyticCapacity_invertedComplement {G : Set ℂ} (hzero : 0 ∈ G) :
    analyticCapacity (invertedComplement G) = derivativeExtremal (connectedComponentIn G 0) 0 := by
  rw [analyticCapacity, invertedComplement_invertedComplement hzero]

@[simp] theorem analyticCapacity_closedUnitDisk : analyticCapacity (closedBall (0 : ℂ) 1) = 1 := by
  rw [← invertedComplement_unitDisk, analyticCapacity_invertedComplement zero_mem_unitDisk]
  have hcomponent : connectedComponentIn unitDisk 0 = unitDisk :=
    Subset.antisymm (connectedComponentIn_subset unitDisk 0)
      ((convex_ball (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn
        zero_mem_unitDisk Subset.rfl)
  rw [hcomponent, derivativeExtremal_eq_hyperbolicDensity isOpen_ball zero_mem_unitDisk
    differentiableOn_id differentiableOn_id (mapsTo_id _) (mapsTo_id _) (fun _ _ ↦ rfl) rfl,
    hyperbolicDensity_unitDisk_zero]

end HeTang
