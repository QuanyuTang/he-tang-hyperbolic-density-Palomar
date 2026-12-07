module

public import HeTang.Covering
public import HeTang.PlanarTopology
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section

namespace HeTang

open Bornology Filter Function Metric Set Topology

private theorem one_not_mem_unitDisk : (1 : ℂ) ∉ unitDisk := by
  simp [unitDisk, mem_ball, dist_zero_right]

/-- The normalized inequality follows from the common-disk case of the
analytic-capacity inequality and the derivative-extremal characterization.
The capacity inequality is an explicit premise. -/
theorem normalized_additive_of_commonDiskCapacity
    (hcapacity : ∀ K₁ K₂ : Set ℂ, IsCompact K₁ → IsConnected K₁ →
      IsCompact K₂ → IsConnected K₂ → closedBall (0 : ℂ) 1 ⊆ K₁ ∩ K₂ →
      analyticCapacity (K₁ ∪ K₂) + analyticCapacity (closedBall 0 1) ≤
        analyticCapacity K₁ + analyticCapacity K₂)
    (hextremal : ∀ G : Set ℂ, IsOpen G → IsConnected G → (0 : ℂ) ∈ G →
      G ⊆ unitDisk → (∀ w ∉ G, ¬ IsBounded (connectedComponentIn Gᶜ w)) →
      derivativeExtremal G 0 = hyperbolicDensity G 0)
    {G₁ G₂ : Set ℂ} (ho₁ : IsOpen G₁) (ho₂ : IsOpen G₂)
    (hc₁ : IsConnected G₁) (hc₂ : IsConnected G₂)
    (hz₁ : (0 : ℂ) ∈ G₁) (hz₂ : (0 : ℂ) ∈ G₂)
    (hs₁ : G₁ ⊆ unitDisk) (hs₂ : G₂ ⊆ unitDisk)
    (hu₁ : ∀ w ∉ G₁, ¬ IsBounded (connectedComponentIn G₁ᶜ w))
    (hu₂ : ∀ w ∉ G₂, ¬ IsBounded (connectedComponentIn G₂ᶜ w)) :
    hyperbolicDensity (connectedComponentIn (G₁ ∩ G₂) 0) 0 + 1 ≤
      hyperbolicDensity G₁ 0 + hyperbolicDensity G₂ 0 := by
  have hproper₁ : G₁ᶜ.Nonempty := ⟨1, fun h ↦ one_not_mem_unitDisk (hs₁ h)⟩
  have hproper₂ : G₂ᶜ.Nonempty := ⟨1, fun h ↦ one_not_mem_unitDisk (hs₂ h)⟩
  have hK₁ := isConnected_invertedComplement_of_unbounded hz₁ hproper₁ hu₁
  have hK₂ := isConnected_invertedComplement_of_unbounded hz₂ hproper₂ hu₂
  have hcommon : closedBall (0 : ℂ) 1 ⊆
      invertedComplement G₁ ∩ invertedComplement G₂ := by
    rw [← invertedComplement_unitDisk]
    exact subset_inter (invertedComplement_anti hs₁) (invertedComplement_anti hs₂)
  have h := hcapacity _ _ (isCompact_invertedComplement ho₁ hz₁) hK₁
    (isCompact_invertedComplement ho₂ hz₂) hK₂ hcommon
  have hcomp (G : Set ℂ) (hz : (0 : ℂ) ∈ G) (hG : IsConnected G) :
      connectedComponentIn G 0 = G :=
    Subset.antisymm (connectedComponentIn_subset G 0)
      (hG.isPreconnected.subset_connectedComponentIn hz Subset.rfl)
  have hproper : (G₁ ∩ G₂)ᶜ.Nonempty :=
    hproper₁.mono (compl_subset_compl.mpr inter_subset_left)
  have hUzero : (0 : ℂ) ∈ connectedComponentIn (G₁ ∩ G₂) 0 :=
    mem_connectedComponentIn ⟨hz₁, hz₂⟩
  rw [← invertedComplement_inter, analyticCapacity_invertedComplement (mem_inter hz₁ hz₂),
    analyticCapacity_invertedComplement hz₁, analyticCapacity_invertedComplement hz₂,
    analyticCapacity_closedUnitDisk, hcomp G₁ hz₁ hc₁, hcomp G₂ hz₂ hc₂,
    hextremal G₁ ho₁ hc₁ hz₁ hs₁ hu₁, hextremal G₂ ho₂ hc₂ hz₂ hs₂ hu₂,
    hextremal _ (ho₁.inter ho₂).connectedComponentIn
      (isConnected_connectedComponentIn_iff.mpr (mem_inter hz₁ hz₂)) hUzero
      ((connectedComponentIn_subset _ _).trans (inter_subset_left.trans hs₁))
      (unbounded_complement_component_inter ho₁ ho₂ hproper 0 hu₁ hu₂)] at h
  exact h

namespace PointedDiskCover

variable {H : Set ℂ} {z : ℂ} (p : PointedDiskCover H z)

include p in
/-- Over a simply connected domain a pointed inverse branch of the disk
covering computes the disk-valued extremal. -/
theorem derivativeExtremal_eq_of_simplyConnected (hH : IsOpen H)
    (hsc : SimplyConnectedSpace H) :
    derivativeExtremal H z = hyperbolicDensity H z := by
  obtain ⟨s, hs, hsmap, hsz, hsec⟩ :=
    p.exists_holomorphic_lift hH hsc p.mem_target differentiableOn_id (mapsTo_id H) rfl
  exact derivativeExtremal_eq_hyperbolicDensity hH p.mem_target hs p.differentiableOn
    hsmap p.mapsTo (fun _ hw ↦ hsec hw) hsz

private theorem isOpen_image_section {D : Set ℂ} {s : ℂ → ℂ}
    (hD : IsOpen D) (hs : DifferentiableOn ℂ s D) (hmap : MapsTo s D unitDisk)
    (hsec : LeftInvOn p.toFun s D) : IsOpen (s '' D) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  have hpn := isOpen_ball.mem_nhds (hmap hx)
  have hsd := (hs.analyticOnNhd hD x hx).hasStrictDerivAt
  have he : (p.toFun ∘ s) =ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem (hD.mem_nhds hx) fun y hy ↦ hsec hy
  have hid := (((p.differentiableOn.differentiableAt hpn).hasDerivAt.comp x
    hsd.hasDerivAt).congr_of_eventuallyEq he.symm).unique (hasDerivAt_id x)
  have hne : deriv s x ≠ 0 := by
    intro h
    simp [h] at hid
  rw [← hsd.map_nhds_eq hne, Filter.mem_map]
  exact Filter.mem_of_superset (hD.mem_nhds hx) fun y hy ↦ mem_image_of_mem _ hy

private theorem rightInvOn_image {D : Set ℂ} {s : ℂ → ℂ}
    (hsec : LeftInvOn p.toFun s D) : LeftInvOn s p.toFun (s '' D) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [hsec hx]

private theorem mapsTo_section_image {D : Set ℂ} {s : ℂ → ℂ}
    (hsec : LeftInvOn p.toFun s D) : MapsTo p.toFun (s '' D) D := by
  rintro _ ⟨x, hx, rfl⟩
  simpa [hsec hx] using hx

private theorem simplyConnectedSpace_image_section {D : Set ℂ} {s : ℂ → ℂ}
    (hsc : SimplyConnectedSpace D) (hs : ContinuousOn s D)
    (hmap : MapsTo s D unitDisk) (hsec : LeftInvOn p.toFun s D) :
    SimplyConnectedSpace (s '' D) := by
  have hpmap := p.mapsTo_section_image hsec
  have hsub : s '' D ⊆ unitDisk := image_subset_iff.mpr hmap
  let e : D ≃ₜ (s '' D) :=
    { toFun := fun x ↦ ⟨s x, mem_image_of_mem _ x.property⟩
      invFun := fun w ↦ ⟨p.toFun w, hpmap w.property⟩
      left_inv := fun x ↦ Subtype.ext (hsec x.property)
      right_inv := fun w ↦ Subtype.ext (p.rightInvOn_image hsec w.property)
      continuous_toFun := hs.domRestrict.subtype_mk _
      continuous_invFun := (p.differentiableOn.continuousOn.mono hsub).domRestrict.subtype_mk _ }
  exact e.toHomotopyEquiv.simplyConnectedSpace_iff.mp hsc

include p in
/-- Reduction to the disk by lifting both simply connected domains through
one pointed disk covering. The normalized inequality is an explicit premise. -/
theorem additive_of_normalized
    (hnormalized : ∀ G₁ G₂ : Set ℂ, IsOpen G₁ → IsOpen G₂ →
      SimplyConnectedSpace G₁ → SimplyConnectedSpace G₂ →
      G₁ ⊆ unitDisk → G₂ ⊆ unitDisk → (0 : ℂ) ∈ G₁ → (0 : ℂ) ∈ G₂ →
      hyperbolicDensity (connectedComponentIn (G₁ ∩ G₂) 0) 0 + 1 ≤
        hyperbolicDensity G₁ 0 + hyperbolicDensity G₂ 0)
    {D₁ D₂ : Set ℂ} (ho₁ : IsOpen D₁) (ho₂ : IsOpen D₂)
    (hsc₁ : SimplyConnectedSpace D₁) (hsc₂ : SimplyConnectedSpace D₂)
    (hsub₁ : D₁ ⊆ H) (hsub₂ : D₂ ⊆ H) (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂) :
    hyperbolicDensity (connectedComponentIn (D₁ ∩ D₂) z) z + hyperbolicDensity H z ≤
      hyperbolicDensity D₁ z + hyperbolicDensity D₂ z := by
  obtain ⟨s₁, hs₁, hsmap₁, hsz₁, hsec₁⟩ :=
    p.exists_holomorphic_lift ho₁ hsc₁ hz₁ differentiableOn_id hsub₁ rfl
  obtain ⟨s₂, hs₂, hsmap₂, hsz₂, hsec₂⟩ :=
    p.exists_holomorphic_lift ho₂ hsc₂ hz₂ differentiableOn_id hsub₂ rfl
  let U := connectedComponentIn (D₁ ∩ D₂) z
  have hUopen : IsOpen U := (ho₁.inter ho₂).connectedComponentIn
  have hzU : z ∈ U := mem_connectedComponentIn ⟨hz₁, hz₂⟩
  have hUD₁ : U ⊆ D₁ := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hUD₂ : U ⊆ D₂ := (connectedComponentIn_subset _ _).trans inter_subset_right
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp
    isPreconnected_connectedComponentIn
  let S₁ (w : U) : unitDisk := ⟨s₁ w, hsmap₁ (hUD₁ w.property)⟩
  let S₂ (w : U) : unitDisk := ⟨s₂ w, hsmap₂ (hUD₂ w.property)⟩
  have hS₁ : Continuous S₁ :=
    (hs₁.continuousOn.mono hUD₁).domRestrict.subtype_mk _
  have hS₂ : Continuous S₂ :=
    (hs₂.continuousOn.mono hUD₂).domRestrict.subtype_mk _
  have hpS : p.toSubtype ∘ S₁ = p.toSubtype ∘ S₂ := by
    funext w
    exact Subtype.ext ((hsec₁ (hUD₁ w.property)).trans (hsec₂ (hUD₂ w.property)).symm)
  have hpoint : S₁ ⟨z, hzU⟩ = S₂ ⟨z, hzU⟩ := Subtype.ext (hsz₁.trans hsz₂.symm)
  have hS := p.isCovering.eq_of_comp_eq hS₁ hS₂ hpS ⟨z, hzU⟩ hpoint
  have hAgree : EqOn s₁ s₂ U := fun w hw ↦ congrArg Subtype.val (congrFun hS ⟨w, hw⟩)
  let G₁ := s₁ '' D₁
  let G₂ := s₂ '' D₂
  let G := connectedComponentIn (G₁ ∩ G₂) 0
  have hoG₁ : IsOpen G₁ := p.isOpen_image_section ho₁ hs₁ hsmap₁ hsec₁
  have hoG₂ : IsOpen G₂ := p.isOpen_image_section ho₂ hs₂ hsmap₂ hsec₂
  have hoG : IsOpen G := (hoG₁.inter hoG₂).connectedComponentIn
  have hg₁ : G₁ ⊆ unitDisk := image_subset_iff.mpr hsmap₁
  have hg₂ : G₂ ⊆ unitDisk := image_subset_iff.mpr hsmap₂
  have hzG₁ : (0 : ℂ) ∈ G₁ := ⟨z, hz₁, hsz₁⟩
  have hzG₂ : (0 : ℂ) ∈ G₂ := ⟨z, hz₂, hsz₂⟩
  have hzG : (0 : ℂ) ∈ G := mem_connectedComponentIn ⟨hzG₁, hzG₂⟩
  have hGG₁ : G ⊆ G₁ := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hGG₂ : G ⊆ G₂ := (connectedComponentIn_subset _ _).trans inter_subset_right
  have hp₁ := p.mapsTo_section_image hsec₁
  have hp₂ := p.mapsTo_section_image hsec₂
  have hpG : MapsTo p.toFun G U := by
    have hsub : p.toFun '' G ⊆ D₁ ∩ D₂ := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨hp₁ (hGG₁ hw), hp₂ (hGG₂ hw)⟩
    exact image_subset_iff.mp
      ((isPreconnected_connectedComponentIn.image p.toFun
        (p.differentiableOn.continuousOn.mono (hGG₁.trans hg₁))).subset_connectedComponentIn
        ⟨0, hzG, p.map_zero⟩ hsub)
  have hsU : MapsTo s₁ U G := by
    have hsub : s₁ '' U ⊆ G₁ ∩ G₂ := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨mem_image_of_mem _ (hUD₁ hw), ⟨w, hUD₂ hw, (hAgree hw).symm⟩⟩
    exact image_subset_iff.mp
      ((isPreconnected_connectedComponentIn.image s₁
        (hs₁.continuousOn.mono hUD₁)).subset_connectedComponentIn ⟨z, hzU, hsz₁⟩ hsub)
  have h₁ := hyperbolicDensity_eq_mul_norm_deriv hoG₁ ho₁ hzG₁
    (p.differentiableOn.mono hg₁) hs₁ hp₁ (mapsTo_image _ _) (p.rightInvOn_image hsec₁)
  have h₂ := hyperbolicDensity_eq_mul_norm_deriv hoG₂ ho₂ hzG₂
    (p.differentiableOn.mono hg₂) hs₂ hp₂ (mapsTo_image _ _) (p.rightInvOn_image hsec₂)
  have hU := hyperbolicDensity_eq_mul_norm_deriv hoG hUopen hzG
    (p.differentiableOn.mono (hGG₁.trans hg₁)) (hs₁.mono hUD₁) hpG hsU
    ((p.rightInvOn_image hsec₁).mono hGG₁)
  have h := hnormalized G₁ G₂ hoG₁ hoG₂
    (p.simplyConnectedSpace_image_section hsc₁ hs₁.continuousOn hsmap₁ hsec₁)
    (p.simplyConnectedSpace_image_section hsc₂ hs₂.continuousOn hsmap₂ hsec₂)
    hg₁ hg₂ hzG₁ hzG₂
  change hyperbolicDensity G 0 + 1 ≤ hyperbolicDensity G₁ 0 + hyperbolicDensity G₂ 0 at h
  rw [hU, h₁, h₂, p.map_zero] at h
  have hambient : hyperbolicDensity H z * ‖deriv p.toFun 0‖ = 1 := by
    rw [p.hyperbolicDensity_eq, inv_mul_cancel₀ p.norm_deriv_pos.ne']
  refine le_of_mul_le_mul_right ?_ p.norm_deriv_pos
  simpa only [add_mul, hambient] using h

end PointedDiskCover

/-- Assembly of the manuscript's main implication from its three external
inputs beyond Schwarz's lemma and the covering lift theorem. -/
theorem ambient_additive_of_uniformization_complement_and_capacity
    (huniform : ∀ (G : Set ℂ) (w : ℂ), IsHyperbolicDomain G → w ∈ G →
      Nonempty (PointedDiskCover G w))
    (hcomplement : ∀ G : Set ℂ, IsOpen G → IsConnected G → G ≠ univ →
      (SimplyConnectedSpace G ↔ ∀ w ∉ G, ¬ IsBounded (connectedComponentIn Gᶜ w)))
    (hcapacity : ∀ K₁ K₂ : Set ℂ, IsCompact K₁ → IsConnected K₁ →
      IsCompact K₂ → IsConnected K₂ → closedBall (0 : ℂ) 1 ⊆ K₁ ∩ K₂ →
      analyticCapacity (K₁ ∪ K₂) + analyticCapacity (closedBall 0 1) ≤
        analyticCapacity K₁ + analyticCapacity K₂)
    {H D₁ D₂ : Set ℂ} {z : ℂ} (hH : IsHyperbolicDomain H)
    (ho₁ : IsOpen D₁) (ho₂ : IsOpen D₂)
    (hsc₁ : SimplyConnectedSpace D₁) (hsc₂ : SimplyConnectedSpace D₂)
    (hsub₁ : D₁ ⊆ H) (hsub₂ : D₂ ⊆ H) (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂) :
    hyperbolicDensity (connectedComponentIn (D₁ ∩ D₂) z) z + hyperbolicDensity H z ≤
      hyperbolicDensity D₁ z + hyperbolicDensity D₂ z := by
  have hproper {G : Set ℂ} (hs : G ⊆ unitDisk) : G ≠ univ := fun he ↦
    one_not_mem_unitDisk (hs (he.symm ▸ mem_univ (1 : ℂ)))
  have hhyper {G : Set ℂ} (ho : IsOpen G) (hc : IsConnected G) (hs : G ⊆ unitDisk) :
      IsHyperbolicDomain G := by
    have hm : (-1 : ℂ) ∉ unitDisk := by simp [unitDisk, mem_ball, dist_zero_right]
    exact ⟨ho, hc, 1, fun h ↦ one_not_mem_unitDisk (hs h), -1, fun h ↦ hm (hs h), by norm_num⟩
  have hextremal (G : Set ℂ) (ho : IsOpen G) (hc : IsConnected G) (hz : (0 : ℂ) ∈ G)
      (hs : G ⊆ unitDisk) (hu : ∀ w ∉ G, ¬ IsBounded (connectedComponentIn Gᶜ w)) :
      derivativeExtremal G 0 = hyperbolicDensity G 0 := by
    obtain ⟨p⟩ := huniform G 0 (hhyper ho hc hs) hz
    exact p.derivativeExtremal_eq_of_simplyConnected ho
      ((hcomplement G ho hc (hproper hs)).mpr hu)
  obtain ⟨p⟩ := huniform H z hH (hsub₁ hz₁)
  refine p.additive_of_normalized (fun G₁ G₂ hoG₁ hoG₂ hscG₁ hscG₂ hsG₁ hsG₂ hzG₁ hzG₂ ↦ ?_)
    ho₁ ho₂ hsc₁ hsc₂ hsub₁ hsub₂ hz₁ hz₂
  let : SimplyConnectedSpace G₁ := hscG₁
  let : SimplyConnectedSpace G₂ := hscG₂
  have hcG₁ : IsConnected G₁ := isConnected_iff_connectedSpace.mpr inferInstance
  have hcG₂ : IsConnected G₂ := isConnected_iff_connectedSpace.mpr inferInstance
  exact normalized_additive_of_commonDiskCapacity hcapacity hextremal
    hoG₁ hoG₂ hcG₁ hcG₂ hzG₁ hzG₂ hsG₁ hsG₂
    ((hcomplement G₁ hoG₁ hcG₁ (hproper hsG₁)).mp hscG₁)
    ((hcomplement G₂ hoG₂ hcG₂ (hproper hsG₂)).mp hscG₂)

end HeTang
