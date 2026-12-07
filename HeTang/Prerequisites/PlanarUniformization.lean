module

public import RiemannDynamics.Uniformization.Trichotomy
public import HeTang.Prerequisites.PathProjection
public import HeTang.Prerequisites.PlanarPicard
public import RiemannDynamics.Hyperbolic.DiskModel.MobiusDisk
public import HeTang.CountablePaths

@[expose] public section

open Bornology Function Metric OnePoint RiemannDynamics Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace HeTangPrerequisites

/-- The universal path cover of a hyperbolic plane domain has the disk
complex structure once its second-countability instance is supplied. -/
theorem disk_uniformization_of_secondCountable_pathCover
    (H : Opens ℂ) (hH : IsConnected (H : Set ℂ)) (z : H)
    (a b : ℂ) (ha : a ∉ (H : Set ℂ)) (hb : b ∉ (H : Set ℂ)) (hab : a ≠ b)
    (hcount : SecondCountableTopology (PathCover z)) :
    Nonempty (PathCover z ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ↥unitDiscOpens) := by
  letI : ConnectedSpace H := isConnected_iff_connectedSpace.mp hH
  letI : LocallyPathConnectedSpace H := H.isOpen.locallyPathConnectedSpace
  letI : PathConnectedSpace H := PathConnectedSpace.of_locallyPathConnectedSpace
  letI : SimplyConnectedSpace (PathCover z) := simplyConnectedSpace_pathCover z
  letI : T2Space (PathCover z) := t2space_pathCover z
  letI := hcount
  have hsurj : Surjective (pathCoverProj z) := fun y ↦
    ⟨⟨y, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z y)⟩, rfl⟩
  rcases uniformization_trichotomy (PathCover z) with hdisk | hplane | hsphere
  · exact hdisk
  · obtain ⟨e⟩ := hplane
    let f : ℂ → ℂ := Subtype.val ∘ pathCoverProj z ∘ e.symm
    have hsm : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f :=
      contMDiff_subtype_val.comp ((contMDiff_pathCoverProj z).comp e.symm.contMDiff)
    have hdf : Differentiable ℂ f := hsm.contDiff.differentiable (by simp)
    have hmer : SphereHolomorphicOn (fun w : ℂ ↦ (f w : ℂ̂)) univ := by
      simpa using sphereHolomorphicOn_gl_smul_coe hdf.differentiableOn isOpen_univ
        (1 : GL (Fin 2) ℂ)
    obtain ⟨c, hc⟩ := eq_const_of_sphereHolomorphicOn_univ_omits hmer
      (a := (a : ℂ̂)) (b := (b : ℂ̂)) (c := (∞ : ℂ̂))
      (fun h ↦ hab (OnePoint.coe_eq_coe.mp h)) (by simp) (by simp)
      (fun w ↦ ⟨fun h ↦ ha (OnePoint.coe_eq_coe.mp h ▸ (pathCoverProj z (e.symm w)).2),
        fun h ↦ hb (OnePoint.coe_eq_coe.mp h ▸ (pathCoverProj z (e.symm w)).2), by simp⟩)
    have hnear : (H : Set ℂ) ∩ {(z : ℂ)}ᶜ ∈ 𝓝[≠] (z : ℂ) :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (H.isOpen.mem_nhds z.2))
        self_mem_nhdsWithin
    obtain ⟨y, hy, hyz⟩ := Filter.nonempty_of_mem hnear
    obtain ⟨u, hu⟩ := hsurj ⟨y, hy⟩
    have h1 : f (e u) = y := by simp [f, hu]
    have h2 : f (e (pathCoverBase z)) = (z : ℂ) := by simp [f, pathCoverBase, pathCoverProj]
    have heq := OnePoint.coe_eq_coe.mp ((congrFun hc (e u)).trans
      (congrFun hc (e (pathCoverBase z))).symm)
    exact (hyz (by rw [← h1, ← h2]; exact heq)).elim
  · obtain ⟨e⟩ := hsphere
    letI : CompactSpace (PathCover z) := e.toHomeomorph.symm.compactSpace
    have hrange : range (Subtype.val ∘ pathCoverProj z) = (H : Set ℂ) := by
      rw [range_comp, hsurj.range_eq, image_univ, Subtype.range_coe_subtype]
      rfl
    have hcompact : IsCompact (H : Set ℂ) := hrange ▸
      isCompact_range (continuous_subtype_val.comp (pathCoverProj_isCoveringMap z).continuous)
    have hall : (H : Set ℂ) = univ :=
      (show IsClopen (H : Set ℂ) from ⟨hcompact.isClosed, H.isOpen⟩).eq_univ ⟨z, z.2⟩
    exact (ha (hall.symm ▸ mem_univ a)).elim

/-- Center the disk uniformization over the specified base point. -/
theorem exists_pointed_disk_cover_of_secondCountable_pathCover
    (H : Opens ℂ) (hH : IsConnected (H : Set ℂ)) (z : H)
    (a b : ℂ) (ha : a ∉ (H : Set ℂ)) (hb : b ∉ (H : Set ℂ)) (hab : a ≠ b)
    (hcount : SecondCountableTopology (PathCover z)) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧
      ∃ hmap : MapsTo f (ball 0 1) (H : Set ℂ), f 0 = (z : ℂ) ∧
        IsCoveringMap (fun w : ball (0 : ℂ) 1 ↦ (⟨f w, hmap w.2⟩ : H)) := by
  classical
  obtain ⟨e⟩ := disk_uniformization_of_secondCountable_pathCover H hH z a b ha hb hab hcount
  let P : ↥unitDiscOpens → H := pathCoverProj z ∘ e.symm
  have hPsm : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω P :=
    (contMDiff_pathCoverProj z).comp e.symm.contMDiff
  let f₀ (w : ℂ) : ℂ :=
    if hw : w ∈ ball (0 : ℂ) 1 then (P ⟨w, hw⟩ : ℂ) else 0
  have hf₀ (w : ↥unitDiscOpens) : f₀ w = (P w : ℂ) := by
    have hw : (w : ℂ) ∈ ball (0 : ℂ) 1 := w.2
    exact dif_pos hw
  have hdf₀ : DifferentiableOn ℂ f₀ (ball 0 1) := by
    intro w hw
    have hs := (contMDiff_subtype_val.comp hPsm).contMDiffAt (x := (⟨w, hw⟩ : ↥unitDiscOpens))
    have hs' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun v : ↥unitDiscOpens ↦ f₀ v) ⟨w, hw⟩ :=
      hs.congr_of_eventuallyEq (Filter.Eventually.of_forall hf₀)
    have hd : DifferentiableAt ℂ f₀ w := (contMDiffAt_subtype_iff.mp hs').contDiffAt.differentiableAt (by simp)
    exact hd.differentiableWithinAt
  let c : ↥unitDiscOpens := e (pathCoverBase z)
  have hc : (c : ℂ) ∈ ball (0 : ℂ) 1 := c.2
  have hnc : -(c : ℂ) ∈ ball (0 : ℂ) 1 := by simpa [mem_ball, dist_zero_right] using hc
  let Q : ↥unitDiscOpens ≃ₜ ↥unitDiscOpens :=
    { toFun := fun u ↦ ⟨mobiusDisk (-(c : ℂ)) u, mobiusDisk_mapsTo u.2 hnc⟩
      invFun := fun u ↦ ⟨mobiusDisk c u, mobiusDisk_mapsTo u.2 hc⟩
      left_inv := fun u ↦ Subtype.ext (by simpa using mobiusDisk_neg_mobiusDisk u.2 hnc)
      right_inv := fun u ↦ Subtype.ext (mobiusDisk_neg_mobiusDisk u.2 hc)
      continuous_toFun := (mobiusDisk_differentiableOn hnc).continuousOn.domRestrict.subtype_mk _
      continuous_invFun := (mobiusDisk_differentiableOn hc).continuousOn.domRestrict.subtype_mk _ }
  let f : ℂ → ℂ := f₀ ∘ mobiusDisk (-(c : ℂ))
  have hfQ (w : ↥unitDiscOpens) : f w = (P (Q w) : ℂ) := hf₀ (Q w)
  have hmap : MapsTo f (ball (0 : ℂ) 1) (H : Set ℂ) := fun w hw ↦
    hfQ ⟨w, hw⟩ ▸ (P (Q ⟨w, hw⟩)).2
  refine ⟨f, hdf₀.comp (mobiusDisk_differentiableOn hnc) (fun _ hw ↦ mobiusDisk_mapsTo hw hnc),
    hmap, ?_, ?_⟩
  · change f₀ (mobiusDisk (-(c : ℂ)) 0) = (z : ℂ)
    rw [mobiusDisk_neg_apply_zero, hf₀]
    change (pathCoverProj (M := H) z (e.symm (e (pathCoverBase z))) : ℂ) = (z : ℂ)
    rw [e.symm_apply_apply]
    rfl
  · have heq : (fun w : ball (0 : ℂ) 1 ↦ (⟨f w, hmap w.2⟩ : H)) =
        (fun w : ball (0 : ℂ) 1 ↦ P (Q w)) := funext fun w ↦ Subtype.ext (hfQ w)
    rw [heq]
    exact (pathCoverProj_isCoveringMap z).comp_homeomorph (Q.trans e.symm.toHomeomorph)

/-- The fiber over a point is indexed by the path classes with that endpoint. -/
theorem secondCountable_pathCover_plane (H : Opens ℂ) (z : H) :
    SecondCountableTopology (PathCover z) := by
  refine HeTang.secondCountableTopology_of_isCoveringMap (pathCoverProj_isCoveringMap z) fun y ↦ ?_
  letI := HeTang.countable_path_homotopy_quotient H.isOpen z y
  let g : Path.Homotopic.Quotient z y → ↥(pathCoverProj z ⁻¹' {y}) :=
    fun q ↦ ⟨⟨y, q⟩, rfl⟩
  have hsurj : Surjective g := by
    rintro ⟨⟨w, q⟩, hw⟩
    change w = y at hw
    subst w
    exact ⟨q, rfl⟩
  exact hsurj.countable

theorem exists_pointed_disk_cover (H : Opens ℂ) (hH : IsConnected (H : Set ℂ)) (z : H)
    (a b : ℂ) (ha : a ∉ (H : Set ℂ)) (hb : b ∉ (H : Set ℂ)) (hab : a ≠ b) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧
      ∃ hmap : MapsTo f (ball 0 1) (H : Set ℂ), f 0 = (z : ℂ) ∧
        IsCoveringMap (fun w : ball (0 : ℂ) 1 ↦ (⟨f w, hmap w.2⟩ : H)) :=
  exists_pointed_disk_cover_of_secondCountable_pathCover H hH z a b ha hb hab
    (secondCountable_pathCover_plane H z)

end HeTangPrerequisites
