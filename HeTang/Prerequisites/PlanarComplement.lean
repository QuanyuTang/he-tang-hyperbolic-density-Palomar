module

import RiemannDynamics.Uniformization.Perron.GreenSymmetry.Transport
public import RMT4.Main
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

open Bornology Metric RiemannDynamics Set Topology

namespace HeTangPrerequisites

/-- The complement criterion in finite coordinates, using the winding
and Riemann mapping results in RiemannDynamics and RMT4. -/
theorem planar_complement_criterion {G : Set ℂ}
    (ho : IsOpen G) (hc : IsConnected G) (hne : G ≠ univ) :
    SimplyConnectedSpace G ↔ ∀ w ∉ G, ¬ IsBounded (connectedComponentIn Gᶜ w) := by
  refine ⟨RiemannDynamics.unbounded_connectedComponentIn_compl_of_simplyConnectedSpace ho, ?_⟩
  intro hu
  obtain ⟨f, hdf, hinj, himage⟩ := RMT ho hc hne (has_primitives_of_unbounded_components ho hu)
  let D := ball (0 : ℂ) 1
  have hfmap : MapsTo f G D := image_subset_iff.mp himage.le
  let F : G → D := fun w ↦ ⟨f w, hfmap w.2⟩
  have hsurj : Function.Surjective F := by
    intro w
    obtain ⟨z, hz, he⟩ := himage.ge w.2
    exact ⟨⟨z, hz⟩, Subtype.ext he⟩
  have hfopen : ∀ S ⊆ G, IsOpen S → IsOpen (f '' S) := by
    rcases (hdf.analyticOnNhd ho).is_constant_or_isOpen hc.isPreconnected with ⟨c, h⟩ | h
    · exfalso
      have h₀ : (0 : ℂ) ∈ D := mem_ball_self zero_lt_one
      have h₁ : ((1 / 2 : ℝ) : ℂ) ∈ D := by
        change dist ((1 / 2 : ℝ) : ℂ) 0 < 1
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        norm_num
      obtain ⟨x, hx⟩ := hsurj ⟨0, h₀⟩
      obtain ⟨y, hy⟩ := hsurj ⟨(1 / 2 : ℝ), h₁⟩
      have heq : (0 : ℂ) = ((1 / 2 : ℝ) : ℂ) :=
        (congrArg Subtype.val hx).symm.trans ((h x x.2).trans
          ((h y y.2).symm.trans (congrArg Subtype.val hy)))
      norm_num at heq
    · exact h
  have hFopen : IsOpenMap F := by
    intro W hW
    have he : F '' W = (Subtype.val : D → ℂ) ⁻¹' (f '' (Subtype.val '' W)) := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, heq⟩
        exact ⟨x, hx, Subtype.ext heq⟩
    rw [he]
    exact (hfopen _ (by rintro _ ⟨w, _, rfl⟩; exact w.2)
      (ho.isOpenMap_subtype_val _ hW)).preimage continuous_subtype_val
  let E : G ≃ D := Equiv.ofBijective F
    ⟨fun x y h ↦ Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h)), hsurj⟩
  let e : G ≃ₜ D := E.toHomeomorphOfContinuousOpen
    (hdf.continuousOn.domRestrict.subtype_mk _) hFopen
  let : ContractibleSpace D := Metric.contractibleSpace_ball zero_lt_one
  exact e.toHomotopyEquiv.simplyConnectedSpace

end HeTangPrerequisites
