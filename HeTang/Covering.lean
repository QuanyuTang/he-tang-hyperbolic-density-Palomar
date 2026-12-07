module

public import HeTang.Density
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Covering.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

namespace HeTang

open Filter Function Metric Set Topology

/-- An unramified holomorphic covering of a plane domain with zero over the
specified point. The covering property concerns the two open subtypes. -/
structure PointedDiskCover (H : Set ℂ) (z : ℂ) where
  toFun : ℂ → ℂ
  differentiableOn : DifferentiableOn ℂ toFun unitDisk
  mapsTo : MapsTo toFun unitDisk H
  map_zero : toFun 0 = z
  deriv_ne_zero : ∀ w ∈ unitDisk, deriv toFun w ≠ 0
  isCovering : IsCoveringMap (fun w : unitDisk ↦ (⟨toFun w, mapsTo w.property⟩ : H))

namespace PointedDiskCover

variable {H : Set ℂ} {z : ℂ} (p : PointedDiskCover H z)

/-- The covering map between subtypes. -/
def toSubtype (w : unitDisk) : H := ⟨p.toFun w, p.mapsTo w.property⟩

include p in
theorem mem_target : z ∈ H := p.map_zero ▸ p.mapsTo zero_mem_unitDisk

theorem norm_deriv_pos : 0 < ‖deriv p.toFun 0‖ :=
  norm_pos_iff.mpr (p.deriv_ne_zero 0 zero_mem_unitDisk)

private theorem differentiableOn_of_continuous_lift {A : Set ℂ} {f g : ℂ → ℂ}
    (hA : IsOpen A) (hf : DifferentiableOn ℂ f A) (hg : ContinuousOn g A)
    (hgmap : MapsTo g A unitDisk) (hfg : EqOn (p.toFun ∘ g) f A) :
    DifferentiableOn ℂ g A := by
  intro x hx
  have hA_nhds := hA.mem_nhds hx
  have hgc : ContinuousAt g x := hg.continuousAt hA_nhds
  have hpn := p.deriv_ne_zero (g x) (hgmap hx)
  have hp := (p.differentiableOn.analyticOnNhd isOpen_ball (g x) (hgmap hx)).hasStrictDerivAt
  have hfd := (hf.differentiableAt hA_nhds).hasDerivAt
  have hinv := (hp.to_localInverse hpn).hasDerivAt
  rw [show p.toFun (g x) = f x from hfg hx] at hinv
  have heq : (hp.localInverse _ _ _ hpn ∘ f) =ᶠ[𝓝 x] g := by
    filter_upwards [hgc.tendsto.eventually (hp.eventually_left_inverse hpn), hA_nhds]
      with y hy hyA
    change hp.localInverse _ _ _ hpn (f y) = g y
    rw [← show p.toFun (g y) = f y from hfg hyA]
    exact hy
  exact ((hinv.comp x hfd).congr_of_eventuallyEq heq.symm).differentiableAt.differentiableWithinAt

/-- Holomorphic maps from simply connected open sets lift holomorphically through
the covering. The lift is fixed by the specified base point over `z`. -/
theorem exists_holomorphic_lift {A : Set ℂ} {a : ℂ} {f : ℂ → ℂ}
    (hA : IsOpen A) (hsc : SimplyConnectedSpace A) (ha : a ∈ A)
    (hf : DifferentiableOn ℂ f A) (hfmap : MapsTo f A H) (hfa : f a = z) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g A ∧ MapsTo g A unitDisk ∧ g a = 0 ∧
      EqOn (p.toFun ∘ g) f A := by
  classical
  let : SimplyConnectedSpace A := hsc
  let : LocallyPathConnectedSpace A := hA.locallyPathConnectedSpace
  let base : unitDisk := ⟨0, zero_mem_unitDisk⟩
  let sourcePoint : A := ⟨a, ha⟩
  let F : C(A, H) :=
    ⟨fun x ↦ ⟨f x, hfmap x.property⟩,
      hf.continuousOn.domRestrict.subtype_mk (fun x ↦ hfmap x.property)⟩
  have hbase : p.toSubtype base = F sourcePoint := by
    apply Subtype.ext
    exact p.map_zero.trans hfa.symm
  obtain ⟨G, ⟨hGa, hlift⟩, _⟩ :=
    p.isCovering.existsUnique_continuousMap_lifts F sourcePoint base hbase
  let g (x : ℂ) : ℂ := if hx : x ∈ A then (G ⟨x, hx⟩ : ℂ) else 0
  have hgmap : MapsTo g A unitDisk := fun x hx ↦ by
    simpa only [g, dite_eq_left hx] using (G ⟨x, hx⟩).property
  have hfg : EqOn (p.toFun ∘ g) f A := fun x hx ↦ by
    have he : p.toFun (G ⟨x, hx⟩ : ℂ) = f x :=
      congrArg Subtype.val (congrFun hlift ⟨x, hx⟩)
    simpa only [Function.comp_apply, g, dite_eq_left hx] using he
  have hgc : ContinuousOn g A := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp G.continuous).congr fun x ↦ ?_
    simp only [Function.comp_apply, Set.domRestrict_apply, g, dite_eq_left x.property]
  exact ⟨g, p.differentiableOn_of_continuous_lift hA hf hgc hgmap hfg,
    hgmap, by simpa only [g, dite_eq_left ha] using congrArg Subtype.val hGa, hfg⟩

/-- The disk extremal agrees with the covering definition of Poincaré density. -/
theorem hyperbolicDensity_eq : hyperbolicDensity H z = ‖deriv p.toFun 0‖⁻¹ := by
  apply hyperbolicDensity_eq_inv_of_isGreatest p.norm_deriv_pos
  refine ⟨⟨p.toFun, p.differentiableOn, p.mapsTo, p.map_zero, rfl⟩, ?_⟩
  rintro _ ⟨f, hf, hfmap, hfz, rfl⟩
  let : ContractibleSpace unitDisk := Metric.contractibleSpace_ball zero_lt_one
  obtain ⟨g, hg, hgmap, hgzero, hlift⟩ :=
    p.exists_holomorphic_lift isOpen_ball inferInstance zero_mem_unitDisk hf hfmap hfz
  have hp0 := p.differentiableOn.differentiableAt
    (isOpen_ball.mem_nhds (hgzero ▸ zero_mem_unitDisk))
  have hg0 := hg.differentiableAt (isOpen_ball.mem_nhds zero_mem_unitDisk)
  have heq : (p.toFun ∘ g) =ᶠ[𝓝 0] f :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds zero_mem_unitDisk) hlift
  have hd := ((hp0.hasDerivAt.comp 0 hg0.hasDerivAt).congr_of_eventuallyEq heq.symm).deriv
  rw [hd, hgzero, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_deriv_le_one_of_disk_map hg hgmap hgzero)

include p in
theorem hyperbolicDensity_pos : 0 < hyperbolicDensity H z := by
  rw [p.hyperbolicDensity_eq]
  exact inv_pos.mpr p.norm_deriv_pos

end PointedDiskCover
end HeTang
