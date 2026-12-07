module

public import HeTang.Reduction
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace HeTang

open Filter Function Metric Set Topology

/-- A biholomorphic coordinate on an open plane set sending its distinguished
point to the center of the unit disk. -/
structure CenteredDiskCoordinate (V : Set ℂ) (z : ℂ) where
  toFun : ℂ → ℂ
  invFun : ℂ → ℂ
  isOpen : IsOpen V
  mem : z ∈ V
  differentiableOn : DifferentiableOn ℂ toFun V
  inv_differentiableOn : DifferentiableOn ℂ invFun unitDisk
  mapsTo : MapsTo toFun V unitDisk
  inv_mapsTo : MapsTo invFun unitDisk V
  left_inv : LeftInvOn invFun toFun V
  right_inv : LeftInvOn toFun invFun unitDisk
  map_point : toFun z = 0

namespace CenteredDiskCoordinate

variable {V : Set ℂ} {z w : ℂ} (f : CenteredDiskCoordinate V z)

theorem inv_zero : f.invFun 0 = z := by
  rw [← f.map_point, f.left_inv f.mem]

theorem injOn : InjOn f.toFun V := f.left_inv.injOn

theorem inv_injOn : InjOn f.invFun unitDisk := f.right_inv.injOn

theorem norm_lt_one (hw : w ∈ V) : ‖f.toFun w‖ < 1 := by
  simpa only [unitDisk, mem_ball, dist_zero_right] using f.mapsTo hw

theorem apply_ne_zero (hw : w ∈ V) (hwz : w ≠ z) : f.toFun w ≠ 0 :=
  fun h ↦ hwz (f.injOn hw f.mem (h.trans f.map_point.symm))

theorem deriv_mul (hw : w ∈ V) : deriv f.invFun (f.toFun w) * deriv f.toFun w = 1 := by
  have hf := (f.differentiableOn.differentiableAt (f.isOpen.mem_nhds hw)).hasDerivAt
  have hp := (f.inv_differentiableOn.differentiableAt (isOpen_ball.mem_nhds (f.mapsTo hw))).hasDerivAt
  have he : f.invFun ∘ f.toFun =ᶠ[𝓝 w] id :=
    eventuallyEq_of_mem (f.isOpen.mem_nhds hw) fun _ hu ↦ f.left_inv hu
  exact ((hp.comp w hf).congr_of_eventuallyEq he.symm).deriv.symm.trans (deriv_id w)

theorem deriv_ne_zero (hw : w ∈ V) : deriv f.toFun w ≠ 0 := fun h ↦ by
  simpa [h] using f.deriv_mul hw

theorem norm_deriv_pos (hw : w ∈ V) : 0 < ‖deriv f.toFun w‖ :=
  norm_pos_iff.mpr (f.deriv_ne_zero hw)

theorem derivativeExtremal_eq : derivativeExtremal V z = ‖deriv f.toFun z‖ := by
  rw [derivativeExtremal_eq_hyperbolicDensity f.isOpen f.mem f.differentiableOn f.inv_differentiableOn
    f.mapsTo f.inv_mapsTo f.left_inv f.map_point,
    hyperbolicDensity_eq_mul_norm_deriv f.isOpen isOpen_ball f.mem f.differentiableOn
      f.inv_differentiableOn f.mapsTo f.inv_mapsTo f.left_inv,
    f.map_point, hyperbolicDensity_unitDisk_zero, one_mul]

end CenteredDiskCoordinate

namespace PointedDiskCover

/-- A pointed disk covering of a simply connected open set is a global
biholomorphic coordinate. -/
theorem nonempty_centeredDiskCoordinate {V : Set ℂ} {z : ℂ}
    (p : PointedDiskCover V z) (ho : IsOpen V) (hsc : SimplyConnectedSpace V) :
    Nonempty (CenteredDiskCoordinate V z) := by
  obtain ⟨s, hs, hsm, hs₀, hps⟩ := p.exists_holomorphic_lift ho hsc p.mem_target
    differentiableOn_id (mapsTo_id V) rfl
  have hsp : LeftInvOn s p.toFun unitDisk := by
    let s' (x : V) : unitDisk := ⟨s x, hsm x.property⟩
    have hcont : Continuous s' := hs.continuousOn.domRestrict.subtype_mk _
    have he : p.toSubtype ∘ (s' ∘ p.toSubtype) = p.toSubtype ∘ id := by
      funext x
      exact Subtype.ext (hps (p.mapsTo x.property))
    have hb : (s' ∘ p.toSubtype) ⟨0, zero_mem_unitDisk⟩ = id ⟨0, zero_mem_unitDisk⟩ :=
      Subtype.ext (by change s (p.toFun 0) = 0; rw [p.map_zero, hs₀])
    let : PreconnectedSpace unitDisk := isPreconnected_iff_preconnectedSpace.mp
      (convex_ball (0 : ℂ) 1).isPreconnected
    have h := p.isCovering.eq_of_comp_eq (hcont.comp p.isCovering.continuous) continuous_id he
      ⟨0, zero_mem_unitDisk⟩ hb
    intro w hw
    exact congrArg Subtype.val (congrFun h ⟨w, hw⟩)
  exact ⟨⟨s, p.toFun, ho, p.mem_target, hs, p.differentiableOn, hsm, p.mapsTo,
    fun _ hw ↦ hps hw, hsp, hs₀⟩⟩

end PointedDiskCover

/-- The component containing the image of infinity in the inverted exterior. -/
def invertedExterior (K : Set ℂ) : Set ℂ := connectedComponentIn (invertedComplement K) 0

theorem zero_mem_invertedExterior (K : Set ℂ) : (0 : ℂ) ∈ invertedExterior K :=
  mem_connectedComponentIn (zero_mem_invertedComplement K)

theorem isOpen_invertedExterior {K : Set ℂ} (hK : IsCompact K) : IsOpen (invertedExterior K) :=
  (isOpen_invertedComplement hK).connectedComponentIn

theorem isConnected_invertedExterior (K : Set ℂ) : IsConnected (invertedExterior K) :=
  isConnected_connectedComponentIn_iff.mpr (zero_mem_invertedComplement K)

theorem invertedExterior_anti : Antitone invertedExterior :=
  fun _ _ h ↦ connectedComponentIn_mono 0 (invertedComplement_anti h)

theorem invertedExterior_subset_unitDisk {K : Set ℂ} (hK : closedBall (0 : ℂ) 1 ⊆ K) :
    invertedExterior K ⊆ unitDisk := by
  have h := invertedExterior_anti hK
  rw [← invertedComplement_unitDisk] at h
  exact h.trans (by simpa only [invertedExterior, invertedComplement_invertedComplement zero_mem_unitDisk]
    using connectedComponentIn_subset unitDisk 0)

theorem CenteredDiskCoordinate.analyticCapacity_eq {K : Set ℂ}
    (f : CenteredDiskCoordinate (invertedExterior K) 0) :
    analyticCapacity K = ‖deriv f.toFun 0‖ := f.derivativeExtremal_eq

end HeTang
