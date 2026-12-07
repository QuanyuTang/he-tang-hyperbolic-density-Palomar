module

public import HeTang.Covering
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Inverse

public section

namespace HeTang

open Filter Function Metric Set Topology

private theorem deriv_ne_zero_of_holomorphic_local_inverse
    {A B : Set ℂ} {x : ℂ} {f g : ℂ → ℂ}
    (hA : IsOpen A) (hB : IsOpen B) (hx : x ∈ A)
    (hf : DifferentiableOn ℂ f A) (hg : ContinuousOn g B)
    (hfmap : MapsTo f A B) (hgmap : MapsTo g B A)
    (hgf : LeftInvOn g f A) (hfg : LeftInvOn f g B) :
    deriv f x ≠ 0 := by
  have hxB : f x ∈ B := hfmap hx
  have han : AnalyticAt ℂ f x := hf.analyticOnNhd hA x hx
  have hcrit : ∀ᶠ w in 𝓝[≠] x, deriv f w ≠ 0 := by
    rcases han.deriv.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
        (hzero.and (hA.mem_nhds hx))
      have hsubset : ball x r ⊆ A := fun w hw ↦ (hball w hw).2
      have hpunctured : ball x r ∩ {x}ᶜ ∈ 𝓝[≠] x :=
        inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)) self_mem_nhdsWithin
      obtain ⟨w, hw, hwn⟩ := Filter.nonempty_of_mem hpunctured
      have hconst : f w = f x := by
        refine (convex_ball x r).is_const_of_fderivWithin_eq_zero (hf.mono hsubset) ?_ hw
          (mem_ball_self hr)
        intro v hv
        rw [fderivWithin_of_isOpen isOpen_ball hv]
        refine ContinuousLinearMap.ext_ring ?_
        rw [fderiv_apply_one_eq_deriv, (hball v hv).1]
        simp
      exact hwn (mem_singleton_iff.mpr (hgf.injOn (hsubset hw) hx hconst))
    · exact hne
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_nhdsWithin_iff.mp hcrit).and (hA.mem_nhds hx))
  let V := B ∩ g ⁻¹' ball x r
  have hVopen : IsOpen V := hg.isOpen_inter_preimage hB isOpen_ball
  have hxV : f x ∈ V := ⟨hxB, by rw [mem_preimage, hgf hx]; exact mem_ball_self hr⟩
  have hg₀ : ContinuousAt g (f x) := hg.continuousAt (hB.mem_nhds hxB)
  have hoff : DifferentiableOn ℂ g (V \ {f x}) := by
    rintro w ⟨⟨hwB, hwg⟩, hwne⟩
    have hne : g w ∈ ({x} : Set ℂ)ᶜ := by
      intro he
      exact hwne (mem_singleton_iff.mpr ((hfg hwB).symm.trans
        (congrArg f (mem_singleton_iff.mp he))))
    have hfd := (hf.differentiableAt (hA.mem_nhds (hgmap hwB))).hasDerivAt
    have hevent : ∀ᶠ y in 𝓝 w, f (g y) = y := by
      filter_upwards [hB.mem_nhds hwB] with y hy
      exact hfg hy
    exact (HasDerivAt.of_local_left_inverse (hg.continuousAt (hB.mem_nhds hwB))
      hfd ((hball (g w) hwg).1 hne) hevent).differentiableAt.differentiableWithinAt
  have hgd := ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (hVopen.mem_nhds hxV)).mp ⟨hoff, hg₀⟩).differentiableAt (hVopen.mem_nhds hxV)
  have heq : (g ∘ f) =ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem (hA.mem_nhds hx) fun _ hw ↦ hgf hw
  have hcomp := hgd.hasDerivAt.comp x (hf.differentiableAt (hA.mem_nhds hx)).hasDerivAt
  have hd := (hcomp.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_id x)
  intro hz
  simp [hz] at hd

/-- A complex-differentiable local homeomorphism on an open set has a
nonvanishing derivative there. Continuity of the local inverse removes
the possible isolated singularity at a critical value. -/
theorem deriv_ne_zero_of_isLocalHomeomorphOn {A : Set ℂ} {f : ℂ → ℂ} {x : ℂ}
    (hA : IsOpen A) (hx : x ∈ A) (hf : DifferentiableOn ℂ f A)
    (hloc : IsLocalHomeomorphOn f A) : deriv f x ≠ 0 := by
  obtain ⟨e, hxe, rfl⟩ := hloc x hx
  exact deriv_ne_zero_of_holomorphic_local_inverse
    (e.open_source.inter hA) (e.continuousOn_symm.isOpen_inter_preimage e.open_target hA)
    ⟨hxe, hx⟩ (hf.mono inter_subset_right) (e.continuousOn_symm.mono inter_subset_left)
    (fun w hw ↦ ⟨e.map_source hw.1, by rw [mem_preimage, e.left_inv hw.1]; exact hw.2⟩)
    (fun w hw ↦ ⟨e.map_target hw.1, hw.2⟩) (fun _ hw ↦ e.left_inv hw.1)
    (fun _ hw ↦ e.right_inv hw.1)

/-- A holomorphic topological covering of an open plane set supplies
the nonvanishing derivative required by a pointed holomorphic disk cover. -/
def PointedDiskCover.of_isCoveringMap {H : Set ℂ} {z : ℂ} (ho : IsOpen H) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f unitDisk) (hmap : MapsTo f unitDisk H) (hzero : f 0 = z)
    (hcov : IsCoveringMap (fun w : unitDisk ↦ (⟨f w, hmap w.property⟩ : H))) :
    PointedDiskCover H z where
  toFun := f
  differentiableOn := hf
  mapsTo := hmap
  map_zero := hzero
  isCovering := hcov
  deriv_ne_zero := by
    have hlocD : IsLocalHomeomorphOn (Subtype.val : unitDisk → ℂ) univ :=
      isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
    have hlocH : IsLocalHomeomorphOn (f ∘ (Subtype.val : unitDisk → ℂ)) univ :=
      (ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
        hcov.isLocalHomeomorph).isLocalHomeomorphOn
    have hloc : IsLocalHomeomorphOn f unitDisk := by
      have him : (Subtype.val : unitDisk → ℂ) '' univ = unitDisk := by
        ext w
        constructor
        · rintro ⟨⟨v, hv⟩, _, rfl⟩
          exact hv
        · intro hw
          exact ⟨⟨w, hw⟩, mem_univ _, rfl⟩
      rw [← him]
      exact hlocH.of_comp_right hlocD
    exact fun _ hx ↦ deriv_ne_zero_of_isLocalHomeomorphOn isOpen_ball hx hf hloc

end HeTang
