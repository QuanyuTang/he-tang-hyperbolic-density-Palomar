module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section

namespace HeTang

open Filter Metric Set Topology

/-- The open unit disk in the complex plane. -/
abbrev unitDisk : Set ℂ := ball 0 1

/-- A nonempty connected open subset of the plane omitting two distinct finite points. -/
def IsHyperbolicDomain (G : Set ℂ) : Prop :=
  IsOpen G ∧ IsConnected G ∧ Gᶜ.Nontrivial

/-- The norms of the derivatives at zero of holomorphic disks in `G` centered at `z`. -/
def diskDerivativeNorms (G : Set ℂ) (z : ℂ) : Set ℝ :=
  {r | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f unitDisk ∧
    MapsTo f unitDisk G ∧ f 0 = z ∧ r = ‖deriv f 0‖}

/-- The reciprocals of the positive derivative norms of the pointed holomorphic disks. -/
def inverseDiskDerivativeNorms (G : Set ℂ) (z : ℂ) : Set ℝ :=
  (fun r : ℝ ↦ r⁻¹) '' (diskDerivativeNorms G z ∩ Ioi 0)

/-- The infinitesimal Kobayashi density in the normalization
`hyperbolicDensity unitDisk 0 = 1`. On a hyperbolic plane domain this is
the Poincaré density obtained by pulling back along a holomorphic disk covering. -/
noncomputable def hyperbolicDensity (G : Set ℂ) (z : ℂ) : ℝ :=
  sInf (inverseDiskDerivativeNorms G z)

theorem zero_mem_unitDisk : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one

theorem inverseDiskDerivativeNorms_bddBelow (G : Set ℂ) (z : ℂ) :
    BddBelow (inverseDiskDerivativeNorms G z) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨r, ⟨_, hr⟩, rfl⟩
  exact inv_nonneg.mpr (le_of_lt hr)

theorem inverseDiskDerivativeNorms_nonempty {G : Set ℂ} {z : ℂ}
    (hG : IsOpen G) (hz : z ∈ G) : (inverseDiskDerivativeNorms G z).Nonempty := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG z hz
  let f (w : ℂ) := z + (r : ℂ) * w
  have hf (w : ℂ) : HasDerivAt f (r : ℂ) w := by
    simpa [f] using ((hasDerivAt_id w).const_mul (r : ℂ)).const_add z
  refine ⟨r⁻¹, r, ⟨⟨f, fun w _ ↦ (hf w).differentiableAt.differentiableWithinAt,
    ?_, by simp [f], ?_⟩, hr⟩, rfl⟩
  · intro w hw
    apply hball
    have hw' : ‖w‖ < 1 := by
      simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hw
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] using
      mul_lt_mul_of_pos_left hw' hr
  · rw [(hf 0).deriv, Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- A centered disk realizing the largest derivative norm determines the density. -/
theorem hyperbolicDensity_eq_inv_of_isGreatest {G : Set ℂ} {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hmax : IsGreatest (diskDerivativeNorms G z) r) :
    hyperbolicDensity G z = r⁻¹ := by
  have hmem : r⁻¹ ∈ inverseDiskDerivativeNorms G z := ⟨r, ⟨hmax.1, hr⟩, rfl⟩
  apply le_antisymm (csInf_le (inverseDiskDerivativeNorms_bddBelow G z) hmem)
  refine le_csInf ⟨_, hmem⟩ ?_
  rintro _ ⟨s, ⟨hs, hspos⟩, rfl⟩
  exact (inv_le_inv₀ hr hspos).mpr (hmax.2 hs)

theorem norm_deriv_le_one_of_disk_map {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f unitDisk) (hmap : MapsTo f unitDisk unitDisk)
    (hzero : f 0 = 0) : ‖deriv f 0‖ ≤ 1 := by
  apply Complex.norm_deriv_le_one_of_mapsTo_ball hf _ zero_lt_one
  rw [hzero]
  exact hmap.mono_right ball_subset_closedBall

@[simp] theorem hyperbolicDensity_unitDisk_zero : hyperbolicDensity unitDisk 0 = 1 := by
  rw [hyperbolicDensity_eq_inv_of_isGreatest zero_lt_one]
  · exact inv_one
  · refine ⟨⟨id, differentiableOn_id, mapsTo_id _, rfl, ?_⟩, ?_⟩
    · simp
    · rintro _ ⟨f, hf, hmap, hzero, rfl⟩
      exact norm_deriv_le_one_of_disk_map hf hmap hzero

/-- Enlarging the domain can only decrease the density at an interior point. -/
theorem hyperbolicDensity_mono {G H : Set ℂ} {z : ℂ} (hG : IsOpen G) (hz : z ∈ G)
    (hGH : G ⊆ H) : hyperbolicDensity H z ≤ hyperbolicDensity G z := by
  apply csInf_le_csInf (inverseDiskDerivativeNorms_bddBelow H z)
    (inverseDiskDerivativeNorms_nonempty hG hz)
  rintro _ ⟨r, ⟨⟨f, hf, hmap, hzero, hr⟩, hpos⟩, rfl⟩
  exact ⟨r, ⟨⟨f, hf, hmap.mono_right hGH, hzero, hr⟩, hpos⟩, rfl⟩

theorem hyperbolicDensity_nonneg (G : Set ℂ) (z : ℂ) :
    0 ≤ hyperbolicDensity G z := by
  apply Real.sInf_nonneg
  rintro _ ⟨r, ⟨_, hr⟩, rfl⟩
  exact inv_nonneg.mpr (le_of_lt hr)

/-- The derivative form of the contraction property of the disk extremal. -/
theorem hyperbolicDensity_mul_norm_deriv_le {G H : Set ℂ} {z : ℂ} {f : ℂ → ℂ}
    (hG : IsOpen G) (hz : z ∈ G) (hf : DifferentiableOn ℂ f G) (hmap : MapsTo f G H) :
    hyperbolicDensity H (f z) * ‖deriv f z‖ ≤ hyperbolicDensity G z := by
  by_cases hzero : deriv f z = 0
  · simpa [hzero] using hyperbolicDensity_nonneg G z
  have hfpos : 0 < ‖deriv f z‖ := norm_pos_iff.mpr hzero
  apply le_csInf (inverseDiskDerivativeNorms_nonempty hG hz)
  rintro _ ⟨r, ⟨⟨g, hg, hgmap, hgzero, rfl⟩, hgpos⟩, rfl⟩
  have hcomp : deriv (f ∘ g) 0 = deriv f z * deriv g 0 :=
    ((hf.differentiableAt (hG.mem_nhds (hgzero ▸ hz))).hasDerivAt.comp 0
      (hg.differentiableAt (isOpen_ball.mem_nhds zero_mem_unitDisk)).hasDerivAt
      |>.deriv).trans (by rw [hgzero])
  have hbound :
      hyperbolicDensity H (f z) ≤ (‖deriv f z‖ * ‖deriv g 0‖)⁻¹ := by
    apply csInf_le (inverseDiskDerivativeNorms_bddBelow H (f z))
    refine ⟨_, ⟨⟨f ∘ g, hf.comp hg hgmap, hmap.comp hgmap, ?_, ?_⟩,
      mul_pos hfpos hgpos⟩, rfl⟩
    · simp [Function.comp_apply, hgzero]
    · rw [hcomp, norm_mul]
  calc
    hyperbolicDensity H (f z) * ‖deriv f z‖
        ≤ (‖deriv f z‖ * ‖deriv g 0‖)⁻¹ * ‖deriv f z‖ :=
      mul_le_mul_of_nonneg_right hbound hfpos.le
    _ = ‖deriv g 0‖⁻¹ := by field_simp [hfpos.ne', hgpos.ne']

/-- Conformal covariance at an interior point for a pair of holomorphic inverses. -/
theorem hyperbolicDensity_eq_mul_norm_deriv {G H : Set ℂ} {z : ℂ} {f g : ℂ → ℂ}
    (hG : IsOpen G) (hH : IsOpen H) (hz : z ∈ G)
    (hf : DifferentiableOn ℂ f G) (hg : DifferentiableOn ℂ g H)
    (hfmap : MapsTo f G H) (hgmap : MapsTo g H G) (hgf : LeftInvOn g f G) :
    hyperbolicDensity G z = hyperbolicDensity H (f z) * ‖deriv f z‖ := by
  have hd : deriv g (f z) * deriv f z = 1 := by
    have hcomp := (hg.differentiableAt (hH.mem_nhds (hfmap hz))).hasDerivAt.comp z
      (hf.differentiableAt (hG.mem_nhds hz)).hasDerivAt
    have he : (g ∘ f) =ᶠ[𝓝 z] id :=
      Filter.eventuallyEq_of_mem (hG.mem_nhds hz) fun x hx ↦ hgf hx
    exact (hcomp.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id z)
  have hn : ‖deriv g (f z)‖ * ‖deriv f z‖ = 1 := by
    rw [← norm_mul, hd, norm_one]
  have hrev := hyperbolicDensity_mul_norm_deriv_le hH (hfmap hz) hg hgmap
  rw [hgf hz] at hrev
  apply le_antisymm _ (hyperbolicDensity_mul_norm_deriv_le hG hz hf hfmap)
  calc
    hyperbolicDensity G z = (hyperbolicDensity G z * ‖deriv g (f z)‖) * ‖deriv f z‖ := by
      rw [mul_assoc, hn, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hrev (norm_nonneg _)

/-- The additive inequality for nested domains, where the intersection component
is the smaller domain. -/
theorem hyperbolicDensity_add_le_of_subset {H D₁ D₂ : Set ℂ} {z : ℂ}
    (h₁ : IsConnected D₁) (h₂ : IsOpen D₂) (h₁₂ : D₁ ⊆ D₂) (h₂H : D₂ ⊆ H)
    (hz : z ∈ D₁) :
    hyperbolicDensity (connectedComponentIn (D₁ ∩ D₂) z) z + hyperbolicDensity H z ≤
      hyperbolicDensity D₁ z + hyperbolicDensity D₂ z := by
  have hc : connectedComponentIn D₁ z = D₁ :=
    Subset.antisymm (connectedComponentIn_subset D₁ z)
      (h₁.isPreconnected.subset_connectedComponentIn hz Subset.rfl)
  rw [inter_eq_left.mpr h₁₂, hc]
  exact add_le_add le_rfl (hyperbolicDensity_mono h₂ (h₁₂ hz) h₂H)

end HeTang
