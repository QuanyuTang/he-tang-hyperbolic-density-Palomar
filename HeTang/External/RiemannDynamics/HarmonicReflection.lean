/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/

-- From RiemannDynamics b3fa37cc0f18a23ea66b654ea3f73eb472129010.
-- The local port uses the HeTang.RiemannDynamics namespace.

module

public import HeTang.External.RiemannDynamics.PoissonDirichlet
public import HeTang.External.RiemannDynamics.SubharmonicMaximum

@[expose] public section


open MeasureTheory Set Filter Metric Topology Complex
open scoped Real Topology Laplacian

namespace HeTang.RiemannDynamics

noncomputable section

/- The following two lemmas come from GrotzschPotential.lean in the same
   RiemannDynamics revision. -/

/-- The Laplacian is invariant under precomposition with a real-linear
isometry of the complex plane. -/
theorem laplacian_comp_linearIsometryEquiv (σ : ℂ ≃ₗᵢ[ℝ] ℂ) (f : ℂ → ℝ) (x : ℂ) :
    Δ (f ∘ σ) x = Δ f (σ x) := by
  have hcomp : ∀ v : ℂ, iteratedFDeriv ℝ 2 (f ∘ σ) x ![v, v]
      = iteratedFDeriv ℝ 2 f (σ x) ![σ v, σ v] := by
    intro v
    have h := σ.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
      (Set.mem_univ (σ.toContinuousLinearEquiv x)) 2
    rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
    have hfun : (f ∘ σ.toContinuousLinearEquiv) = f ∘ σ := by
      funext z
      simp [LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [hfun] at h
    have happ := congrArg (fun T => T ![v, v]) h
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at happ
    rw [happ]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hL : Δ f (σ x) = ∑ i, iteratedFDeriv ℝ 2 f (σ x)
      ![(Complex.orthonormalBasisOneI.map σ) i, (Complex.orthonormalBasisOneI.map σ) i] := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (Complex.orthonormalBasisOneI.map σ)]
  have hLc : Δ (f ∘ σ) x = iteratedFDeriv ℝ 2 (f ∘ σ) x ![1, 1]
      + iteratedFDeriv ℝ 2 (f ∘ σ) x ![Complex.I, Complex.I] := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane (f ∘ σ)]
  rw [hLc, hL, Fin.sum_univ_two]
  simp only [OrthonormalBasis.map_apply, Complex.coe_orthonormalBasisOneI,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hcomp 1, hcomp Complex.I]

/-- A real-linear isometry preserves harmonicity under precomposition. -/
theorem harmonicAt_comp_linearIsometryEquiv {f : ℂ → ℝ} {x : ℂ} (σ : ℂ ≃ₗᵢ[ℝ] ℂ)
    (hf : InnerProductSpace.HarmonicAt f (σ x)) : InnerProductSpace.HarmonicAt (f ∘ σ) x := by
  refine ⟨hf.1.comp x (σ.contDiff.contDiffAt), ?_⟩
  have h0 : Δ f ∘ σ =ᶠ[𝓝 x] (0 : ℂ → ℝ) ∘ σ :=
    hf.2.comp_tendsto (σ.continuous.tendsto x)
  filter_upwards [h0] with y hy
  rw [laplacian_comp_linearIsometryEquiv σ f y]
  simpa using hy

/-! ### Odd reflection across the real axis: the Poisson integral of odd data -/

/-- The Poisson kernel about a conjugation-fixed centre is invariant under simultaneous
conjugation of the interior and boundary points. -/
theorem poissonKernel_conj {c : ℂ} (hc : (starRingEnd ℂ) c = c) (w z : ℂ) :
    poissonKernel c ((starRingEnd ℂ) w) ((starRingEnd ℂ) z) = poissonKernel c w z := by
  rw [poissonKernel_def, poissonKernel_def]
  have key : ∀ a : ℂ, ‖(starRingEnd ℂ) a - c‖ = ‖a - c‖ := by
    intro a
    calc ‖(starRingEnd ℂ) a - c‖ = ‖(starRingEnd ℂ) a - (starRingEnd ℂ) c‖ := by rw [hc]
      _ = ‖(starRingEnd ℂ) (a - c)‖ := by rw [map_sub]
      _ = ‖a - c‖ := RCLike.norm_conj _
  have h3 : ‖(starRingEnd ℂ) z - c - ((starRingEnd ℂ) w - c)‖ = ‖z - c - (w - c)‖ := by
    have hl : (starRingEnd ℂ) z - c - ((starRingEnd ℂ) w - c) = (starRingEnd ℂ) (z - w) := by
      rw [map_sub]
      ring
    have hr : z - c - (w - c) = z - w := by ring
    rw [hl, hr, RCLike.norm_conj]
  rw [key z, key w, h3]

/-- Conjugation reverses the angle of the circle parametrisation about a conjugation-fixed
centre. -/
theorem conj_circleMap {c : ℂ} (hc : (starRingEnd ℂ) c = c) (R θ : ℝ) :
    (starRingEnd ℂ) (circleMap c R θ) = circleMap c R (-θ) := by
  unfold circleMap
  rw [map_add, hc, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.conj_ofReal]
  have harg : (θ : ℂ) * -Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg]

/-- **The Poisson integral of odd boundary data is odd.** About a conjugation-fixed centre, if
the boundary data is odd under conjugation on the circle, so is the Poisson integral:
`P(z̄) = −P(z)`. -/
theorem poissonIntegral_conj_neg {g : ℂ → ℝ} {c : ℂ} (hc : (starRingEnd ℂ) c = c) {R : ℝ}
    (hR : 0 ≤ R) (hodd : ∀ z ∈ Metric.sphere c R, g ((starRingEnd ℂ) z) = -g z) (w : ℂ) :
    poissonIntegral g c R ((starRingEnd ℂ) w) = -poissonIntegral g c R w := by
  unfold poissonIntegral
  rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul, ← mul_neg]
  congr 1
  have hpt : ∀ θ : ℝ,
      poissonKernel c ((starRingEnd ℂ) w) (circleMap c R θ) * g (circleMap c R θ)
        = -(poissonKernel c w (circleMap c R (-θ)) * g (circleMap c R (-θ))) := by
    intro θ
    have hz := conj_circleMap hc R (-θ)
    rw [neg_neg] at hz
    rw [← hz, poissonKernel_conj hc, hodd _ (circleMap_mem_sphere c hR (-θ))]
    ring
  have hper : Function.Periodic
      (fun θ : ℝ => poissonKernel c w (circleMap c R θ) * g (circleMap c R θ)) (2 * π) :=
    (periodic_circleMap c R).comp fun z => poissonKernel c w z * g z
  calc ∫ θ in (0 : ℝ)..2 * π,
      poissonKernel c ((starRingEnd ℂ) w) (circleMap c R θ) * g (circleMap c R θ)
      = ∫ θ in (0 : ℝ)..2 * π,
          -(poissonKernel c w (circleMap c R (-θ)) * g (circleMap c R (-θ))) :=
        intervalIntegral.integral_congr fun θ _ => hpt θ
    _ = -∫ θ in (0 : ℝ)..2 * π,
          poissonKernel c w (circleMap c R (-θ)) * g (circleMap c R (-θ)) :=
        intervalIntegral.integral_neg
    _ = -∫ θ in (-(2 * π))..(-(0 : ℝ)),
          poissonKernel c w (circleMap c R θ) * g (circleMap c R θ) := by
        congr 1
        exact intervalIntegral.integral_comp_neg (a := 0) (b := 2 * π)
          (f := fun t : ℝ => poissonKernel c w (circleMap c R t) * g (circleMap c R t))
    _ = -∫ θ in (0 : ℝ)..2 * π,
          poissonKernel c w (circleMap c R θ) * g (circleMap c R θ) := by
        have hgl := hper.intervalIntegral_add_eq (-(2 * π)) 0
        have he1 : -(2 * π) + 2 * π = 0 := by ring
        have he2 : (0 : ℝ) + 2 * π = 2 * π := by ring
        rw [he1, he2] at hgl
        rw [neg_zero, hgl]

open Classical in
/-- The Dirichlet solution on a disk glued to its boundary data: the Poisson integral on the
open ball, the boundary data outside. -/
noncomputable def dirichletGlue (g : ℂ → ℝ) (c : ℂ) (R : ℝ) : ℂ → ℝ :=
  (Metric.ball c R).piecewise (poissonIntegral g c R) g

/-- On the open ball `ball c R`, the glued Dirichlet solution `dirichletGlue g c R` equals the
Poisson integral `poissonIntegral g c R` of the boundary data. -/
theorem dirichletGlue_eq_poisson {g : ℂ → ℝ} {c : ℂ} {R : ℝ} {z : ℂ}
    (hz : z ∈ Metric.ball c R) : dirichletGlue g c R z = poissonIntegral g c R z := by
  simp [dirichletGlue, Set.piecewise, hz]

/-- Off the open ball `ball c R` (on its boundary circle and its exterior), the glued Dirichlet
solution `dirichletGlue g c R` equals the boundary data `g`. -/
theorem dirichletGlue_eq_boundary {g : ℂ → ℝ} {c : ℂ} {R : ℝ} {z : ℂ}
    (hz : z ∉ Metric.ball c R) : dirichletGlue g c R z = g z := by
  simp [dirichletGlue, Set.piecewise, hz]

/-- Points of the sphere are not in the open ball. -/
theorem notMem_ball_of_mem_sphere {c z : ℂ} {R : ℝ} (hz : z ∈ Metric.sphere c R) :
    z ∉ Metric.ball c R := by
  intro hmem
  have h' : dist z c < R := Metric.mem_ball.mp hmem
  rw [Metric.mem_sphere.mp hz] at h'
  exact lt_irrefl R h'

/-- The glued Dirichlet solution is harmonic on the open ball. -/
theorem dirichletGlue_harmonicOnNhd (g : ℂ → ℝ) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hg : ContinuousOn g (Metric.sphere c R)) :
    InnerProductSpace.HarmonicOnNhd (dirichletGlue g c R) (Metric.ball c R) := by
  intro z hz
  have hP := poissonIntegral_harmonicOn g c hR hg z hz
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mp hP
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
  exact (dirichletGlue_eq_poisson hy).symm

/-- The glued Dirichlet solution is continuous on the closed ball: harmonicity gives interior
continuity, and the boundary limit of the Poisson integral matches the boundary data. -/
theorem dirichletGlue_continuousOn (g : ℂ → ℝ) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hg : ContinuousOn g (Metric.sphere c R)) :
    ContinuousOn (dirichletGlue g c R) (Metric.closedBall c R) := by
  intro z hz
  rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hz) with hlt | heq
  · have hzball : z ∈ Metric.ball c R := Metric.mem_ball.mpr hlt
    refine ContinuousAt.continuousWithinAt ?_
    have hP : ContinuousAt (poissonIntegral g c R) z :=
      (poissonIntegral_harmonicOn g c hR hg z hzball).1.continuousAt
    refine hP.congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hzball] with y hy
    exact (dirichletGlue_eq_poisson hy).symm
  · have hzs : z ∈ Metric.sphere c R := Metric.mem_sphere.mpr heq
    have h1 : ContinuousWithinAt (dirichletGlue g c R) (Metric.ball c R) z := by
      have hb := poissonIntegral_tendsto_boundary g c hR hg hzs
      have hgz : dirichletGlue g c R z = g z :=
        dirichletGlue_eq_boundary (notMem_ball_of_mem_sphere hzs)
      change Tendsto _ _ _
      rw [hgz]
      refine hb.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (dirichletGlue_eq_poisson hy).symm
    have h2 : ContinuousWithinAt (dirichletGlue g c R) (Metric.sphere c R) z := by
      refine (hg z hzs).congr ?_ ?_
      · intro y hy
        exact dirichletGlue_eq_boundary (notMem_ball_of_mem_sphere hy)
      · exact dirichletGlue_eq_boundary (notMem_ball_of_mem_sphere hzs)
    have hu := h1.union h2
    rwa [Metric.ball_union_sphere] at hu

/-- **Odd harmonic reflection across the real axis.** A function continuous on a closed disk
about a conjugation-fixed centre, harmonic off the real axis, vanishing on the real diameter,
and odd under conjugation is harmonic on the whole open disk: it agrees there with the Poisson
integral of its boundary values, by the maximum principle on the two half-disks and the odd
symmetry of the Poisson integral. -/
theorem harmonicOnNhd_of_odd_reflection {h : ℂ → ℝ} {c : ℂ} (hc : (starRingEnd ℂ) c = c)
    {R : ℝ} (hR : 0 < R)
    (hharm : InnerProductSpace.HarmonicOnNhd h {z | z ∈ Metric.ball c R ∧ z.im ≠ 0})
    (hcont : ContinuousOn h (Metric.closedBall c R))
    (hzero : ∀ z ∈ Metric.closedBall c R, z.im = 0 → h z = 0)
    (hodd : ∀ z ∈ Metric.closedBall c R, h ((starRingEnd ℂ) z) = -h z) :
    InnerProductSpace.HarmonicOnNhd h (Metric.ball c R) := by
  have hg : ContinuousOn h (Metric.sphere c R) := hcont.mono Metric.sphere_subset_closedBall
  have hPharm := dirichletGlue_harmonicOnNhd h c hR hg
  have hPcont := dirichletGlue_continuousOn h c hR hg
  -- oddness of the Poisson solution, hence its vanishing on the real diameter
  have hPodd : ∀ w ∈ Metric.ball c R,
      dirichletGlue h c R ((starRingEnd ℂ) w) = -dirichletGlue h c R w := by
    intro w hw
    have hwconj : (starRingEnd ℂ) w ∈ Metric.ball c R := by
      rw [Metric.mem_ball] at hw ⊢
      calc dist ((starRingEnd ℂ) w) c = dist ((starRingEnd ℂ) w) ((starRingEnd ℂ) c) := by
            rw [hc]
        _ = dist w c := by rw [dist_eq_norm, ← map_sub, RCLike.norm_conj, ← dist_eq_norm]
        _ < R := hw
    rw [dirichletGlue_eq_poisson hwconj, dirichletGlue_eq_poisson hw]
    exact poissonIntegral_conj_neg hc hR.le
      (fun z hz => hodd z (Metric.sphere_subset_closedBall hz)) w
  have hPzero : ∀ w ∈ Metric.ball c R, w.im = 0 → dirichletGlue h c R w = 0 := by
    intro w hw him
    have hwfix : (starRingEnd ℂ) w = w := Complex.conj_eq_iff_im.mpr him
    have hval := hPodd w hw
    rw [hwfix] at hval
    linarith
  -- maximum-principle comparison on a half-disk
  have key : ∀ S : Set ℂ, IsOpen S → (∀ z ∈ S, z.im ≠ 0) →
      (∀ z, z ∈ closure (Metric.ball c R ∩ S) → z ∉ Metric.ball c R ∩ S →
        z ∈ Metric.sphere c R ∨ z.im = 0) →
      ∀ w ∈ Metric.ball c R ∩ S, h w = dirichletGlue h c R w := by
    intro S hSopen hSim hfr w hw
    have hUopen : IsOpen (Metric.ball c R ∩ S) := Metric.isOpen_ball.inter hSopen
    have hUbdd : Bornology.IsBounded (Metric.ball c R ∩ S) :=
      Metric.isBounded_ball.subset Set.inter_subset_left
    have hclosU : closure (Metric.ball c R ∩ S) ⊆ Metric.closedBall c R :=
      closure_minimal (Set.inter_subset_left.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall
    have hdiff1 : InnerProductSpace.HarmonicOnNhd (fun z => h z - dirichletGlue h c R z)
        (Metric.ball c R ∩ S) := fun z hz =>
      (hharm z ⟨hz.1, hSim z hz.2⟩).sub (hPharm z hz.1)
    have hdiff2 : InnerProductSpace.HarmonicOnNhd (fun z => dirichletGlue h c R z - h z)
        (Metric.ball c R ∩ S) := fun z hz =>
      (hPharm z hz.1).sub (hharm z ⟨hz.1, hSim z hz.2⟩)
    have hfrbound : ∀ z ∈ frontier (Metric.ball c R ∩ S), h z - dirichletGlue h c R z = 0 := by
      intro z hz
      rw [hUopen.frontier_eq] at hz
      have hzcb : z ∈ Metric.closedBall c R := hclosU hz.1
      rcases hfr z hz.1 hz.2 with hs | him
      · rw [dirichletGlue_eq_boundary (notMem_ball_of_mem_sphere hs), sub_self]
      · rw [hzero z hzcb him]
        rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hzcb) with hlt | heq
        · rw [hPzero z (Metric.mem_ball.mpr hlt) him]
          ring
        · rw [dirichletGlue_eq_boundary
            (notMem_ball_of_mem_sphere (Metric.mem_sphere.mpr heq)), hzero z hzcb him]
          ring
    have hle1 := SubharmonicOn.le_of_frontier_le hUopen hUbdd
      (HarmonicOnNhd.subharmonicOn hdiff1)
      ((hcont.mono hclosU).sub (hPcont.mono hclosU))
      (fun z hz => le_of_eq (hfrbound z hz)) w hw
    have hfrbound2 : ∀ z ∈ frontier (Metric.ball c R ∩ S),
        dirichletGlue h c R z - h z ≤ 0 := by
      intro z hz
      have := hfrbound z hz
      linarith
    have hle2 := SubharmonicOn.le_of_frontier_le hUopen hUbdd
      (HarmonicOnNhd.subharmonicOn hdiff2)
      ((hPcont.mono hclosU).sub (hcont.mono hclosU))
      hfrbound2 w hw
    linarith
  -- frontier classification for the upper and lower half-disks
  have hfrUp : ∀ z, z ∈ closure (Metric.ball c R ∩ {z : ℂ | 0 < z.im}) →
      z ∉ Metric.ball c R ∩ {z : ℂ | 0 < z.im} → z ∈ Metric.sphere c R ∨ z.im = 0 := by
    intro z hzclos hznot
    have hzmem : z ∈ Metric.closedBall c R ∩ {z : ℂ | 0 ≤ z.im} := by
      refine closure_minimal (Set.inter_subset_inter Metric.ball_subset_closedBall
        fun y hy => le_of_lt hy) (Metric.isClosed_closedBall.inter
          (isClosed_le continuous_const Complex.continuous_im)) hzclos
    have him0 : (0 : ℝ) ≤ z.im := hzmem.2
    rcases eq_or_lt_of_le him0 with him | him
    · exact Or.inr him.symm
    · refine Or.inl (Metric.mem_sphere.mpr ?_)
      rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hzmem.1) with hlt | heq
      · exact absurd ⟨Metric.mem_ball.mpr hlt, him⟩ hznot
      · exact heq
  have hfrLow : ∀ z, z ∈ closure (Metric.ball c R ∩ {z : ℂ | z.im < 0}) →
      z ∉ Metric.ball c R ∩ {z : ℂ | z.im < 0} → z ∈ Metric.sphere c R ∨ z.im = 0 := by
    intro z hzclos hznot
    have hzmem : z ∈ Metric.closedBall c R ∩ {z : ℂ | z.im ≤ 0} := by
      refine closure_minimal (Set.inter_subset_inter Metric.ball_subset_closedBall
        fun y hy => le_of_lt hy) (Metric.isClosed_closedBall.inter
          (isClosed_le Complex.continuous_im continuous_const)) hzclos
    have him0 : z.im ≤ (0 : ℝ) := hzmem.2
    rcases eq_or_lt_of_le him0 with him | him
    · exact Or.inr him
    · refine Or.inl (Metric.mem_sphere.mpr ?_)
      rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hzmem.1) with hlt | heq
      · exact absurd ⟨Metric.mem_ball.mpr hlt, him⟩ hznot
      · exact heq
  -- equality with the Poisson solution on the whole disk
  have hball_eq : ∀ w ∈ Metric.ball c R, h w = dirichletGlue h c R w := by
    intro w hw
    rcases lt_trichotomy w.im 0 with hneg | him | hpos
    · exact key {z : ℂ | z.im < 0} (isOpen_lt Complex.continuous_im continuous_const)
        (fun z hz => ne_of_lt hz) hfrLow w ⟨hw, hneg⟩
    · rw [hzero w (Metric.ball_subset_closedBall hw) him, hPzero w hw him]
    · exact key {z : ℂ | 0 < z.im} (isOpen_lt continuous_const Complex.continuous_im)
        (fun z hz => ne_of_gt hz) hfrUp w ⟨hw, hpos⟩
  intro z hz
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mp (hPharm z hz)
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
  exact (hball_eq y hy).symm
/-- The **odd reflection across the real axis** of a real function: `v` on the closed upper
half-plane, minus `v` of the conjugate on the lower half-plane. -/
noncomputable def reflectReal (v : ℂ → ℝ) (z : ℂ) : ℝ :=
  if 0 ≤ z.im then v z else -v ((starRingEnd ℂ) z)

/-- The odd reflection agrees with `v` on the closed upper half-plane. -/
theorem reflectReal_of_im_nonneg {v : ℂ → ℝ} {z : ℂ} (hz : 0 ≤ z.im) :
    reflectReal v z = v z := by
  simp [reflectReal, hz]

/-- The odd reflection is odd under conjugation whenever `v` vanishes on the real axis. -/
theorem reflectReal_conj {v : ℂ → ℝ} (hv0 : ∀ z : ℂ, z.im = 0 → v z = 0) (z : ℂ) :
    reflectReal v ((starRingEnd ℂ) z) = -reflectReal v z := by
  simp only [reflectReal, Complex.conj_im, Complex.conj_conj]
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [if_pos (by linarith : 0 ≤ -z.im), if_neg (by linarith : ¬ 0 ≤ z.im), neg_neg]
  · rw [if_pos (by rw [h, neg_zero]), if_pos (le_of_eq h.symm)]
    have hz : (starRingEnd ℂ) z = z := Complex.conj_eq_iff_im.mpr h
    rw [hz, hv0 z h, neg_zero]
  · rw [if_neg (by linarith : ¬ 0 ≤ -z.im), if_pos (le_of_lt h)]

/-- The odd reflection vanishes on the real axis when `v` does. -/
theorem reflectReal_zero_of_im_zero {v : ℂ → ℝ} (hv0 : ∀ z : ℂ, z.im = 0 → v z = 0)
    {z : ℂ} (hz : z.im = 0) : reflectReal v z = 0 := by
  rw [reflectReal_of_im_nonneg (le_of_eq hz.symm), hv0 z hz]

end

end HeTang.RiemannDynamics
