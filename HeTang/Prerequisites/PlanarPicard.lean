/- Picard's theorem proof by Will (Ziang) Li, RiemannDynamics commit
   b3fa37cc0f18a23ea66b654ea3f73eb472129010. Apache-2.0. -/
module

public import RiemannDynamics.NormalFamilies.StrongMontel.SphereMontel

@[expose] public section

open OnePoint Filter Topology Metric Function RiemannDynamics

namespace HeTangPrerequisites

private theorem sphereHolomorphicOn_comp_affine {F : ℂ → ℂ̂} {U : Set ℂ}
    (hF : SphereHolomorphicOn F U) (a ρ : ℂ) :
    SphereHolomorphicOn (fun w => F (a + ρ * w)) ((fun w => a + ρ * w) ⁻¹' U) := by
  intro z hz
  obtain ⟨V, hVo, hzV, hVU, hd⟩ := hF (a + ρ * z) (Set.mem_preimage.mp hz)
  have hAc : Continuous (fun w : ℂ => a + ρ * w) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hAd : DifferentiableOn ℂ (fun w : ℂ => a + ρ * w) ((fun w : ℂ => a + ρ * w) ⁻¹' V) :=
    ((differentiable_id.const_mul ρ).const_add a).differentiableOn
  refine ⟨(fun w : ℂ => a + ρ * w) ⁻¹' V, hVo.preimage hAc, Set.mem_preimage.mpr hzV, Set.preimage_mono hVU, ?_⟩
  rcases hd with ⟨hne, hdf⟩ | ⟨hne, hdf⟩
  · exact Or.inl ⟨fun w hw => hne _ (Set.mem_preimage.mp hw), hdf.comp hAd fun w hw => Set.mem_preimage.mp hw⟩
  · exact Or.inr ⟨fun w hw => hne _ (Set.mem_preimage.mp hw), hdf.comp hAd fun w hw => Set.mem_preimage.mp hw⟩

/-- **Picard's theorem for sphere-holomorphic maps on `ℂ`**: a map
omitting three distinct values is constant. The affine rescalings
`ζ ↦ g (z₀ + t ζ)` form a family omitting the triple, normal by
Montel–Carathéodory; equicontinuity at `0` over all scales `t` forces
constancy. -/
theorem eq_const_of_sphereHolomorphicOn_univ_omits {g : ℂ → ℂ̂}
    (hg : SphereHolomorphicOn g Set.univ) {a b c : ℂ̂}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (homit : ∀ ζ : ℂ, g ζ ≠ a ∧ g ζ ≠ b ∧ g ζ ≠ c) :
    ∃ v : ℂ̂, g = Function.const ℂ v := by
  -- The family of all affine rescalings of `g`.
  have hol : ∀ G ∈ {G : ℂ → ℂ̂ | ∃ w t : ℂ, G = fun ζ => g (w + t * ζ)},
      SphereHolomorphicOn G Set.univ := by
    rintro G ⟨w, t, rfl⟩
    have h := sphereHolomorphicOn_comp_affine hg w t
    rwa [Set.preimage_univ] at h
  have homit' : ∀ G ∈ {G : ℂ → ℂ̂ | ∃ w t : ℂ, G = fun ζ => g (w + t * ζ)},
      ∀ z ∈ Set.univ, G z ≠ a ∧ G z ≠ b ∧ G z ≠ c := by
    rintro G ⟨w, t, rfl⟩ z _
    exact homit _
  -- Montel–Carathéodory: the rescaling family is normal, hence equicontinuous at `0`.
  have hN : IsNormal {G : ℂ → ℂ̂ | ∃ w t : ℂ, G = fun ζ => g (w + t * ζ)} Set.univ :=
    montel_caratheodory_sphere hab hac hbc hol homit'
  have hNat : IsNormalAt {G : ℂ → ℂ̂ | ∃ w t : ℂ, G = fun ζ => g (w + t * ζ)} (0 : ℂ) :=
    ⟨Set.univ, Filter.univ_mem, hN⟩
  have hequi := hNat.equicontinuousAt fun G hG =>
    continuousOn_univ.mp (hol G hG).continuousOn
  -- Equicontinuity over all scales forces all values of `g` to coincide.
  have key : ∀ x y : ℂ, g y = g x := by
    intro x y
    have hdist : ∀ ε : ℝ, 0 < ε → dist (g y) (g x) < ε := by
      intro ε hε
      obtain ⟨δ, hδ, hδ'⟩ := hequi ε hε
      have hζ₀ne : ((δ / 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
      -- The rescaling reaching `y` from `x` at parameter `ζ₀ = δ/2`.
      have hGmem : (fun ζ => g (x + (y - x) / ((δ / 2 : ℝ) : ℂ) * ζ))
          ∈ {G : ℂ → ℂ̂ | ∃ w t : ℂ, G = fun ζ => g (w + t * ζ)} :=
        ⟨x, (y - x) / ((δ / 2 : ℝ) : ℂ), rfl⟩
      have harg : x + (y - x) / ((δ / 2 : ℝ) : ℂ) * ((δ / 2 : ℝ) : ℂ) = y := by
        rw [div_mul_cancel₀ _ hζ₀ne]
        ring
      have hd0 : dist (((δ / 2 : ℝ) : ℂ)) (0 : ℂ) < δ := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
        linarith
      have h := hδ' _ hGmem (((δ / 2 : ℝ) : ℂ)) hd0
      simp only [mul_zero, add_zero] at h
      rwa [harg] at h
    have hle : dist (g y) (g x) ≤ 0 := by
      by_contra h
      push Not at h
      exact lt_irrefl _ (hdist _ h)
    exact dist_le_zero.mp hle
  exact ⟨g 0, funext fun y => (key 0 y).trans (Function.const_apply ..).symm⟩

end HeTangPrerequisites
