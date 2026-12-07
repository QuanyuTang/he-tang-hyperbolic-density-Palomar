module

public import HeTang.External.OpenAIMath.DerivativeDistortion

@[expose] public section

open Complex Metric Set

namespace HeTang

private theorem koebe_growth_normalized {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1))
    (hzero : f 0 = 0) (hone : deriv f 0 = 1) (hz : ‖z‖ < 1) :
    ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2 := by
  by_cases hz₀ : z = 0
  · simp [hz₀, hzero]
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz₀
  let u := z / (r : ℂ)
  have hu : ‖u‖ = 1 := by simp [u, r, hz₀]
  have hru : (r : ℂ) * u = z := by
    dsimp only [u]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  let F (t : ℝ) := f ((t : ℂ) * u)
  let B (t : ℝ) := t / (1 - t) ^ 2
  let b (t : ℝ) := (1 + t) / (1 - t) ^ 3
  have hmem (t : ℝ) (ht : t ∈ Icc 0 r) : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu]
      using ht.2.trans_lt hz
  have hF (t : ℝ) (ht : t ∈ Icc 0 r) :
      HasDerivAt F (deriv f ((t : ℂ) * u) * u) t := by
    have h := (hf.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt
    simpa only [F, Function.comp_apply, id_eq, one_mul] using
      (h.comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).mul_const u)).comp_ofReal
  have hB (t : ℝ) (ht : t ∈ Icc 0 r) : HasDerivAt B (b t) t := by
    have ht₁ : 1 - t ≠ 0 := sub_ne_zero.mpr (ht.2.trans_lt hz).ne'
    have h := (hasDerivAt_id t).div
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2) (pow_ne_zero 2 ht₁)
    convert h using 1
    · funext s
      rfl
    · dsimp [b]
      simp only [zero_sub, pow_one]
      field_simp
      ring
  have hle : ‖F r‖ ≤ B r := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun t ht ↦ (hF t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hF t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (by simp [F, B, hzero]) (fun t ht ↦ (hB t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by
      intro t ht
      have hnorm : ‖(t : ℂ) * u‖ = t := by
        simp [Complex.norm_real, Real.norm_of_nonneg ht.1, hu]
      have hupper := (OAI.StrictInverseFirstPower.derivative_distortion hf hi hone
        (z := (t : ℂ) * u) (hnorm.symm ▸ ht.2.trans hz)).2
      rw [hnorm] at hupper
      simpa only [b, norm_mul, hu, mul_one] using hupper) (right_mem_Icc.mpr hr.le)
  simpa [F, B, r, hru] using hle

/-- The growth bound for a holomorphic injection on the disk, with its
normalization expressed through the derivative at zero. -/
theorem koebe_growth {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1))
    (hzero : f 0 = 0) (hz : ‖z‖ < 1) :
    ‖f z‖ ≤ ‖deriv f 0‖ * (‖z‖ / (1 - ‖z‖) ^ 2) := by
  have hz₀ : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hd : deriv f 0 ≠ 0 := OAI.StrictInverseFirstPower.deriv_ne_zero_of_injOn
    isOpen_ball hz₀ hi hf
  let g (w : ℂ) := f w / deriv f 0
  have hg : DifferentiableOn ℂ g (ball 0 1) := hf.div_const _
  have hgi : InjOn g (ball 0 1) := fun x hx y hy hxy ↦
    hi hx hy ((div_left_inj' hd).mp hxy)
  have hg₀ : g 0 = 0 := by simp [g, hzero]
  have hg₁ : deriv g 0 = 1 :=
    ((hf.differentiableAt (isOpen_ball.mem_nhds hz₀)).hasDerivAt.div_const _).deriv.trans (div_self hd)
  have h := koebe_growth_normalized hg hgi hg₀ hg₁ hz
  change ‖f z / deriv f 0‖ ≤ _ at h
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hd), mul_comm] at h
  exact h


end HeTang
