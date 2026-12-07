module

public import HeTang.Density
import Mathlib.Analysis.Calculus.Deriv.Inv

public section

namespace HeTang

open Complex Filter Metric Set Topology

private noncomputable def exteriorCayley (z : ℂ) : ℂ := Complex.I * (z - 1) / (z + 1)

private theorem exteriorCayley_im (z : ℂ) :
    (exteriorCayley z).im = (‖z‖ ^ 2 - 1) / ‖z + 1‖ ^ 2 := by
  rw [exteriorCayley, Complex.div_im, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.add_re, Complex.add_im,
    Complex.normSq_apply]
  ring

private theorem exteriorCayley_hasDerivAt {z : ℂ} (hz : z + 1 ≠ 0) :
    HasDerivAt exteriorCayley (2 * Complex.I / (z + 1) ^ 2) z := by
  have h := (((hasDerivAt_id z).sub_const 1).const_mul Complex.I).div ((hasDerivAt_id z).add_const 1) hz
  change HasDerivAt exteriorCayley ((Complex.I * 1 * (z + 1) - Complex.I * (z - 1) * 1) / (z + 1) ^ 2) z at h
  rw [show Complex.I * 1 * (z + 1) - Complex.I * (z - 1) * 1 = 2 * Complex.I by ring] at h
  exact h

/-- A circular boundary can be straightened by a holomorphic coordinate
whose positive imaginary side is the exterior of the disk. -/
theorem exists_circle_boundary_chart {c p : ℂ} {r : ℝ}
    (hr : 0 < r) (hp : p ∈ sphere c r) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ p ∧ φ p = 0 ∧ deriv φ p ≠ 0 ∧
      ∀ᶠ z in 𝓝 p, ((0 < (φ z).im) ↔ r < dist z c) ∧ ((φ z).im = 0 ↔ dist z c = r) := by
  have hnorm : ‖p - c‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hp
  have hpc : p - c ≠ 0 := norm_pos_iff.mp (hnorm.symm ▸ hr)
  let V (z : ℂ) := (z - c) / (p - c)
  have hVp : V p = 1 := div_self hpc
  have hVa : AnalyticAt ℂ V p := (analyticAt_id.sub analyticAt_const).div analyticAt_const hpc
  have hvA : AnalyticAt ℂ exteriorCayley (V p) := by
    unfold exteriorCayley
    exact (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
      (analyticAt_id.add analyticAt_const) (by rw [hVp]; norm_num)
  let φ := exteriorCayley ∘ V
  have hφzero : φ p = 0 := by simp [φ, hVp, exteriorCayley]
  have hden : V p + 1 ≠ 0 := by rw [hVp]; norm_num
  have hφder : deriv φ p = (2 * Complex.I / (V p + 1) ^ 2) * (1 / (p - c)) := by
    have hV : HasDerivAt V (1 / (p - c)) p := ((hasDerivAt_id p).sub_const c).div_const (p - c)
    exact ((exteriorCayley_hasDerivAt hden).comp p hV).deriv
  refine ⟨φ, hvA.comp hVa, hφzero, ?_, ?_⟩
  · rw [hφder]
    exact mul_ne_zero (div_ne_zero (by simp) (pow_ne_zero 2 hden)) (div_ne_zero one_ne_zero hpc)
  · have hn : ContinuousAt (fun z ↦ V z + 1) p := hVa.continuousAt.add_const _
    filter_upwards [hn.eventually_ne hden] with z hz
    have hpos : 0 < ‖V z + 1‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) 2
    have hVz : ‖V z‖ = dist z c / r := by
      change ‖(z - c) / (p - c)‖ = dist z c / r
      rw [norm_div, hnorm, dist_eq_norm]
    change (0 < (exteriorCayley (V z)).im ↔ r < dist z c) ∧
      ((exteriorCayley (V z)).im = 0 ↔ dist z c = r)
    rw [exteriorCayley_im, div_pos_iff_of_pos_right hpos, div_eq_zero_iff]
    have hs : (0 < ‖V z‖ ^ 2 - 1 ↔ 1 < ‖V z‖) := by
      constructor <;> intro h <;> nlinarith [norm_nonneg (V z)]
    have he : (‖V z‖ ^ 2 - 1 = 0 ↔ ‖V z‖ = 1) := by
      constructor <;> intro h <;> nlinarith [norm_nonneg (V z)]
    rw [hs, or_iff_left hpos.ne', he, hVz, lt_div_iff₀ hr, div_eq_iff hr.ne', one_mul]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- Two distinct planar circles can meet at only finitely many points. -/
theorem finite_sphere_inter_of_ne {c d : ℂ} {r s : ℝ} (hne : (c, r) ≠ (d, s)) :
    (sphere c r ∩ sphere d s).Finite := by
  by_cases hcd : c = d
  · subst d
    have hrs : r ≠ s := fun he ↦ hne (by rw [he])
    refine Set.finite_empty.subset ?_
    rintro w ⟨hw₁, hw₂⟩
    exact (hrs ((mem_sphere.mp hw₁).symm.trans (mem_sphere.mp hw₂))).elim
  have hd : d - c ≠ 0 := sub_ne_zero.mpr fun he ↦ hcd he.symm
  let T (z : ℂ) := (z - c) / (d - c)
  have hTi : Function.Injective T := fun x y h ↦ sub_left_inj.mp ((div_left_inj' hd).mp h)
  let a := ((r / ‖d - c‖) ^ 2 - (s / ‖d - c‖) ^ 2 + 1) / 2
  let b := √((r / ‖d - c‖) ^ 2 - a ^ 2)
  have hfin : ({(a : ℂ) + (b : ℂ) * I, (a : ℂ) - (b : ℂ) * I} : Set ℂ).Finite := by simp
  refine (hfin.subset ?_).of_finite_image hTi.injOn
  rintro _ ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
  have hw₁ : ‖T z‖ = r / ‖d - c‖ := by
    change ‖(z - c) / (d - c)‖ = _
    rw [norm_div, ← dist_eq_norm, mem_sphere.mp hz₁]
  have he : T z - 1 = (z - d) / (d - c) := by
    change (z - c) / (d - c) - 1 = _
    field_simp [hd] <;> ring
  have hw₂ : ‖T z - 1‖ = s / ‖d - c‖ := by
    rw [he, norm_div, ← dist_eq_norm, mem_sphere.mp hz₂]
  have hn (w : ℂ) : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h₁ := (hn (T z)).trans (congrArg (· ^ 2) hw₁)
  have h₂ : ((T z).re - 1) ^ 2 + (T z).im ^ 2 = (s / ‖d - c‖) ^ 2 := by
    simpa only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] using
      (hn (T z - 1)).trans (congrArg (· ^ 2) hw₂)
  have hre : (T z).re = a := by dsimp [a]; nlinarith only [h₁, h₂]
  have hsq : (T z).im ^ 2 = (r / ‖d - c‖) ^ 2 - a ^ 2 := by
    rw [hre] at h₁
    linarith only [h₁]
  have habs : |(T z).im| = b := by rw [← Real.sqrt_sq_eq_abs, hsq]
  rcases le_or_gt 0 (T z).im with h | h
  · have him : (T z).im = b := (abs_of_nonneg h).symm.trans habs
    exact mem_insert_iff.mpr (Or.inl (Complex.ext (by simpa [Complex.mul_re] using hre)
      (by simpa [Complex.mul_im] using him)))
  · have him : (T z).im = -b := by rw [abs_of_neg h] at habs; linarith
    exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr (Complex.ext
      (by simpa [Complex.mul_re] using hre) (by simpa [Complex.mul_im] using him))))

end HeTang
