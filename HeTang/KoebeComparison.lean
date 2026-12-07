module

public import HeTang.KoebeGrowth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Complex Function Metric Set
open scoped ComplexConjugate

namespace HeTang

private noncomputable def rotatedKoebe (u z : ℂ) : ℂ := z / (1 - conj u * z) ^ 2

private theorem rotatedKoebe_den_ne_zero {u z : ℂ} (hu : ‖u‖ = 1) (hz : ‖z‖ < 1) :
    1 - conj u * z ≠ 0 := by
  have hn : ‖conj u * z‖ < 1 := by simpa [norm_mul, hu] using hz
  intro he
  rw [(sub_eq_zero.mp he).symm, norm_one] at hn
  exact (lt_irrefl _ hn)

private theorem rotatedKoebe_differentiableOn {u : ℂ} (hu : ‖u‖ = 1) :
    DifferentiableOn ℂ (rotatedKoebe u) (ball 0 1) := by
  have hid : DifferentiableOn ℂ (id : ℂ → ℂ) (ball 0 1) := differentiableOn_id
  exact hid.div (((differentiableOn_const (1 : ℂ)).sub (hid.const_mul (conj u))).pow 2)
    fun z hz ↦ pow_ne_zero 2 (rotatedKoebe_den_ne_zero hu (by simpa [mem_ball, dist_zero_right] using hz))

private theorem rotatedKoebe_injOn {u : ℂ} (hu : ‖u‖ = 1) :
    InjOn (rotatedKoebe u) (ball 0 1) := by
  intro x hx y hy h
  have hx' : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
  have hy' : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
  have hxden := pow_ne_zero 2 (rotatedKoebe_den_ne_zero hu hx')
  have hyden := pow_ne_zero 2 (rotatedKoebe_den_ne_zero hu hy')
  have hxy := (div_eq_div_iff hxden hyden).mp h
  have hfactor : (x - y) * (1 - conj u ^ 2 * x * y) = 0 := by linear_combination hxy
  have hn : ‖conj u ^ 2 * x * y‖ < 1 := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj, hu, one_pow, one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg x) hy'.le).trans_lt hx'
  refine sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right ?_)
  intro he
  rw [(sub_eq_zero.mp he).symm, norm_one] at hn
  exact lt_irrefl _ hn

private theorem rotatedKoebe_hasDerivAt_zero (u : ℂ) : HasDerivAt (rotatedKoebe u) 1 0 := by
  have h := (hasDerivAt_id (0 : ℂ)).div
    (((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub ((hasDerivAt_id (0 : ℂ)).const_mul (conj u))).pow 2)
    (by simp)
  have he : (id : ℂ → ℂ) / ((fun _ : ℂ ↦ 1) - fun z : ℂ ↦ conj u * z) ^ 2 = rotatedKoebe u := by
    funext z
    rfl
  simpa [he] using h

/-- Koebe's growth estimate applied after a rotation of the slit map gives
a comparison of the radial distances from the unit circle. -/
theorem koebe_radial_comparison {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) (hf₀ : f 0 = 0) (hz : ‖z‖ < 1) :
    ‖f z‖ / (1 - ‖f z‖) ^ 2 ≤ ‖deriv f 0‖ * (‖z‖ / (1 - ‖z‖) ^ 2) := by
  by_cases hz₀ : z = 0
  · simp [hz₀, hf₀]
  have hbase : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hzm : z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball, dist_zero_right] using hz
  have hfn : f z ≠ 0 := fun h ↦ hz₀ (hi hzm hbase (h.trans hf₀.symm))
  have hpos : 0 < ‖f z‖ := norm_pos_iff.mpr hfn
  let u := f z / (‖f z‖ : ℂ)
  have hu : ‖u‖ = 1 := by simp [u, hpos.ne']
  have hphase : conj u * f z = (‖f z‖ : ℂ) := by
    dsimp only [u]
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']
  let F := rotatedKoebe u ∘ f
  have hF : DifferentiableOn ℂ F (ball 0 1) := (rotatedKoebe_differentiableOn hu).comp hf hm
  have hFi : InjOn F (ball 0 1) := (rotatedKoebe_injOn hu).comp hi hm
  have hF₀ : F 0 = 0 := by simp [F, rotatedKoebe, hf₀]
  have hder : deriv F 0 = deriv f 0 := by
    have h := (hf.differentiableAt (isOpen_ball.mem_nhds hbase)).hasDerivAt
    have hk : HasDerivAt (rotatedKoebe u) 1 (f 0) := hf₀.symm ▸ rotatedKoebe_hasDerivAt_zero u
    simpa only [F, one_mul] using (hk.comp 0 h).deriv
  have hupper : ‖f z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hm hzm
  have hden : ‖1 - (‖f z‖ : ℂ)‖ = 1 - ‖f z‖ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hupper.le)]
  have h := koebe_growth hF hFi hF₀ hz
  rw [hder] at h
  simpa only [F, Function.comp_apply, rotatedKoebe, norm_div, norm_pow, hphase, hden] using h

private theorem sinh_neg_log_half {x : ℝ} (hx : 0 < x) :
    Real.sinh (-Real.log x / 2) = (1 - x) / (2 * √x) := by
  have he : Real.exp (Real.log x / 2) = √x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
    congr 1
    ring
  have hs := Real.sqrt_pos.mpr hx
  rw [Real.sinh_eq, neg_div, neg_neg, Real.exp_neg, he]
  field_simp [hs.ne']
  nlinarith [Real.sq_sqrt hx.le]

/-- A radial estimate for centered univalent self-maps of the disk in the
coordinate used by the Green function at infinity. -/
theorem koebe_sinh_log_comparison {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) (hf₀ : f 0 = 0) (hz : ‖z‖ < 1) (hz₀ : z ≠ 0) :
    Real.sinh (-Real.log ‖z‖ / 2) ≤ √‖deriv f 0‖ * Real.sinh (-Real.log ‖f z‖ / 2) := by
  have hw : z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball, dist_zero_right] using hz
  have hfn : f z ≠ 0 := fun h ↦ hz₀ (hi hw (mem_ball_self zero_lt_one) (h.trans hf₀.symm))
  let x := ‖f z‖
  let y := ‖z‖
  let a := ‖deriv f 0‖
  have hx : 0 < x := norm_pos_iff.mpr hfn
  have hy : 0 < y := norm_pos_iff.mpr hz₀
  have hx₁ : x < 1 := by simpa [x, mem_ball, dist_zero_right] using hm hw
  have hy₁ : y < 1 := hz
  have ha : 0 ≤ a := norm_nonneg _
  have h : x / (1 - x) ^ 2 ≤ a * (y / (1 - y) ^ 2) := koebe_radial_comparison hf hi hm hf₀ hz
  have hm' : x * (1 - y) ^ 2 ≤ (a * y) * (1 - x) ^ 2 :=
    (div_le_div_iff₀ (pow_pos (sub_pos.mpr hx₁) 2) (pow_pos (sub_pos.mpr hy₁) 2)).mp
      (by rwa [mul_div_assoc])
  have hl : (1 - y) ^ 2 / y ≤ (a * (1 - x) ^ 2) / x :=
    (div_le_div_iff₀ hy hx).mpr (by linarith only [hm'])
  have hs := Real.sqrt_le_sqrt hl
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_div (mul_nonneg ha (sq_nonneg _)), Real.sqrt_mul ha,
    Real.sqrt_sq (sub_nonneg.mpr hy₁.le), Real.sqrt_sq (sub_nonneg.mpr hx₁.le), mul_div_assoc] at hs
  change Real.sinh (-Real.log y / 2) ≤ √a * Real.sinh (-Real.log x / 2)
  rw [sinh_neg_log_half hy, sinh_neg_log_half hx, mul_comm (2 : ℝ) (√y), mul_comm (2 : ℝ) (√x),
    div_mul_eq_div_div, div_mul_eq_div_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hs (by norm_num)


end HeTang
