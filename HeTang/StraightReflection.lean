module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import HeTang.External.RiemannDynamics.HarmonicReflection

public section

namespace HeTang

open Complex Filter InnerProductSpace Metric Set Topology

private theorem conj_mem_closedBall_zero {z : ℂ} {R : ℝ} (hz : z ∈ closedBall 0 R) :
    (starRingEnd ℂ) z ∈ closedBall 0 R := by
  simpa only [mem_closedBall, dist_zero_right, RCLike.norm_conj] using hz

private theorem conj_mem_ball_zero {z : ℂ} {R : ℝ} (hz : z ∈ ball 0 R) :
    (starRingEnd ℂ) z ∈ ball 0 R := by
  simpa only [mem_ball, dist_zero_right, RCLike.norm_conj] using hz

/-- Green values that vanish continuously on the real diameter extend
harmonically to the entire disk by odd reflection. -/
theorem harmonicOnNhd_reflectReal {u : ℂ → ℝ} {R : ℝ} (hR : 0 < R)
    (hcont : ContinuousOn u (closedBall 0 R))
    (hharm : HarmonicOnNhd u (ball 0 R ∩ {z : ℂ | 0 < z.im}))
    (hzero : ∀ z ∈ closedBall (0 : ℂ) R, z.im = 0 → u z = 0) :
    HarmonicOnNhd (RiemannDynamics.reflectReal u) (ball 0 R) := by
  let v := RiemannDynamics.reflectReal u
  have hX (z : ℂ) (hz : z ∈ closedBall 0 R) (hi : z.im ≤ 0) :
      v z = -u ((starRingEnd ℂ) z) := by
    change RiemannDynamics.reflectReal u z = _
    rcases eq_or_lt_of_le hi with he | he
    · rw [RiemannDynamics.reflectReal_of_im_nonneg he.ge, Complex.conj_eq_iff_im.mpr he,
        hzero z hz he, neg_zero]
    · exact if_neg (not_le_of_gt he)
  have hcontV : ContinuousOn v (closedBall 0 R) := by
    let U := closedBall (0 : ℂ) R ∩ {z | 0 ≤ z.im}
    let L := closedBall (0 : ℂ) R ∩ {z | z.im ≤ 0}
    have hcover : U ∪ L = closedBall (0 : ℂ) R := by
      ext z
      simp only [U, L, mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun h ↦ (le_total 0 z.im).elim (fun hi ↦ Or.inl ⟨h, hi⟩) (fun hi ↦ Or.inr ⟨h, hi⟩)⟩
    have hU : ContinuousOn v U := (hcont.mono inter_subset_left).congr
      fun z hz ↦ RiemannDynamics.reflectReal_of_im_nonneg hz.2
    have hL : ContinuousOn v L :=
      ((hcont.comp continuous_conj.continuousOn (fun z hz ↦ conj_mem_closedBall_zero hz.1)).neg).congr
        fun z hz ↦ hX z hz.1 hz.2
    rw [← hcover]
    exact hU.union_of_isClosed hL (isClosed_closedBall.inter (isClosed_le continuous_const continuous_im))
      (isClosed_closedBall.inter (isClosed_le continuous_im continuous_const))
  have hharmV : HarmonicOnNhd v {z | z ∈ ball 0 R ∧ z.im ≠ 0} := by
    intro z hz
    rcases lt_or_gt_of_ne hz.2 with hi | hi
    · have hz' : (starRingEnd ℂ) z ∈ ball 0 R ∩ {z : ℂ | 0 < z.im} :=
        ⟨conj_mem_ball_zero hz.1, by simpa only [mem_ofPred_eq, conj_im, neg_pos] using hi⟩
      have hc : HarmonicAt u (Complex.conjLIE z) := hharm _ hz'
      have ha : HarmonicAt (fun y ↦ -u ((starRingEnd ℂ) y)) z := by
        simpa only [Function.comp_def, Pi.neg_def, Complex.conjLIE_apply] using
          (RiemannDynamics.harmonicAt_comp_linearIsometryEquiv Complex.conjLIE hc).neg
      refine (harmonicAt_congr_nhds ?_).mp ha
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hi] with w hw
      exact (if_neg (not_le_of_gt hw)).symm
    · refine (harmonicAt_congr_nhds ?_).mp (hharm z ⟨hz.1, hi⟩)
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hi] with w hw
      exact (RiemannDynamics.reflectReal_of_im_nonneg hw.le).symm
  refine RiemannDynamics.harmonicOnNhd_of_odd_reflection (by simp) hR hharmV hcontV
    (fun z hz h ↦ (RiemannDynamics.reflectReal_of_im_nonneg h.ge).trans (hzero z hz h)) ?_
  intro z hz
  rcases lt_trichotomy z.im 0 with hi | hi | hi
  · have hx : RiemannDynamics.reflectReal u z = -u ((starRingEnd ℂ) z) := hX z hz hi.le
    rw [RiemannDynamics.reflectReal_of_im_nonneg (by simpa [conj_im, neg_nonneg] using hi.le), hx, neg_neg]
  · rw [Complex.conj_eq_iff_im.mpr hi, RiemannDynamics.reflectReal_of_im_nonneg hi.ge, hzero z hz hi, neg_zero]
  · have hx : RiemannDynamics.reflectReal u ((starRingEnd ℂ) z) = -u ((starRingEnd ℂ) ((starRingEnd ℂ) z)) :=
      hX _ (conj_mem_closedBall_zero hz) (by simpa [conj_im, neg_nonpos] using hi.le)
    rw [hx, conj_conj, RiemannDynamics.reflectReal_of_im_nonneg hi.le]

end HeTang
