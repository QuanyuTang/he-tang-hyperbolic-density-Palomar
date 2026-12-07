module

public import HeTang.DiskIncrements
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

namespace HeTang

open Filter Metric Set Topology

/-- A disk expanded from a point by a homothety of ratio `t`. -/
def closedDiskFromPoint (p c : ℂ) (r t : ℝ) : Set ℂ :=
  closedBall (p + (t : ℂ) * (c - p)) (t * r)

@[simp] theorem closedDiskFromPoint_zero (p c : ℂ) (r : ℝ) :
    closedDiskFromPoint p c r 0 = {p} := by simp [closedDiskFromPoint]

@[simp] theorem closedDiskFromPoint_one (p c : ℂ) (r : ℝ) :
    closedDiskFromPoint p c r 1 = closedBall c r := by
  simp only [closedDiskFromPoint, Complex.ofReal_one, one_mul]
  congr 1
  ring

private theorem dist_disk_centers_le {p c : ℂ} {r s t : ℝ}
    (hp : p ∈ closedBall c r) (hst : s ≤ t) :
    dist (p + (s : ℂ) * (c - p)) (p + (t : ℂ) * (c - p)) ≤ (t - s) * r := by
  have hp' : ‖c - p‖ ≤ r := by simpa only [mem_closedBall, dist_comm p c, dist_eq_norm] using hp
  have he : (p + (s : ℂ) * (c - p)) - (p + (t : ℂ) * (c - p)) = ((s - t : ℝ) : ℂ) * (c - p) := by
    push_cast
    ring
  rw [dist_eq_norm, he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
  exact mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr hst)

theorem closedDiskFromPoint_mono {p c : ℂ} {r : ℝ} (hp : p ∈ closedBall c r) :
    Monotone (closedDiskFromPoint p c r) := by
  intro s t hst
  apply closedBall_subset_closedBall'
  exact (add_le_add (le_refl (s * r)) (dist_disk_centers_le hp hst)).trans_eq (by ring)

/-- The new disk lies within a collar of width at most `2 * (t - s) * r`
around the disk at time `s`. -/
theorem closedDiskFromPoint_subset_expanded {p c : ℂ} {r s t : ℝ}
    (hp : p ∈ closedBall c r) (hst : s ≤ t) :
    closedDiskFromPoint p c r t ⊆ closedBall (p + (s : ℂ) * (c - p)) ((2 * t - s) * r) := by
  apply closedBall_subset_closedBall'
  rw [dist_comm (p + (t : ℂ) * (c - p))]
  exact (add_le_add (le_refl (t * r)) (dist_disk_centers_le hp hst)).trans_eq (by ring)

/-- Adjoining disks that shrink to a point of the compact set preserves the
capacity in the limit. -/
theorem tendsto_analyticCapacity_union_diskFromPoint {K : Set ℂ} {p c : ℂ} {r : ℝ}
    (hK : IsCompact K) (hpK : p ∈ K) (hp : p ∈ closedBall c r) :
    Tendsto (fun n : ℕ ↦ analyticCapacity (K ∪ closedDiskFromPoint p c r (1 / ((n : ℝ) + 1))))
      atTop (𝓝 (analyticCapacity K)) := by
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ha : Antitone a := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  let D (n : ℕ) := closedDiskFromPoint p c r (a n)
  have hD : Antitone D := (closedDiskFromPoint_mono hp).comp_antitone ha
  have hEq : (⋂ n, D n) = {p} := by
    apply Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)
    · intro x hx
      have hd (n : ℕ) : dist x p ≤ (2 * a n) * r := by
        have h := closedDiskFromPoint_subset_expanded hp (s := 0) (t := a n) (by dsimp [a]; positivity)
          (mem_iInter.mp hx n)
        simpa [mem_closedBall] using h
      have hlim : Tendsto (fun n : ℕ ↦ (2 * a n) * r) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using
          ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat).mul_const r
      exact mem_singleton_iff.mpr (dist_eq_zero.mp (le_antisymm (ge_of_tendsto' hlim hd) dist_nonneg))
    · exact mem_iInter.mpr fun n ↦ (closedDiskFromPoint_mono hp (show 0 ≤ a n by dsimp [a]; positivity))
        (by simp)
  have hanti : Antitone (fun n ↦ K ∪ D n) := fun _ _ hij ↦ union_subset_union Subset.rfl (hD hij)
  have hcompact (n : ℕ) : IsCompact (K ∪ D n) := hK.union (isCompact_closedBall _ _)
  have hlim : Tendsto (fun n ↦ analyticCapacity (K ∪ D n)) atTop
      (𝓝 (⨅ n, analyticCapacity (K ∪ D n))) :=
    tendsto_atTop_ciInf (fun i _ hij ↦ analyticCapacity_mono (hcompact i) (hanti hij))
      ⟨0, by rintro _ ⟨n, rfl⟩; exact analyticCapacity_nonneg (hcompact n)⟩
  have htarget : (⋂ n, K ∪ D n) = K := by
    rw [iInter_union_of_antitone antitone_const hD, iInter_const, hEq,
      union_eq_left.mpr (singleton_subset_iff.mpr hpK)]
  rw [← analyticCapacity_iInter_nat hanti hcompact, htarget] at hlim
  exact hlim

private theorem increment_le_of_short_interval_comparison {F G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc s b, t - s ≤ δ →
      G t - G s ≤ (1 + ε) * (F t - F s)) : G b - G a ≤ F b - F a := by
  have hlim : Tendsto (fun ε : ℝ ↦ (1 + ε) * (F b - F a)) (𝓝[>] (0 : ℝ)) (𝓝 (F b - F a)) := by
    have h₁ : Tendsto (fun ε : ℝ ↦ 1 + ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa only [id_eq, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    simpa only [one_mul] using h₁.mul_const (F b - F a)
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨δ, hδ, hs⟩ := h ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((b - a) / δ) 0)
  have hN₀ : 0 < (N : ℝ) := (le_max_right _ _).trans_lt hN
  let d := (b - a) / (N : ℝ)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab) hN₀.le
  have hdδ : d ≤ δ := (div_le_iff₀ hN₀).mpr (by
    have h := (div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt hN)
    simpa only [mul_comm] using h.le)
  let p (k : ℕ) := a + (k : ℝ) * d
  have hpN : (N : ℝ) * d = b - a := by dsimp [d]; field_simp
  have hp (k : ℕ) (hk : k ≤ N) : p k ∈ Icc a b := by
    have hle : (k : ℝ) * d ≤ N * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hd
    exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) hd), by dsimp [p]; linarith⟩
  have hchain (k : ℕ) : k ≤ N → G (p k) - G a ≤ (1 + ε) * (F (p k) - F a) := by
    induction k with
    | zero => simp [p]
    | succ k ih =>
      intro hk
      have hk' := Nat.le_of_succ_le hk
      have he : p (k + 1) - p k = d := by simp [p, Nat.cast_succ]; ring
      have horder : p k ≤ p (k + 1) := sub_nonneg.mp (he.symm ▸ hd)
      have hnext := hs (p k) (hp k hk') (p (k + 1)) ⟨horder, (hp _ hk).2⟩ (he.symm ▸ hdδ)
      linarith only [ih hk', hnext]
  have he : p N = b := by dsimp [p]; linarith only [hpN]
  simpa only [he] using hchain N (le_refl N)

/-- A uniform comparison on short positive growth intervals implies the
capacity comparison for adjoining the whole disk. -/
theorem capacity_increment_of_short_disk_growth_comparison {A C : Set ℂ} {p c : ℂ} {r : ℝ}
    (hA : IsCompact A) (hC : IsCompact C) (hpC : p ∈ C) (hp : p ∈ closedBall c r)
    (h : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc a 1, ∀ t ∈ Icc s 1, t - s ≤ δ →
      analyticCapacity ((A ∪ C) ∪ closedDiskFromPoint p c r t) -
          analyticCapacity ((A ∪ C) ∪ closedDiskFromPoint p c r s) ≤
        (1 + ε) * (analyticCapacity (C ∪ closedDiskFromPoint p c r t) -
          analyticCapacity (C ∪ closedDiskFromPoint p c r s))) :
    analyticCapacity (A ∪ (C ∪ closedBall c r)) + analyticCapacity C ≤
      analyticCapacity (A ∪ C) + analyticCapacity (C ∪ closedBall c r) := by
  let F (t : ℝ) := analyticCapacity (C ∪ closedDiskFromPoint p c r t)
  let G (t : ℝ) := analyticCapacity ((A ∪ C) ∪ closedDiskFromPoint p c r t)
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ha (n : ℕ) : a n ∈ Ioc (0 : ℝ) 1 := by
    dsimp [a]
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hcmp (n : ℕ) : G 1 - G (a n) ≤ F 1 - F (a n) :=
    increment_le_of_short_interval_comparison (ha n).2 (h (a n) (ha n))
  have hG : Tendsto (fun n ↦ G (a n)) atTop (𝓝 (analyticCapacity (A ∪ C))) :=
    tendsto_analyticCapacity_union_diskFromPoint (hA.union hC) (Or.inr hpC) hp
  have hF : Tendsto (fun n ↦ F (a n)) atTop (𝓝 (analyticCapacity C)) :=
    tendsto_analyticCapacity_union_diskFromPoint hC hpC hp
  have hlim := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hG) (tendsto_const_nhds.sub hF)
    (Eventually.of_forall hcmp)
  simp only [F, G, closedDiskFromPoint_one, union_assoc] at hlim
  linarith only [hlim]

end HeTang
