module

public import HeTang.Exhaustion
import Mathlib.Topology.MetricSpace.Thickening

public section

namespace HeTang

open Metric Set

/-- A continuum has connected outer neighborhoods made of finitely many
closed disks. The centers may be taken in the given continuum. -/
theorem exists_finite_disk_neighborhood {K V : Set ℂ} (hK : IsCompact K)
    (hconn : IsConnected K) (ho : IsOpen V) (hKV : K ⊆ V) :
    ∃ (s : Finset ℂ) (r : ℝ), 0 < r ∧ (s : Set ℂ) ⊆ K ∧
      K ⊆ interior (⋃ c ∈ s, closedBall c r) ∧
      (⋃ c ∈ s, closedBall c r) ⊆ V ∧ IsConnected (⋃ c ∈ s, closedBall c r) := by
  obtain ⟨r, hr, hrV⟩ := hK.exists_cthickening_subset_open ho hKV
  obtain ⟨S, hSK, hfin, hcover⟩ := finite_approx_of_totallyBounded hK.totallyBounded r hr
  classical
  let s := hfin.toFinset
  let L : Set ℂ := ⋃ c ∈ s, closedBall c r
  have hsub : (s : Set ℂ) ⊆ K := by simpa [s] using hSK
  have hcover' : K ⊆ ⋃ c ∈ s, ball c r := by simpa [s] using hcover
  have hsL : (⋃ c ∈ s, ball c r) ⊆ L := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨c, hc, ball_subset_closedBall hxc⟩
  have hKL : K ⊆ L := hcover'.trans hsL
  have hL : L ⊆ V := iUnion₂_subset fun c hc ↦
    (closedBall_subset_cthickening (hsub hc) r).trans hrV
  have hEq : L = ⋃ c : ↥(s : Set ℂ), K ∪ closedBall c r := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion_of_mem (⟨c, hc⟩ : ↥(s : Set ℂ)) (Or.inr hxc)
    · refine iUnion_subset fun c ↦ union_subset hKL ?_
      exact fun _ hx ↦ mem_iUnion₂.mpr ⟨c, c.2, hx⟩
  refine ⟨s, r, hr, hsub, hcover'.trans ?_, hL, hconn.nonempty.mono hKL, ?_⟩
  · exact interior_maximal hsL (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball)
  · change IsPreconnected L
    rw [hEq]
    obtain ⟨z, hz⟩ := hconn.nonempty
    refine isPreconnected_iUnion ⟨z, mem_iInter.mpr fun _ ↦ Or.inl hz⟩ fun c ↦ ?_
    exact hconn.isPreconnected.union' ⟨c, hsub c.2, mem_closedBall_self hr.le⟩
      (convex_closedBall (c : ℂ) r).isPreconnected

/-- Every compact continuum containing the unit disk is a decreasing
intersection of connected finite unions of disks containing that disk. -/
theorem exists_antitone_finite_disk_approximations {K : Set ℂ} (hK : IsCompact K)
    (hconn : IsConnected K) (hbase : closedBall (0 : ℂ) 1 ⊆ K) :
    ∃ E : ℕ → Set ℂ, Antitone E ∧ (⋂ n, E n) = K ∧
      ∀ n, IsCompact (E n) ∧ IsConnected (E n) ∧ closedBall (0 : ℂ) 1 ⊆ E n ∧
        ∃ (s : Finset ℂ) (r : ℝ), 0 < r ∧ E n = closedBall (0 : ℂ) 1 ∪ ⋃ c ∈ s, closedBall c r := by
  classical
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hstep (n : ℕ) (S : Set ℂ) (hS : K ⊆ interior S) :
      ∃ T : Set ℂ, K ⊆ interior T ∧ T ⊆ S ∧ T ⊆ thickening (δ n) K ∧
        IsCompact T ∧ IsConnected T ∧
          ∃ (s : Finset ℂ) (r : ℝ), 0 < r ∧ T = ⋃ c ∈ s, closedBall c r := by
    have hδ : 0 < δ n := by dsimp [δ]; positivity
    obtain ⟨s, r, hr, _, hKin, hsub, hc⟩ := exists_finite_disk_neighborhood hK hconn
      (isOpen_interior.inter isOpen_thickening)
      (subset_inter hS (self_subset_thickening hδ K))
    exact ⟨_, hKin, hsub.trans (inter_subset_left.trans interior_subset),
      hsub.trans inter_subset_right, s.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _,
      hc, s, r, hr, rfl⟩
  choose next hnext using hstep
  let chain : ℕ → {S : Set ℂ // K ⊆ interior S} :=
    Nat.rec ⟨univ, by simp⟩ fun n S ↦ ⟨next n S S.2, (hnext n S S.2).1⟩
  let E (n : ℕ) := (chain (n + 1)).val
  have hE (n : ℕ) : K ⊆ interior (E n) ∧ E n ⊆ (chain n).val ∧ E n ⊆ thickening (δ n) K ∧
      IsCompact (E n) ∧ IsConnected (E n) ∧
        ∃ (s : Finset ℂ) (r : ℝ), 0 < r ∧ E n = ⋃ c ∈ s, closedBall c r :=
    hnext n (chain n).val (chain n).2
  refine ⟨E, antitone_nat_of_succ_le fun n ↦ (hE (n + 1)).2.1, ?_, ?_⟩
  · refine Subset.antisymm ?_ (subset_iInter fun n ↦ (hE n).1.trans interior_subset)
    rw [← hK.isClosed.closure_eq, closure_eq_iInter_thickening]
    intro x hx
    simp only [mem_iInter]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (thickening_mono hn.le K) ((hE n).2.2.1 (mem_iInter.mp hx n))
  · intro n
    obtain ⟨hin, _, _, hk, hc, s, r, hr, heq⟩ := hE n
    have hbase' : closedBall (0 : ℂ) 1 ⊆ E n := hbase.trans (hin.trans interior_subset)
    exact ⟨hk, hc, hbase', s, r, hr, (union_eq_right.mpr hbase').symm.trans
      (congrArg (closedBall (0 : ℂ) 1 ∪ ·) heq)⟩

/-- The common-disk capacity inequality reduces to connected finite unions
of closed disks. -/
theorem common_disk_capacity_of_finite_disk_unions
    (hfinite : ∀ K L : Set ℂ, IsConnected K → IsConnected L →
      (∃ (s : Finset ℂ) (r : ℝ), 0 < r ∧ K = closedBall (0 : ℂ) 1 ∪ ⋃ c ∈ s, closedBall c r) →
      (∃ (s : Finset ℂ) (r : ℝ), 0 < r ∧ L = closedBall (0 : ℂ) 1 ∪ ⋃ c ∈ s, closedBall c r) →
      analyticCapacity (K ∪ L) + analyticCapacity (closedBall 0 1) ≤
        analyticCapacity K + analyticCapacity L)
    {K L : Set ℂ} (hK : IsCompact K) (hcK : IsConnected K)
    (hL : IsCompact L) (hcL : IsConnected L) (hbase : closedBall (0 : ℂ) 1 ⊆ K ∩ L) :
    analyticCapacity (K ∪ L) + analyticCapacity (closedBall 0 1) ≤
      analyticCapacity K + analyticCapacity L := by
  obtain ⟨E, haE, heE, hE⟩ := exists_antitone_finite_disk_approximations hK hcK
    (hbase.trans inter_subset_left)
  obtain ⟨F, haF, heF, hF⟩ := exists_antitone_finite_disk_approximations hL hcL
    (hbase.trans inter_subset_right)
  rw [← heE, ← heF]
  exact analyticCapacity_union_add_le_of_outer_approximations haE haF
    (fun n ↦ (hE n).1) (fun n ↦ (hF n).1)
    (fun n ↦ hfinite (E n) (F n) (hE n).2.1 (hF n).2.1 (hE n).2.2.2 (hF n).2.2.2)

end HeTang
