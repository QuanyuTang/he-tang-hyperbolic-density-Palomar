module

public import HeTang.DiskApproximation
import Mathlib.Data.Finset.Card

@[expose] public section

namespace HeTang

open Metric Set

/-- A finite union of closed disks specified by centers and radii. -/
def closedDiskUnion (s : Finset (ℂ × ℝ)) : Set ℂ :=
  ⋃ d ∈ (s : Set (ℂ × ℝ)), closedBall d.1 d.2

def IsFiniteUnionOfClosedDisks (K : Set ℂ) : Prop :=
  ∃ s : Finset (ℂ × ℝ), (∀ d ∈ s, 0 < d.2) ∧ K = closedDiskUnion s

private theorem closedDiskUnion_insert [DecidableEq (ℂ × ℝ)] (s : Finset (ℂ × ℝ)) (d : ℂ × ℝ) :
    closedDiskUnion (insert d s) = closedBall d.1 d.2 ∪ closedDiskUnion s := by
  classical
  simp only [closedDiskUnion, Finset.coe_insert, biUnion_insert]

private theorem isCompact_closedDiskUnion (s : Finset (ℂ × ℝ)) :
    IsCompact (closedDiskUnion s) :=
  s.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _

theorem IsFiniteUnionOfClosedDisks.union_closedBall {K : Set ℂ}
    (hK : IsFiniteUnionOfClosedDisks K) {c : ℂ} {r : ℝ} (hr : 0 < r) :
    IsFiniteUnionOfClosedDisks (K ∪ closedBall c r) := by
  classical
  obtain ⟨s, hs, rfl⟩ := hK
  refine ⟨insert (c, r) s, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact hr
    · exact hs d hd
  · rw [closedDiskUnion_insert, union_comm]

theorem IsFiniteUnionOfClosedDisks.isCompact {K : Set ℂ}
    (hK : IsFiniteUnionOfClosedDisks K) : IsCompact K := by
  obtain ⟨s, _, rfl⟩ := hK
  exact isCompact_closedDiskUnion s

theorem IsFiniteUnionOfClosedDisks.exists_closedBall_of_mem {K : Set ℂ}
    (hK : IsFiniteUnionOfClosedDisks K) {z : ℂ} (hz : z ∈ K) :
    ∃ (c : ℂ) (r : ℝ), 0 < r ∧ z ∈ closedBall c r ∧ closedBall c r ⊆ K := by
  obtain ⟨s, hs, rfl⟩ := hK
  obtain ⟨⟨c, r⟩, hd, hz⟩ := mem_iUnion₂.mp hz
  exact ⟨c, r, hs (c, r) hd, hz, fun _ hw ↦ mem_iUnion₂.mpr ⟨(c, r), hd, hw⟩⟩

theorem IsFiniteUnionOfClosedDisks.union {K L : Set ℂ}
    (hK : IsFiniteUnionOfClosedDisks K) (hL : IsFiniteUnionOfClosedDisks L) :
    IsFiniteUnionOfClosedDisks (K ∪ L) := by
  classical
  obtain ⟨s, hs, rfl⟩ := hK
  obtain ⟨t, ht, rfl⟩ := hL
  refine ⟨s ∪ t, fun d hd ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp hd with hd | hd
    · exact hs d hd
    · exact ht d hd
  · simp only [closedDiskUnion, Finset.coe_union, biUnion_union]

private theorem unit_closedDisk_isFiniteUnion :
    IsFiniteUnionOfClosedDisks (closedBall (0 : ℂ) 1) := by
  classical
  refine ⟨{(0, 1)}, ?_, ?_⟩
  · intro d hd
    rw [Finset.mem_singleton.mp hd]
    exact zero_lt_one
  · simp [closedDiskUnion]

private theorem isFiniteUnionOfClosedDisks_of_common_radius {K : Set ℂ}
    (hK : ∃ (s : Finset ℂ) (r : ℝ), 0 < r ∧ K = closedBall (0 : ℂ) 1 ∪ ⋃ c ∈ s, closedBall c r) :
    IsFiniteUnionOfClosedDisks K := by
  classical
  obtain ⟨s, r, hr, rfl⟩ := hK
  let q := s.image fun c ↦ (c, r)
  refine ⟨insert (0, 1) q, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact zero_lt_one
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hd
      exact hr
  · rw [closedDiskUnion_insert]
    congr 1
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨(c, r), Finset.mem_image.mpr ⟨c, hc, rfl⟩, hxc⟩
    · intro hx
      obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      exact mem_iUnion₂.mpr ⟨c, hc, hxd⟩

private theorem diskUnion_increment {A : Set ℂ}
    (hinc : ∀ C : Set ℂ, IsFiniteUnionOfClosedDisks C → IsConnected C →
      closedBall (0 : ℂ) 1 ⊆ C → ∀ (c : ℂ) (r : ℝ), 0 < r → (C ∩ closedBall c r).Nonempty →
      analyticCapacity (A ∪ (C ∪ closedBall c r)) + analyticCapacity C ≤
        analyticCapacity (A ∪ C) + analyticCapacity (C ∪ closedBall c r))
    (s : Finset (ℂ × ℝ)) :
    ∀ C : Set ℂ, IsFiniteUnionOfClosedDisks C → IsCompact C → IsConnected C →
      closedBall (0 : ℂ) 1 ⊆ C → (∀ d ∈ s, 0 < d.2) → IsConnected (C ∪ closedDiskUnion s) →
      analyticCapacity (A ∪ (C ∪ closedDiskUnion s)) + analyticCapacity C ≤
        analyticCapacity (A ∪ C) + analyticCapacity (C ∪ closedDiskUnion s) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro C hC hcC hconn hbase hrs htotal
    rcases s.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
    · simp [closedDiskUnion]
    let D := closedDiskUnion s
    have hDn : D.Nonempty := ⟨d.1, mem_iUnion₂.mpr ⟨d, hd, mem_closedBall_self (hrs d hd).le⟩⟩
    have hmeet := isPreconnected_closed_iff.mp htotal.isPreconnected C D hcC.isClosed
      (isCompact_closedDiskUnion s).isClosed Subset.rfl
      (hconn.nonempty.mono fun _ hx ↦ ⟨Or.inl hx, hx⟩)
      (hDn.mono fun _ hx ↦ ⟨Or.inr hx, hx⟩)
    obtain ⟨x, _, hxC, hxD⟩ := hmeet
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxD
    have hrp := hrs p hp
    have hCp : (C ∩ closedBall p.1 p.2).Nonempty := ⟨x, hxC, hxp⟩
    let C' := C ∪ closedBall p.1 p.2
    have he : C' ∪ closedDiskUnion (s.erase p) = C ∪ closedDiskUnion s := by
      have he' : closedDiskUnion s = closedBall p.1 p.2 ∪ closedDiskUnion (s.erase p) :=
        (congrArg closedDiskUnion (Finset.insert_erase hp)).symm.trans (closedDiskUnion_insert _ _)
      simp only [C', he', union_assoc]
    have hconn' : IsConnected C' := hconn.union hCp
      ((convex_closedBall p.1 p.2).isConnected ⟨p.1, mem_closedBall_self hrp.le⟩)
    have htail := ih (s.erase p) (Finset.erase_ssubset hp) C'
      (hC.union_closedBall hrp) (hcC.union (isCompact_closedBall _ _)) hconn'
      (hbase.trans subset_union_left) (fun q hq ↦ hrs q (Finset.mem_of_mem_erase hq)) (he.symm ▸ htotal)
    rw [he] at htail
    have hstep := hinc C hC hconn hbase p.1 p.2 hrp hCp
    change analyticCapacity (A ∪ C') + analyticCapacity C ≤
      analyticCapacity (A ∪ C) + analyticCapacity C' at hstep
    linarith only [hstep, htail]

/-- The common-disk inequality follows from comparing capacity increments
when one closed disk is adjoined to a connected finite union of closed disks. -/
theorem common_disk_capacity_of_single_disk_increment
    (hinc : ∀ A C : Set ℂ, IsFiniteUnionOfClosedDisks A → IsFiniteUnionOfClosedDisks C →
      IsConnected A → IsConnected C → closedBall (0 : ℂ) 1 ⊆ A → closedBall (0 : ℂ) 1 ⊆ C →
      ∀ (c : ℂ) (r : ℝ), 0 < r → (C ∩ closedBall c r).Nonempty →
        analyticCapacity (A ∪ (C ∪ closedBall c r)) + analyticCapacity C ≤
          analyticCapacity (A ∪ C) + analyticCapacity (C ∪ closedBall c r))
    {K L : Set ℂ} (hK : IsCompact K) (hcK : IsConnected K)
    (hL : IsCompact L) (hcL : IsConnected L) (hbase : closedBall (0 : ℂ) 1 ⊆ K ∩ L) :
    analyticCapacity (K ∪ L) + analyticCapacity (closedBall 0 1) ≤
      analyticCapacity K + analyticCapacity L := by
  apply common_disk_capacity_of_finite_disk_unions ?_ hK hcK hL hcL hbase
  intro A B hA hB hFA hFB
  let E := closedBall (0 : ℂ) 1
  have hEA : E ⊆ A := by
    obtain ⟨s, r, _, rfl⟩ := hFA
    exact subset_union_left
  have hEB : E ⊆ B := by
    obtain ⟨s, r, _, rfl⟩ := hFB
    exact subset_union_left
  obtain ⟨s, hs, he⟩ := isFiniteUnionOfClosedDisks_of_common_radius hFB
  have hE : E ∪ closedDiskUnion s = B := by
    rw [← he, union_eq_right.mpr hEB]
  have hFA' := isFiniteUnionOfClosedDisks_of_common_radius hFA
  have h := diskUnion_increment (fun C hC hcC hEC ↦ hinc A C hFA' hC hA hcC hEA hEC)
    s E unit_closedDisk_isFiniteUnion (isCompact_closedBall _ _)
    ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, mem_closedBall_self zero_le_one⟩)
    Subset.rfl hs (hE.symm ▸ hB)
  rwa [hE, union_eq_left.mpr hEA] at h

end HeTang
