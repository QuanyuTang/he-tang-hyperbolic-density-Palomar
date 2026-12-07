module

public import HeTang.Capacity
import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

namespace HeTang

open Bornology Filter Metric Set Topology

/-- Inverting each unbounded complementary component makes its closure
meet zero. The inverted spherical complement is therefore connected. -/
theorem isConnected_invertedComplement_of_unbounded {G : Set ℂ}
    (hzero : 0 ∈ G) (hproper : Gᶜ.Nonempty)
    (hunbounded : ∀ w ∉ G, ¬ IsBounded (connectedComponentIn Gᶜ w)) :
    IsConnected (invertedComplement G) := by
  let C (w : ↥(Gᶜ)) : Set ℂ := (fun y : ℂ ↦ y⁻¹) '' connectedComponentIn Gᶜ w
  have h₀ (w : ↥(Gᶜ)) : 0 ∈ closure (C w) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hu := hunbounded w w.property
    rw [isBounded_iff_forall_norm_le] at hu
    have hlarge : ∃ y ∈ connectedComponentIn Gᶜ (w : ℂ), ε⁻¹ < ‖y‖ := by
      by_contra! h
      exact hu ⟨ε⁻¹, h⟩
    obtain ⟨y, hy, hybig⟩ := hlarge
    refine ⟨y⁻¹, mem_image_of_mem _ hy, ?_⟩
    rw [dist_zero_left, norm_inv]
    have hypos : 0 < ‖y‖ := (inv_pos.mpr hε).trans hybig
    simpa using (inv_lt_inv₀ hypos (inv_pos.mpr hε)).mpr hybig
  have hC (w : ↥(Gᶜ)) : IsPreconnected (insert 0 (C w)) := by
    have hinv : ContinuousOn (fun y : ℂ ↦ y⁻¹) ({0} : Set ℂ)ᶜ := continuousOn_inv₀
    have hpre : IsPreconnected (C w) :=
      isPreconnected_connectedComponentIn.image _
        (hinv.mono fun y hy ↦ mem_compl_singleton_iff.mpr
          fun h ↦ (connectedComponentIn_subset _ _ hy) (h ▸ hzero))
    refine hpre.subset_closure (subset_insert _ _) ?_
    exact insert_subset_iff.mpr ⟨h₀ w, subset_closure⟩
  refine ⟨⟨0, zero_mem_invertedComplement G⟩, ?_⟩
  have hEq : invertedComplement G = ⋃ w : ↥(Gᶜ), insert 0 (C w) := by
    ext y
    constructor
    · intro hy
      rcases mem_insert_iff.mp hy with rfl | hy
      · obtain ⟨w, hw⟩ := hproper
        exact mem_iUnion.mpr ⟨⟨w, hw⟩, mem_insert _ _⟩
      · refine mem_iUnion.mpr ⟨⟨y⁻¹, hy⟩, mem_insert_of_mem _ ?_⟩
        exact ⟨y⁻¹, mem_connectedComponentIn hy, inv_inv y⟩
    · intro hy
      obtain ⟨w, hw⟩ := mem_iUnion.mp hy
      rcases mem_insert_iff.mp hw with rfl | ⟨v, hv, rfl⟩
      · exact zero_mem_invertedComplement G
      · apply mem_insert_of_mem
        simpa using (connectedComponentIn_subset _ _ hv : v ∉ G)
  rw [hEq]
  exact isPreconnected_iUnion ⟨0, mem_iInter.mpr fun _ ↦ mem_insert _ _⟩ hC

theorem frontier_connectedComponentIn_disjoint {O : Set ℂ}
    (hO : IsOpen O) {w : ℂ} (hw : w ∈ O) :
    frontier (connectedComponentIn O w) ⊆ Oᶜ := by
  intro b hb hbO
  have hclosure : b ∈ closure (connectedComponentIn O w) := hb.1
  have hs : (⟨b, hbO⟩ : O) ∈ connectedComponent (⟨w, hw⟩ : O) := by
    rw [← isClosed_connectedComponent.closure_eq, closure_subtype,
      ← connectedComponentIn_eq_image hw]
    exact hclosure
  have hmem : b ∈ connectedComponentIn O w := by
    rw [connectedComponentIn_eq_image hw]
    exact mem_image_of_mem Subtype.val hs
  exact hb.2 ((hO.connectedComponentIn).interior_eq.symm ▸ hmem)

private theorem isConnected_punctured_unitDisk : IsConnected (unitDisk \ ({0} : Set ℂ)) := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  have hs := isConnected_sphere hrank (0 : ℂ) (show 0 ≤ (1 : ℝ) by positivity)
  have hI : IsConnected (Ioo (0 : ℝ) 1) := (convex_Ioo 0 1).isConnected ⟨1 / 2, by norm_num⟩
  let f (w : ℂ × ℝ) : ℂ := w.2 • w.1
  have hc : Continuous f := continuous_snd.smul continuous_fst
  have he : f '' (sphere (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) = unitDisk \ ({0} : Set ℂ) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
      have hn : ‖t • w‖ = t := by
        have hw' : ‖w‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hw
        rw [norm_smul, Real.norm_of_nonneg ht.1.le, hw', mul_one]
      refine ⟨?_, mem_compl_singleton_iff.mpr (norm_pos_iff.mp (hn.symm ▸ ht.1))⟩
      change t • w ∈ ball (0 : ℂ) 1
      rw [mem_ball, dist_zero_right, hn]
      exact ht.2
    · rintro x ⟨hx, hx₀⟩
      have hp : 0 < ‖x‖ := norm_pos_iff.mpr (mem_compl_singleton_iff.mp hx₀)
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, hp, ?_⟩, ?_⟩
      · change ‖x‖⁻¹ • x ∈ sphere (0 : ℂ) 1
        rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
          inv_mul_cancel₀ hp.ne']
      · simpa [unitDisk, mem_ball, dist_zero_right] using hx
      · change ‖x‖ • (‖x‖⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  exact he ▸ (hs.prod hI).image f hc.continuousOn

private theorem isConnected_sdiff_zero_of_unitDisk {K : Set ℂ} (hK : IsConnected K)
    (hbase : unitDisk ⊆ K) : IsConnected (K \ ({0} : Set ℂ)) := by
  let P := unitDisk \ ({0} : Set ℂ)
  let L := K \ ({0} : Set ℂ)
  have hP : P ⊆ L := fun _ hx ↦ ⟨hbase hx.1, hx.2⟩
  have hzero : (0 : ℂ) ∈ closure P := Metric.mem_closure_iff.mpr fun ε hε ↦ by
    let t : ℝ := min (ε / 2) (1 / 2)
    have ht : 0 < t := lt_min (half_pos hε) (by norm_num)
    have hts : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hte : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    refine ⟨(t : ℂ), ⟨?_, ?_⟩, ?_⟩
    · simpa [unitDisk, mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.le] using hts
    · exact mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr ht.ne')
    · simpa [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg ht.le] using hte
  refine ⟨isConnected_punctured_unitDisk.nonempty.mono hP, isPreconnected_closed_iff.mpr ?_⟩
  intro A B hA hB hsub hLA hLB
  by_contra hdis
  have hcut (E F : Set ℂ) (hE : IsClosed E) (hF : IsClosed F) (hL : L ⊆ E ∪ F)
      (hLE : (L ∩ E).Nonempty) (hLF : (L ∩ F).Nonempty)
      (hd : ¬ (L ∩ (E ∩ F)).Nonempty) (hPE : P ⊆ E) : False := by
    have h₀E : (0 : ℂ) ∈ E := closure_minimal hPE hE hzero
    have hdiskE : unitDisk ⊆ E := by
      intro x hx
      by_cases hx₀ : x = 0
      · exact hx₀.symm ▸ h₀E
      · exact hPE ⟨hx, mem_compl_singleton_iff.mpr hx₀⟩
    have hKsub : K ⊆ E ∪ (F \ unitDisk) := by
      intro x hx
      by_cases hxD : x ∈ unitDisk
      · exact Or.inl (hdiskE hxD)
      · have hx₀ : x ≠ 0 := fun he ↦ hxD (he.symm ▸ zero_mem_unitDisk)
        exact (hL ⟨hx, mem_compl_singleton_iff.mpr hx₀⟩).imp id fun hxF ↦ ⟨hxF, hxD⟩
    have hKE : (K ∩ E).Nonempty := hLE.mono fun _ hx ↦ ⟨hx.1.1, hx.2⟩
    have hKF : (K ∩ (F \ unitDisk)).Nonempty := hLF.mono fun x hx ↦
      ⟨hx.1.1, hx.2, fun hxD ↦ hd ⟨x, hx.1, hdiskE hxD, hx.2⟩⟩
    obtain ⟨x, hxK, hxE, hxF, hxD⟩ := isPreconnected_closed_iff.mp hK.isPreconnected E
      (F \ unitDisk) hE (hF.sdiff isOpen_ball) hKsub hKE hKF
    exact hd ⟨x, ⟨hxK, mem_compl_singleton_iff.mpr (fun he ↦ hxD (he.symm ▸ zero_mem_unitDisk))⟩,
      hxE, hxF⟩
  by_cases hPA : (P ∩ A).Nonempty
  · have hPB : ¬ (P ∩ B).Nonempty := fun h ↦ hdis
      ((isPreconnected_closed_iff.mp isConnected_punctured_unitDisk.isPreconnected A B hA hB
        (hP.trans hsub) hPA h).mono fun _ hx ↦ ⟨hP hx.1, hx.2⟩)
    exact hcut A B hA hB hsub hLA hLB hdis (fun x hx ↦
      (hsub (hP hx)).resolve_right fun hxB ↦ hPB ⟨x, hx, hxB⟩)
  · exact hcut B A hB hA (by simpa only [union_comm] using hsub) hLB hLA
      (by simpa only [inter_comm B A] using hdis) (fun x hx ↦
        (hsub (hP hx)).resolve_left fun hxA ↦ hPA ⟨x, hx, hxA⟩)

/-- Inverting the unbounded exterior of a continuum containing the closed
unit disk gives a plane domain with unbounded complementary components. -/
theorem unbounded_complement_inverted_exterior {K : Set ℂ} (hK : IsCompact K)
    (hconn : IsConnected K) (hbase : closedBall (0 : ℂ) 1 ⊆ K) :
    ∀ w ∉ connectedComponentIn (invertedComplement K) 0,
      ¬ IsBounded (connectedComponentIn (connectedComponentIn (invertedComplement K) 0)ᶜ w) := by
  let E := invertedComplement K
  let U := connectedComponentIn E 0
  have hE : IsOpen E := isOpen_invertedComplement hK
  have hU : IsOpen U := hE.connectedComponentIn
  have hEsub : E ⊆ unitDisk := by
    simpa only [← invertedComplement_unitDisk, invertedComplement_invertedComplement zero_mem_unitDisk]
      using invertedComplement_anti hbase
  have hEcEq : Eᶜ = (fun w : ℂ ↦ w⁻¹) '' (K \ ({0} : Set ℂ)) := by
    ext x
    simp only [E, invertedComplement, mem_compl_iff, mem_insert_iff, mem_ofPred_eq, not_or, not_not]
    constructor
    · rintro ⟨hx, hxK⟩
      exact ⟨x⁻¹, ⟨hxK, mem_compl_singleton_iff.mpr (inv_ne_zero hx)⟩, inv_inv x⟩
    · rintro ⟨w, ⟨hwK, hw⟩, rfl⟩
      exact ⟨inv_ne_zero (mem_compl_singleton_iff.mp hw), by simpa using hwK⟩
  have hEc : IsConnected Eᶜ := hEcEq ▸ (isConnected_sdiff_zero_of_unitDisk hconn
    (ball_subset_closedBall.trans hbase)).image _ (continuousOn_inv₀.mono (sdiff_subset_compl _ _))
  have hEunbounded : ¬ IsBounded Eᶜ := by
    intro hb
    have hu : IsBounded (univ : Set ℂ) := by
      simpa only [union_compl_self] using (isBounded_ball.subset hEsub).union hb
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hu
    have hr := hR ((max R 0 + 1 : ℝ) : ℂ) (mem_univ _)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hr
    linarith [le_max_left R 0]
  have hstep {b : ℂ} (hb : b ∈ Eᶜ) : ¬ IsBounded (connectedComponentIn Uᶜ b) := fun h ↦
    hEunbounded (h.subset (hEc.isPreconnected.subset_connectedComponentIn hb
      (compl_subset_compl.mpr (connectedComponentIn_subset E 0))))
  intro w hw
  by_cases hwE : w ∈ E
  · let W := connectedComponentIn E w
    have hwW : w ∈ W := mem_connectedComponentIn hwE
    have hWU : W ⊆ Uᶜ := by
      intro x hx hxU
      have heq : U = W := (connectedComponentIn_eq hxU).trans (connectedComponentIn_eq hx).symm
      exact hw (show w ∈ U by rwa [heq])
    have hone : (1 : ℂ) ∉ unitDisk := by simp [unitDisk, mem_ball, dist_zero_right]
    have hproper : W ≠ univ := by
      intro he
      have hw₁ : (1 : ℂ) ∈ W := by rw [he]; exact mem_univ _
      exact hone (hEsub (connectedComponentIn_subset E w hw₁))
    obtain ⟨b, hb⟩ := nonempty_frontier_iff.mpr ⟨⟨w, hwW⟩, hproper⟩
    have hbE := frontier_connectedComponentIn_disjoint hE hwE hb
    have hbC := isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure hwW) (closure_minimal hWU hU.isClosed_compl) hb.1
    rw [connectedComponentIn_eq hbC]
    exact hstep hbE
  · exact hstep hwE

/-- A boundary point of the new exterior that lies in the old exterior is
on the circle of the added disk. Locally, membership in the new inverted
complement is determined by the side of that circle. -/
theorem inverted_exterior_frontier_disk {K : Set ℂ} {c w : ℂ} {r : ℝ} (hK : IsCompact K)
    (hw : w ∈ frontier (connectedComponentIn (invertedComplement (K ∪ closedBall c r)) 0))
    (h₀ : w ∈ connectedComponentIn (invertedComplement K) 0) :
    w ≠ 0 ∧ w⁻¹ ∈ sphere c r ∧ ∀ᶠ z in 𝓝 w,
      z ∈ invertedComplement (K ∪ closedBall c r) ↔ r < dist z⁻¹ c := by
  classical
  let E := invertedComplement (K ∪ closedBall c r)
  have hE : IsOpen E := isOpen_invertedComplement (hK.union (isCompact_closedBall _ _))
  have hwE : w ∉ E := frontier_connectedComponentIn_disjoint hE (zero_mem_invertedComplement _) hw
  have hwn : w ≠ 0 := fun he ↦ hwE (mem_insert_iff.mpr (Or.inl he))
  have hwK : w⁻¹ ∈ K ∪ closedBall c r := not_not.mp fun h ↦ hwE (mem_insert_of_mem _ h)
  have hnotK : w⁻¹ ∉ K :=
    (mem_insert_iff.mp (connectedComponentIn_subset _ _ h₀)).resolve_left hwn
  have hwD : w⁻¹ ∈ closedBall c r := hwK.resolve_left hnotK
  have hneighborhood : ∀ᶠ z in 𝓝 w, z ≠ 0 :=
    isClosed_singleton.isOpen_compl.mem_nhds (mem_compl_singleton_iff.mpr hwn)
  refine ⟨hwn, mem_sphere.mpr (le_antisymm (mem_closedBall.mp hwD) ?_), ?_⟩
  · by_contra! h
    have hball : (fun z : ℂ ↦ z⁻¹) ⁻¹' ball c r ∈ 𝓝 w :=
      (continuousAt_inv₀ hwn).preimage_mem_nhds (isOpen_ball.mem_nhds h)
    obtain ⟨z, ⟨hzne, hzball⟩, hzG⟩ :=
      (mem_closure_iff_nhds.mp hw.1) _ (Filter.inter_mem hneighborhood hball)
    have hzE := (mem_insert_iff.mp (connectedComponentIn_subset _ _ hzG)).resolve_left hzne
    exact hzE (Or.inr (ball_subset_closedBall hzball))
  · have hnear : ∀ᶠ z in 𝓝 w, z ∈ invertedComplement K := (isOpen_invertedComplement hK).mem_nhds
      (connectedComponentIn_subset _ _ h₀)
    filter_upwards [hneighborhood, hnear] with z hzne hzK
    have hnot : z⁻¹ ∉ K := (mem_insert_iff.mp hzK).resolve_left hzne
    simp only [invertedComplement, mem_insert_iff, hzne, false_or, mem_ofPred_eq,
      mem_union, not_or, hnot, not_false_eq_true, true_and, mem_closedBall, not_le]

/-- Passing to an intersection component preserves the condition that every
finite complementary component is unbounded. -/
theorem unbounded_complement_component_inter {G₁ G₂ : Set ℂ} (h₁ : IsOpen G₁)
    (h₂ : IsOpen G₂) (hproper : (G₁ ∩ G₂)ᶜ.Nonempty) (z : ℂ)
    (hu₁ : ∀ w ∉ G₁, ¬ IsBounded (connectedComponentIn G₁ᶜ w))
    (hu₂ : ∀ w ∉ G₂, ¬ IsBounded (connectedComponentIn G₂ᶜ w)) :
    ∀ w ∉ connectedComponentIn (G₁ ∩ G₂) z,
      ¬ IsBounded (connectedComponentIn (connectedComponentIn (G₁ ∩ G₂) z)ᶜ w) := by
  let O := G₁ ∩ G₂
  let U := connectedComponentIn O z
  have hO : IsOpen O := h₁.inter h₂
  have hU : IsOpen U := hO.connectedComponentIn
  have hc {b : ℂ} (hb : b ∈ Oᶜ) : ¬ IsBounded (connectedComponentIn Uᶜ b) := by
    rw [show Oᶜ = G₁ᶜ ∪ G₂ᶜ from compl_inter G₁ G₂] at hb
    rcases hb with hb | hb
    · exact fun h ↦ hu₁ b hb
        (h.subset (connectedComponentIn_mono b
          (compl_subset_compl.mpr ((connectedComponentIn_subset O z).trans inter_subset_left))))
    · exact fun h ↦ hu₂ b hb
        (h.subset (connectedComponentIn_mono b
          (compl_subset_compl.mpr ((connectedComponentIn_subset O z).trans inter_subset_right))))
  intro w hw
  by_cases hwO : w ∈ O
  · let W := connectedComponentIn O w
    have hwW : w ∈ W := mem_connectedComponentIn hwO
    have hWO : W ⊆ O := connectedComponentIn_subset O w
    have hWU : W ⊆ Uᶜ := by
      intro x hx hxU
      have heq : U = W := (connectedComponentIn_eq hxU).trans (connectedComponentIn_eq hx).symm
      apply hw
      change w ∈ U
      rwa [heq]
    have hproperW : W ≠ univ := by
      obtain ⟨b, hb⟩ := hproper
      exact fun heq ↦ hb (hWO (heq.symm ▸ mem_univ b))
    obtain ⟨b, hb⟩ := nonempty_frontier_iff.mpr ⟨⟨w, hwW⟩, hproperW⟩
    have hbO := frontier_connectedComponentIn_disjoint hO hwO hb
    have hclWU : closure W ⊆ Uᶜ := closure_minimal hWU hU.isClosed_compl
    have hclW : IsPreconnected (closure W) := isPreconnected_connectedComponentIn.closure
    have hbC : b ∈ connectedComponentIn Uᶜ w :=
      hclW.subset_connectedComponentIn (subset_closure hwW) hclWU hb.1
    rw [connectedComponentIn_eq hbC]
    exact hc hbO
  · exact hc hwO

end HeTang
