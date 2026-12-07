module

public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.MetricSpace.Thickening

public section

namespace HeTang

open Function Metric Set Topology unitInterval

private theorem homotopic_of_close {G : Set ℂ} {a b : G} {γ : Path a b}
    {ε : ℝ}
    (hG : thickening ε (range fun t : I ↦ ((γ t : G) : ℂ)) ⊆ G)
    {η : Path a b} (hclose : dist γ.toContinuousMap η.toContinuousMap < ε) :
    γ.Homotopic η := by
  let F (s : I × I) : ℂ :=
    (γ s.2 : ℂ) + (s.1 : ℝ) • ((η s.2 : ℂ) - (γ s.2 : ℂ))
  have hmem (s : I × I) : F s ∈ G := by
    apply hG
    refine mem_thickening_iff.mpr ⟨γ s.2, mem_range_self s.2, ?_⟩
    have ht : |(s.1 : ℝ)| ≤ 1 := by rw [abs_of_nonneg s.1.property.1]; exact s.1.property.2
    have hdist := (ContinuousMap.dist_apply_le_dist (f := γ.toContinuousMap)
      (g := η.toContinuousMap) s.2).trans_lt hclose
    calc
      dist (F s) (γ s.2 : ℂ) = |(s.1 : ℝ)| * ‖(η s.2 : ℂ) - (γ s.2 : ℂ)‖ := by
        rw [dist_eq_norm, show F s - (γ s.2 : ℂ) =
          (s.1 : ℝ) • ((η s.2 : ℂ) - (γ s.2 : ℂ)) by simp [F],
          norm_smul, Real.norm_eq_abs]
      _ ≤ dist ((η s.2 : G) : ℂ) (γ s.2 : ℂ) := by
        rw [dist_eq_norm]
        exact mul_le_of_le_one_left (norm_nonneg _) ht
      _ < ε := by simpa [Subtype.dist_eq, dist_comm] using hdist
  have hγ : Continuous (fun s : I × I ↦ (γ s.2 : ℂ)) :=
    continuous_subtype_val.comp (γ.continuous.comp continuous_snd)
  have hη : Continuous (fun s : I × I ↦ (η s.2 : ℂ)) :=
    continuous_subtype_val.comp (η.continuous.comp continuous_snd)
  have hcont : Continuous F :=
    hγ.add ((continuous_subtype_val.comp continuous_fst).smul (hη.sub hγ))
  refine ⟨{ toFun := fun s ↦ ⟨F s, hmem s⟩
            continuous_toFun := hcont.subtype_mk hmem
            map_zero_left := fun t ↦ Subtype.ext (by simp [F])
            map_one_left := fun t ↦ Subtype.ext (by simp [F])
            prop' := ?_ }⟩
  intro t s hs
  rcases mem_insert_iff.mp hs with rfl | hs
  · exact Subtype.ext (by simp [F])
  · have hs' : s = 1 := mem_singleton_iff.mp hs
    subst s
    exact Subtype.ext (by simp [F])

/-- In an open subset of the plane there are at most countably many
homotopy classes of paths with any fixed endpoints. A class is open in
the compact-open topology, since sufficiently close paths are joined
by the straight-line homotopy. -/
theorem countable_path_homotopy_quotient {G : Set ℂ} (hG : IsOpen G) (a b : G) :
    Countable (Path.Homotopic.Quotient a b) := by
  classical
  let toMap : Path a b → C(I, G) := Path.toContinuousMap
  have hEmbed : IsEmbedding toMap :=
    ⟨⟨rfl⟩, fun _ _ h ↦ Path.ext (congrArg (fun c : C(I, G) ↦ (c : I → G)) h)⟩
  let _ : SecondCountableTopology (Path a b) := hEmbed.secondCountableTopology
  let q : Path a b → Path.Homotopic.Quotient a b := Path.Homotopic.Quotient.mk
  let A (c : Path.Homotopic.Quotient a b) : Set (Path a b) := q ⁻¹' {c}
  have hAopen (c : Path.Homotopic.Quotient a b) : IsOpen (A c) := by
    rw [isOpen_iff_mem_nhds]
    intro γ hγ
    have hcurve : Continuous (fun t : I ↦ (γ t : ℂ)) :=
      continuous_subtype_val.comp γ.continuous
    obtain ⟨ε, hε, hsub⟩ := (isCompact_range hcurve).exists_thickening_subset_open hG
      (range_subset_iff.mpr fun t ↦ (γ t).property)
    refine Filter.mem_of_superset
      (hEmbed.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (toMap γ) hε)) ?_
    intro η hη
    have hd : dist γ.toContinuousMap η.toContinuousMap < ε := by
      simpa [dist_comm, toMap] using (mem_ball.mp hη)
    have he := Path.Homotopic.Quotient.eq.mpr (homotopic_of_close hsub hd)
    exact he.symm.trans hγ
  have hd : Pairwise (Disjoint on A) := by
    intro c d hcd
    exact disjoint_left.mpr fun γ hγ hγ' ↦ hcd (hγ.symm.trans hγ')
  refine hd.countable_of_isOpen_disjoint hAopen ?_
  intro c
  induction c using Path.Homotopic.Quotient.ind with
  | mk γ => exact ⟨γ, rfl⟩

/-- A covering of a second-countable space with countable fibers is second
countable, by taking a countable subcover of evenly covered neighborhoods. -/
theorem secondCountableTopology_of_isCoveringMap {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] [SecondCountableTopology X]
    {f : E → X} (hf : IsCoveringMap f) (hcount : ∀ x, Countable ↥(f ⁻¹' {x})) :
    SecondCountableTopology E := by
  choose U hmem ho hpre e he using fun x ↦ (hf x).2
  obtain ⟨S, hS, hcover⟩ := isLindelof_univ.elim_countable_subcover U ho
    (fun x _ ↦ mem_iUnion_of_mem x (hmem x))
  let _ : Countable S := hS.to_subtype
  let _ (x : S) : SecondCountableTopology ↥(f ⁻¹' U x) := by
    let _ : DiscreteTopology ↥(f ⁻¹' {(x : X)}) := (hf x).1
    let _ : Countable ↥(f ⁻¹' {(x : X)}) := hcount x
    exact (e x).isEmbedding.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := fun x : S ↦ f ⁻¹' U x)
    (fun x ↦ hpre x) (eq_univ_of_forall ?_)
  intro a
  obtain ⟨x, hx, ha⟩ := mem_iUnion₂.mp (hcover (mem_univ (f a)))
  exact mem_iUnion_of_mem ⟨x, hx⟩ ha

end HeTang
