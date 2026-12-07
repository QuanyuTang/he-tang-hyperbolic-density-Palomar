module

public import RiemannDynamics.Uniformization.Perron.PathCover

@[expose] public section

open Filter RiemannDynamics Topology
open scoped ContDiff Manifold

namespace HeTangPrerequisites

/-- The coordinate argument for the covering projection follows the
projection calculation in RiemannDynamics' Fuchsian uniformization. -/
theorem contMDiff_pathCoverProj {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ω M] (z : M) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (pathCoverProj z) := by
  intro x
  obtain ⟨e, he, f, hf, hx, hfx, hx₁, hcomm⟩ := exists_charts_pathCoverProj_comm z x
  have heloc := contMDiffAt_of_mem_maximalAtlas he hx
  have hef : e x ∈ f.target := by rw [← hcomm x hx]; exact f.map_source hfx
  have hfloc := contMDiffAt_symm_of_mem_maximalAtlas hf hef
  refine (hfloc.comp x heloc).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  change pathCoverProj z y = f.symm (e y)
  rw [← hcomm y hy, f.left_inv (hx₁ y hy)]

end HeTangPrerequisites
