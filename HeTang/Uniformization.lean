module

public import HeTang.LocalInverse
public import HeTang.DiskCoordinate
import HeTang.Prerequisites.PlanarComplement
import HeTang.Prerequisites.PlanarUniformization

public section

namespace HeTang

open Metric Set TopologicalSpace

/-- A hyperbolic plane domain has a pointed holomorphic disk cover. -/
theorem nonempty_pointedDiskCover {H : Set ℂ} {z : ℂ} (hH : IsHyperbolicDomain H) (hz : z ∈ H) :
    Nonempty (PointedDiskCover H z) := by
  rcases hH with ⟨ho, hc, a, ha, b, hb, hab⟩
  let U : Opens ℂ := ⟨H, ho⟩
  obtain ⟨f, hf, hmap, hf₀, hcov⟩ := HeTangPrerequisites.exists_pointed_disk_cover U hc ⟨z, hz⟩ a b ha hb hab
  exact ⟨PointedDiskCover.of_isCoveringMap ho hf hmap hf₀ hcov⟩

/-- A connected compact set containing the unit disk has a centered Riemann
coordinate on its inverted exterior. -/
theorem nonempty_centeredDiskCoordinate_invertedExterior {K : Set ℂ} (hK : IsCompact K)
    (hc : IsConnected K) (hbase : closedBall (0 : ℂ) 1 ⊆ K) :
    Nonempty (CenteredDiskCoordinate (invertedExterior K) 0) := by
  let U := invertedExterior K
  have ho : IsOpen U := isOpen_invertedExterior hK
  have hcU : IsConnected U := isConnected_invertedExterior K
  have hsub : U ⊆ unitDisk := invertedExterior_subset_unitDisk hbase
  have h₁ : (1 : ℂ) ∉ U := fun h ↦ by simpa [unitDisk, mem_ball, dist_zero_right] using hsub h
  have h₂ : (-1 : ℂ) ∉ U := fun h ↦ by simpa [unitDisk, mem_ball, dist_zero_right] using hsub h
  have hproper : U ≠ univ := fun h ↦ h₁ (h.symm ▸ mem_univ (1 : ℂ))
  have hU : IsHyperbolicDomain U := ⟨ho, hcU, 1, h₁, -1, h₂, by norm_num⟩
  obtain ⟨p⟩ := nonempty_pointedDiskCover hU (zero_mem_invertedExterior K)
  exact p.nonempty_centeredDiskCoordinate ho
    ((HeTangPrerequisites.planar_complement_criterion ho hcU hproper).mpr
      (unbounded_complement_inverted_exterior hK hc hbase))

end HeTang
