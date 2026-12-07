module

public import HeTang.Reduction
import HeTang.DiskVariation
import HeTang.Prerequisites.PlanarComplement
import HeTang.Uniformization

public section

namespace HeTang

open Set

/-- The ambient additive inequality for the Poincaré densities of two simply
connected subdomains of a hyperbolic plane domain. -/
theorem ambient_additive {H D₁ D₂ : Set ℂ} {z : ℂ} (hH : IsHyperbolicDomain H)
    (ho₁ : IsOpen D₁) (ho₂ : IsOpen D₂) (hsc₁ : SimplyConnectedSpace D₁)
    (hsc₂ : SimplyConnectedSpace D₂) (hsub₁ : D₁ ⊆ H) (hsub₂ : D₂ ⊆ H)
    (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂) :
    hyperbolicDensity (connectedComponentIn (D₁ ∩ D₂) z) z + hyperbolicDensity H z ≤
      hyperbolicDensity D₁ z + hyperbolicDensity D₂ z :=
  ambient_additive_of_uniformization_complement_and_capacity
    (fun _ _ hG hw ↦ nonempty_pointedDiskCover hG hw)
    (fun _ ho hc hp ↦ HeTangPrerequisites.planar_complement_criterion ho hc hp)
    (fun _ _ hc₁ hn₁ hc₂ hn₂ hbase ↦
      common_disk_capacity_of_single_disk_increment
        (fun _ _ hA hC hcA hcC hbA hbC _ _ hr hmeet ↦
          single_disk_increment_of_exterior_coordinates
            (fun _ hK hc hb ↦ nonempty_centeredDiskCoordinate_invertedExterior hK hc hb)
            hA hC hcA hcC hbA hbC hr hmeet)
        hc₁ hn₁ hc₂ hn₂ hbase)
    hH ho₁ ho₂ hsc₁ hsc₂ hsub₁ hsub₂ hz₁ hz₂

end HeTang
