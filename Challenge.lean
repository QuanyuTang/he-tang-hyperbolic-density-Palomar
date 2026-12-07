module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Ambient additive inequality for Poincaré densities

Let `H` be a hyperbolic domain in the complex plane and let `D₁` and `D₂`
be simply connected subdomains of `H`. At a point `z` in their intersection,
let `U` be the component of the intersection containing `z`. Then the sum
of the Poincaré densities of `U` and `H` at `z` is at most the sum of the
densities of `D₁` and `D₂` at `z`.
-/

@[expose] public section

namespace HeTang

open Metric Set

/-- The open unit disk in the complex plane. -/
abbrev unitDisk : Set ℂ := ball 0 1

/-- A nonempty connected open plane domain omitting two distinct finite points. -/
def IsHyperbolicDomain (G : Set ℂ) : Prop :=
  IsOpen G ∧ IsConnected G ∧ Gᶜ.Nontrivial

/-- The derivative norms at the origin of holomorphic disks centered at `z`. -/
def diskDerivativeNorms (G : Set ℂ) (z : ℂ) : Set ℝ :=
  {r | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f unitDisk ∧
    MapsTo f unitDisk G ∧ f 0 = z ∧ r = ‖deriv f 0‖}

/-- The reciprocals of the positive norms in `diskDerivativeNorms G z`. -/
def inverseDiskDerivativeNorms (G : Set ℂ) (z : ℂ) : Set ℝ :=
  (fun r : ℝ ↦ r⁻¹) '' (diskDerivativeNorms G z ∩ Ioi 0)

/-- The Poincaré density in the normalization that gives value one at the
origin of the unit disk. This is its infinitesimal Kobayashi expression. -/
noncomputable def hyperbolicDensity (G : Set ℂ) (z : ℂ) : ℝ :=
  sInf (inverseDiskDerivativeNorms G z)

/-- The ambient additive inequality at a point of the intersection of two
simply connected subdomains of a hyperbolic plane domain. -/
theorem ambient_additive {H D₁ D₂ : Set ℂ} {z : ℂ} (hH : IsHyperbolicDomain H)
    (ho₁ : IsOpen D₁) (ho₂ : IsOpen D₂) (hsc₁ : SimplyConnectedSpace D₁)
    (hsc₂ : SimplyConnectedSpace D₂) (hsub₁ : D₁ ⊆ H) (hsub₂ : D₂ ⊆ H)
    (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂) :
    hyperbolicDensity (connectedComponentIn (D₁ ∩ D₂) z) z + hyperbolicDensity H z ≤
      hyperbolicDensity D₁ z + hyperbolicDensity D₂ z := by
  sorry

end HeTang
