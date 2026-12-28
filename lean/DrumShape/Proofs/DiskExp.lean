-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.DiskVariation

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Asymptotics

/-- The expansion of the first ten eigenvalues for the normalized disk family. -/
def ClusterExpansion (s : DiskLevels) : Prop :=
  (fun t => sumEig (disk t) 10 - sumEig (ball 2) 10 - s.quadratic * t^2)
    =O[𝓝 0] (fun t : ℝ => t^3)

def DiskRieszExpansion (s : DiskLevels) : Prop :=
  ∀ γ ∈ Ioc (0:ℝ) 1, ∀ E, TenthGap (ball 2) E →
    (fun t => riesz (disk t) γ E - riesz (ball 2) γ E - s.coeff γ E * t^2)
      =O[𝓝 0] (fun t : ℝ => t^3)

def DiskVelocityExpansion (s : DiskLevels) : Prop :=
  ∀ γ ∈ Ioc (0:ℝ) 1, ∀ E, TenthGap (ball 2) E →
    ∃ v : ℝ → ℝ, (∀ᶠ t in 𝓝[≠] (0:ℝ), FlowRate (disk t) γ E (v t)) ∧
      (fun t => -v t - (16 * s.coeff γ E) * t^2) =O[𝓝 0] (fun t : ℝ => t^3)

end DrumShape
