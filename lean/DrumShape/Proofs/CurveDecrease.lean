-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.DiskGap

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Real

theorem length_decreases (h : FirstLength) (U : Set (Euc 2)) (T : ℝ)
    (hT : 0 < T) (D : ℝ → Set (Euc 2)) (hD : CurveFlow U T D) :
    ∀ s ∈ Icc 0 T, perimeter (D s) ≤ perimeter U := by
  obtain ⟨hfin, hcont, hvar⟩ := h U T hT D hD
  have hanti : AntitoneOn (fun u => (perimeter (D u)).toReal) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      obtain ⟨_, _, _, hd⟩ := hvar u hu
      exact hd.differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      obtain ⟨hi, hj, hz, hd⟩ := hvar u hu
      rw [hd.deriv]
      have hpoint (a k : ℝ) : k * (a - k) ≤ a * (a - k) := by
        rw [← sub_nonneg, ← sub_mul]
        exact mul_self_nonneg _
      have hle := integral_mono hi (hj.const_mul (averageCurvature (D u)))
        (fun x => hpoint (averageCurvature (D u)) (curvature (D u) x))
      rw [integral_const_mul, hz, mul_zero] at hle
      exact hle
  intro s hs
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  rw [← hD.1]
  exact (ENNReal.toReal_le_toReal (hfin s hs) (hfin 0 h0)).mp (hanti h0 hs hs.1)

end DrumShape
