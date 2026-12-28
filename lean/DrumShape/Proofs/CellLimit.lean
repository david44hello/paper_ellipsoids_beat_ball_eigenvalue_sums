-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Brownian
public import DrumShape.Proofs.CellValue

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Classical

theorem heat_diagonal (hd : 1 ≤ d) : HeatDiagonal (heatOn (d := d)) := by
  refine ⟨?_,?_,?_⟩
  · intro U ho hb hn
    exact ⟨positive_fundamental ⟨hd,ho,hb,hn⟩,fun _ ht =>
      (HeatDomain.heatTrace_eq_integral hd ho hb.measure_lt_top.ne ht).symm⟩
  · intro U _ _ _ x hx
    exact HeatDomain.kernel_supported fun h => hx h.1
  intro U ho t _ x
  refine (HeatDomain.tendsto_kernel ho t x x).congr fun n => ?_
  exact (HeatDomain.kernel_of_bounded (HeatDomain.section_open ho n)
    (HeatDomain.section_bounded U n) t x x).symm

end DrumShape
