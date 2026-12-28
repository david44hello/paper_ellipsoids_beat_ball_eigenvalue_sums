-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Extraction

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem large_domains (hd : 2 ≤ d) (h : LeadingBall d) : LargeCubes d := by
  intro family σ hσ
  apply le_of_tendsto (h σ hσ)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact le_csSup (ratio_bounded (by omega) family hσ)
    ⟨_,family_dilate (family_nonempty d family) hr,rfl⟩

end DrumShape
