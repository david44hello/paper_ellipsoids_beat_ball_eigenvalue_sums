-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Compact

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem enhanced_average (hd : 2 ≤ d) (hS : SphereArea d)
    (hm : MeansUpperOne d) (hu : MeansAbove d)
    (hex : ProfileExtraction d) {C : ℝ} (hC : 0 < C)
    (hi : QuantitativeIso d C) (h2 : ShapesTwoLower d) : EnhancedAverage d := by
  let b := min (isoGain d C/2) (1/16)
  have hg := isoGain_pos hd hC
  have hb : 0 < b := lt_min (half_pos hg) (by norm_num)
  have hb' : b < isoGain d C := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨b,hb,min_le_right _ _,?_⟩
  intro δ hδ
  have hd0 := hδ.1
  have hδ2 := sq_pos_of_pos hd0
  have hw : 0 < weylConst 2 (d-1) / 4 := div_pos (weylConst_pos (by norm_num) _) (by norm_num)
  have hP := ballArea_pos (by omega) hS
  let M := weylConst 2 (d-1) / 4 * ballArea d * (1+b*δ^2)
  have hM : M < weylConst 2 (d-1) / 4 * ballArea d * (1+isoGain d C*δ^2) :=
    mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_right hb' hδ2) _)
      (mul_pos hw hP)
  obtain ⟨c,hc,hY⟩ := coercive_above hd (by norm_num : (1:ℝ) ≤ 2) hu
  have ht := eventual_cost hd hm hex hC hi hw hc hY h2 ⟨hδ.1.le,hδ.2⟩ hM
  filter_upwards [(cutoff_atTop (d := d) (by omega)).eventually ht,eventually_gt_atTop 0]
    with N hN hn U hU ha
  rw [normalized_average hd (area_scaling (by omega) hS) hU hn]
  have hbound := hN (unitCopy U) (unitCopy_unit (by omega) hU) (unitCopy_far (by omega) hU ha)
  apply le_trans _ hbound.le
  have hm0 : 0 < M := mul_pos (mul_pos hw hP) (by positivity)
  calc
    _ = (1-b*δ^2/4/16)*M := by unfold M; ring
    _ ≤ M := mul_le_of_le_one_left hm0.le (sub_le_self _ (by positivity))

end DrumShape
