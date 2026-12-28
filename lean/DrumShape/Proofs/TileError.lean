-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.FullGrid

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace HeatSum
variable (J : HeatSum) {O : Set (Euc d)} {a w : ℝ} {n : ℕ}

theorem tile_cost (hd : 2 ≤ d) (hb : BridgeLaw d)
    (hw : 1 ≤ w) (ha : 10*w < a) (hn : 1 ≤ n)
    (hO : matchesCell O univ a w) (j : Fin d → Fin n) :
    (∫ x in tile a j, J.j (perforate O a n) x) ≤
      (∫ x in box d a, J.j O x) + J.tail d w * gaussianDepthK d J.decay * faceArea d a := by
  let v := cellCenter a j
  let f := J.j (perforate O a n)
  let g (x : Euc d) := Real.exp (-J.decay * (w + (a-gauge x)) ^ 2)
  have hg : Continuous (gauge (d := d)) :=
    (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).continuous.norm
  have ht := box_finite d a
  have : IsFiniteMeasure (volume.restrict (box d a)) := isFiniteMeasure_restrict.mpr ht
  have hi : IntegrableOn g (box d a) :=
    integrable_gaussian_comp (μ := volume.restrict (box d a))
      (g := fun x => w+(a-gauge x)) (by fun_prop) J.decay_pos
  have hmeas : Measurable (fun x => f (x+v)) :=
    (J.measurable_j (perforate_open hO.1 a n)).comp (measurable_id.add measurable_const)
  have hf : IntegrableOn (fun x => f (x+v)) (box d a) := by
    refine (integrableOn_const (C := J.size) ht).mono'
      hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (J.abs_le_ell _ _).trans (J.ell_le_size _ _)
  have hdiff : (∫ x in box d a, f (x+v) - J.j O x) ≤
      ∫ x in box d a, J.prefactor d * g x := by
    refine setIntegral_mono_on (hf.sub (J.integrable_j_on hO.1 ht))
      (hi.const_mul _) (box_open d a).measurableSet ?_
    intro x hx
    have hx' : x+v ∈ tile a j := by
      change x+v-v ∈ box d a
      rwa [add_sub_cancel_right]
    have hpos : 0 < w + (a - gauge (x+v-v)) := by
      rw [add_sub_cancel_right]
      change gauge x < a at hx
      linarith
    have hloc := (abs_le.mp (J.abs_j_local (by omega) hb (translated_open hO.1 v)
      (perforate_open hO.1 a n) hpos (perforate_agrees hw ha hn hO j hx'))).2
    rw [J.j_translate hb hO.1,add_sub_cancel_right] at hloc
    exact hloc
  rw [integral_sub hf (J.integrable_j_on hO.1 ht),integral_const_mul] at hdiff
  have hu := mul_le_mul_of_nonneg_left
    (box_gaussian_depth_le hd J.decay_pos (by linarith : 0 < a) hw) (J.prefactor_pos d).le
  unfold tile
  rw [integral_translated]
  change (∫ x in box d a, f (x+v)) ≤ _
  unfold faceArea tail
  unfold g at hdiff
  linarith only [hdiff,hu]

end HeatSum
end DrumShape
