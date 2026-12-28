-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.CellValue
public import DrumShape.Proofs.ShellIntegral
public import DrumShape.Proofs.CutAway

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

def rim (d : ℕ) (a w : ℝ) := box d a \ box d (a-5*w)

theorem measurable_rim (d : ℕ) (a w : ℝ) : MeasurableSet (rim d a w) :=
  (box_open _ _).measurableSet.diff (box_open _ _).measurableSet

theorem finite_rim (d : ℕ) (a w : ℝ) : volume (rim d a w) ≠ ⊤ :=
  measure_ne_top_of_subset sdiff_subset (box_finite _ _)

namespace HeatSum
variable (J : HeatSum) {U H : Set (Euc d)} {a w : ℝ}

/-- Integration of the joining estimate on the central cube. -/
theorem join_inner (hd : 2 ≤ d) (hb : BridgeLaw d) (ho : IsOpen U) (hh : IsOpen H)
    (hw : 1 ≤ w) (ha : 10*w < a) :
    (∫ x in box d (a-5*w), J.j (joinSet U H a w) x - J.j U x) ≤
      J.tail d w * gaussianDepthK d J.decay * faceArea d a := by
  let b := a - 5*w
  have hpos : 0 < b := by unfold b; linarith
  have hfin := box_finite d b
  have : IsFiniteMeasure (volume.restrict (box d b)) := isFiniteMeasure_restrict.mpr hfin
  have hg : Continuous (gauge (d := d)) :=
    (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).continuous.norm
  have hi := integrable_gaussian_comp (μ := volume.restrict (box d b))
    (g := fun x => w+(b-gauge x)) (by fun_prop) J.decay_pos
  have ht := box_gaussian_depth_le hd J.decay_pos hpos hw
  calc
    _ ≤ ∫ x in box d b, J.prefactor d * Real.exp (-J.decay * (w+(b-gauge x))^2) := by
      refine setIntegral_mono_on
        ((J.integrable_j_on (joinSet_open ho hh a w) hfin).sub (J.integrable_j_on ho hfin))
        (hi.const_mul _) (box_open d b).measurableSet ?_
      intro x hx
      rw [show w+(b-gauge x) = a-4*w-gauge x by unfold b;ring]
      exact J.j_joinSet_inner hd hb ho hh (by linarith) ha hx
    _ ≤ J.prefactor d * (gaussianDepthK d J.decay * Real.exp (-J.decay*w^2) *
          (2*b)^(d-1)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ht (J.prefactor_pos d).le
    _ = J.tail d w * gaussianDepthK d J.decay * faceArea d b := by unfold tail faceArea;ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ 2*b)
        (show 2*b ≤ 2*a by unfold b;linarith) _) ?_
      exact mul_nonneg (J.tail_pos _ _).le (gaussianDepthK_pos hd J.decay_pos).le

theorem join_rim (hd : 2 ≤ d) (hb : BridgeLaw d) (ho : IsOpen U) (hh : IsOpen H)
    (hw : 1 ≤ w) (ha : 10*w < a) :
    (∫ x in rim d a w, J.j (joinSet U H a w) x - J.j U x) ≤
      2 * (∫ x in rim d a w, J.ell U x) + (∫ x in rim d a w, J.ell H x) +
        (10*d*w*faceArea d a) * J.tail d w + vol (rim d a w ∩ symmDiff U H) * J.size := by
  have hf := finite_rim d a w
  have hm := ho.measurableSet.symmDiff hh.measurableSet
  have hi : IntegrableOn (fun x => 2 * J.ell U x) (rim d a w) :=
    (J.absolute.integrable_j_on ho hf).const_mul 2
  have hj : IntegrableOn (J.ell H) (rim d a w) := J.absolute.integrable_j_on hh hf
  have hk : IntegrableOn (fun _ => J.tail d w) (rim d a w) := integrableOn_const hf
  have hl : IntegrableOn ((symmDiff U H).indicator (fun _ => J.size)) (rim d a w) :=
    (integrableOn_const hf).indicator hm
  have h := setIntegral_mono_on
    ((J.integrable_j_on (joinSet_open ho hh a w) hf).sub (J.integrable_j_on ho hf))
    (((hi.add hj).add hk).add hl) (measurable_rim d a w)
    (fun _ hx => J.j_joinSet_shell hd hb ho hh (by linarith) ha hx)
  refine h.trans ?_
  have hij : IntegrableOn (fun x => 2 * J.ell U x + J.ell H x) (rim d a w) := hi.add hj
  have hijk : IntegrableOn (fun x => 2 * J.ell U x + J.ell H x + J.tail d w) (rim d a w) :=
    hij.add hk
  change (∫ x in rim d a w, 2 * J.ell U x + J.ell H x + J.tail d w +
    (symmDiff U H).indicator (fun _ => J.size) x) ≤ _
  rw [integral_add hijk hl,integral_add hij hk,integral_add hi hj,
    integral_const_mul,setIntegral_indicator hm,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul]
  have hv : vol (rim d a w) ≤ 10*d*w*faceArea d a := by
    refine (box_shell_volume hd (show 0 ≤ 5*w by linarith) (by linarith : 5*w < a)).trans_eq ?_
    unfold faceArea
    ring
  exact add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_right hv (J.tail_pos _ _).le) _) _

/-- Joining estimate for open sets in dimension at least two under the diagonal bridge
law, with w ≥ 1 and a > 10w. The model's rim integral remains on the right. -/
theorem join_integral (hd : 2 ≤ d) (hb : BridgeLaw d) (ho : IsOpen U) (hh : IsOpen H)
    (hw : 1 ≤ w) (ha : 10*w < a) :
    (∫ x in box d a, J.j (joinSet U H a w) x) - (∫ x in box d a, J.j U x) ≤
      2 * (∫ x in rim d a w, J.ell U x) + (∫ x in rim d a w, J.ell H x) +
        J.tail d w * (gaussianDepthK d J.decay + 10*d*w) * faceArea d a +
        vol (rim d a w ∩ symmDiff U H) * J.size := by
  have hsub : box d (a-5*w) ⊆ box d a := by
    intro x hx
    exact lt_of_lt_of_le hx (by linarith : a-5*w ≤ a)
  have hf := box_finite d a
  have hi := J.integrable_j_on (joinSet_open ho hh a w) hf
  have hu := J.integrable_j_on ho hf
  rw [← integral_sub hi hu]
  conv_lhs => rw [← sdiff_union_of_subset hsub]
  have hint : IntegrableOn (fun x => J.j (joinSet U H a w) x - J.j U x) (box d a) :=
    hi.sub hu
  rw [setIntegral_union disjoint_sdiff_left (box_open _ _).measurableSet
    (hint.mono_set Set.sdiff_subset) (hint.mono_set hsub)]
  exact (add_le_add (J.join_rim hd hb ho hh hw ha) (J.join_inner hd hb ho hh hw ha)).trans_eq
    (by ring)

end HeatSum
end DrumShape
