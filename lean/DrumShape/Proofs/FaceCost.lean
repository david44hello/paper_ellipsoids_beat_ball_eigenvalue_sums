-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.AreaCount

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace Sites
variable {ι : Type} [Fintype ι] {u : ι → Site d} {V O : Set (Euc d)} {a w : ℝ} {i : Fin d}

omit [Fintype ι] in
theorem inside_world (j : ι) {x : Euc d} (hx : x ∈ box d a) :
    (u j).world x ∈ (u j).cell a := by
  change (u j).coords ((u j).world x) ∈ box d a
  rwa [Site.coords_world]

theorem face_cost (hu : Sites V i a u) (hd : 2 ≤ d) (hb : BridgeLaw d)
    (hw : 1 ≤ w) (ha : 10*w < a) (hO : matchesCell O (halfModel i) a w)
    (hv : IsOpen V) (J : HeatSum) (j : ι) :
    (∫ x in (u j).cell a, J.j (pasteCells u a w V O) x) ≤
      (∫ x in box d a, J.j O x) + J.tail d w * gaussianDepthK d J.decay * faceArea d a := by
  let W := pasteCells u a w V O
  let f (x : Euc d) := J.j W ((u j).world x)
  let g (x : Euc d) := Real.exp (-J.decay * (w + (a-gauge x)) ^ 2)
  have hW : IsOpen W := paste_open u a w hv hO.1
  have hg : Continuous (gauge (d := d)) :=
    (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).continuous.norm
  have ht := box_finite d a
  have : IsFiniteMeasure (volume.restrict (box d a)) := isFiniteMeasure_restrict.mpr ht
  have hi : IntegrableOn g (box d a) :=
    integrable_gaussian_comp (μ := volume.restrict (box d a))
      (g := fun x => w+(a-gauge x)) (by fun_prop) J.decay_pos
  have hmeas : Measurable f :=
    (J.measurable_j hW).comp (continuous_const.add (u j).A.symm.continuous).measurable
  have hf : IntegrableOn f (box d a) := by
    refine (integrableOn_const (C := J.size) ht).mono'
      hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (J.abs_le_ell _ _).trans (J.ell_le_size _ _)
  have hdiff : (∫ x in box d a, f x - J.j O x) ≤
      ∫ x in box d a, J.prefactor d * g x := by
    refine setIntegral_mono_on (hf.sub (J.integrable_j_on hO.1 ht))
      (hi.const_mul _) (box_open _ _).measurableSet ?_
    intro x hx
    have hpos : 0 < w + (a - (u j).radius ((u j).world x)) := by
      rw [Site.radius,Site.coords_world]
      change gauge x < a at hx
      linarith
    have hloc := (abs_le.mp (J.abs_j_local (by omega) hb (hO.1.preimage (u j).coords_cont)
      hW hpos (hu.agrees_near hw ha hO j (inside_world j hx)))).2
    rw [(u j).j_coords J hb hO.1,Site.radius,Site.coords_world] at hloc
    exact hloc
  rw [integral_sub hf (J.integrable_j_on hO.1 ht),integral_const_mul] at hdiff
  have hg' := mul_le_mul_of_nonneg_left
    (box_gaussian_depth_le hd J.decay_pos (by linarith : 0 < a) hw) (J.prefactor_pos d).le
  rw [show (u j).cell a = (u j).coords ⁻¹' box d a from rfl,Site.integrate]
  change (∫ x in box d a, f x) ≤ _
  unfold faceArea HeatSum.tail
  unfold g at hdiff
  linarith only [hdiff,hg']

theorem sum_cost (hu : Sites V i a u) (hd : 2 ≤ d) (hb : BridgeLaw d)
    (hw : 1 ≤ w) (ha : 10*w < a) (hO : matchesCell O (halfModel i) a w)
    (ho : IsOpen V) (hv : volume V ≠ ⊤) (J : HeatSum) :
    J.value (pasteCells u a w V O) ≤
      (Fintype.card ι : ℝ) * ((∫ x in box d a, J.j O x) +
        J.tail d w * gaussianDepthK d J.decay * faceArea d a) +
      ∫ x in V \ covered u a, J.j (pasteCells u a w V O) x := by
  let W := pasteCells u a w V O
  have hW : IsOpen W := paste_open u a w ho hO.1
  have hfin := paste_finite u a w O hv
  have hi := J.integrable_j hW hfin
  have hsum : (∫ x in covered u a, J.j W x) ≤
      (Fintype.card ι : ℝ) * ((∫ x in box d a, J.j O x) +
        J.tail d w * gaussianDepthK d J.decay * faceArea d a) := by
    unfold covered
    rw [integral_iUnion (fun j => ((u j).cell_open a).measurableSet) hu.disjoint hi.integrableOn,
      tsum_fintype]
    exact (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      hu.face_cost hd hb hw ha hO ho J j).trans_eq (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])
  have hc := (covered_open u a).measurableSet
  have he : (∫ x in (covered u a)ᶜ, J.j W x) = ∫ x in V \ covered u a, J.j W x := by
    rw [← hu.outside hw ha hO,sdiff_eq,inter_comm,← setIntegral_indicator hW.measurableSet]
    refine setIntegral_congr_fun hc.compl fun x _ => ?_
    by_cases hx : x ∈ W
    · exact (indicator_of_mem hx _).symm
    rw [indicator_of_notMem hx,J.j_off hx]
  rw [← J.total (by omega) hW hfin,← integral_add_compl hc hi,he]
  exact add_le_add_left hsum _

end Sites
end DrumShape
