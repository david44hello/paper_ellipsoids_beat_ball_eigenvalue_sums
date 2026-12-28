-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.CubeLower

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem HeatSum.good_layer (J : HeatSum) {U H : Set (Euc d)} (ho : IsOpen U)
    (hh : MeasurableSet H) {w l b : ℝ} (hw : 0 < w) (hlb : l < b) :
    ∃ a ∈ Ioc l b, J.shellError U H a w ≤
      5*w * (2*(∫ x in box d b, J.ell U x) +
        vol (box d b ∩ symmDiff U H) * J.size) / (b-l) := by
  classical
  have hsize : 0 ≤ J.size := by
    unfold HeatSum.size
    exact Finset.sum_nonneg fun a _ => abs_nonneg (J.coeff a)
  have hbox : MeasurableSet (box d b) := (box_open d b).measurableSet
  have hsymm : MeasurableSet (symmDiff U H) := ho.measurableSet.symmDiff hh
  have hInd (x : Euc d) :
      0 ≤ (symmDiff U H).indicator (fun _ => J.size) x ∧
        (symmDiff U H).indicator (fun _ => J.size) x ≤ J.size := by
    by_cases hx : x ∈ symmDiff U H <;> simp [hx, hsize]
  let f : Euc d → ℝ := fun x =>
    2 * J.ell U x + (symmDiff U H).indicator (fun _ => J.size) x
  have hf_nonneg (x : Euc d) : 0 ≤ f x := by
    exact add_nonneg (mul_nonneg (by norm_num) (J.ell_nonneg U x)) (hInd x).1
  have hf_upper (x : Euc d) : f x ≤ 3 * J.size := by
    have he := J.ell_le_size U x
    have hi := (hInd x).2
    dsimp only [f]
    linarith
  have : IsFiniteMeasure (volume.restrict (box d b)) :=
    ⟨by
      simpa only [Measure.restrict_apply_univ] using
        (lt_top_iff_ne_top.mpr (box_finite d b))⟩
  have hell : IntegrableOn (J.ell U) (box d b) :=
    J.absolute.integrable_j_on ho (box_finite d b)
  have hconst : IntegrableOn (fun _ : Euc d => J.size) (box d b) :=
    integrable_const _
  have hind :
      IntegrableOn ((symmDiff U H).indicator (fun _ : Euc d => J.size))
        (box d b) :=
    hconst.indicator hsymm
  have hfint : IntegrableOn f (box d b) :=
    (hell.const_mul 2).add hind
  let μ : Measure (Euc d) :=
    (volume.withDensity (fun x => ENNReal.ofReal (f x))).restrict (box d b)
  have hμfinite : μ univ < ⊤ := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ, withDensity_apply _ hbox]
    calc
      (∫⁻ x in box d b, ENNReal.ofReal (f x)) ≤
          ∫⁻ _x : Euc d in box d b, ENNReal.ofReal (3 * J.size) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hf_upper x)
      _ < ⊤ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lt_top_iff_ne_top.mpr (box_finite d b))
  have : IsFiniteMeasure μ := ⟨hμfinite⟩
  have hmass :
      ∀ B : Set (Euc d), MeasurableSet B → B ⊆ box d b →
        μ.real B =
          2 * (∫ x in B, J.ell U x) +
            vol (B ∩ symmDiff U H) * J.size := by
    intro B hB hsub
    have hif : IntegrableOn f B := hfint.mono_set hsub
    have hiell : IntegrableOn (J.ell U) B := hell.mono_set hsub
    have hiind :
        IntegrableOn ((symmDiff U H).indicator (fun _ : Euc d => J.size)) B :=
      hind.mono_set hsub
    calc
      μ.real B = (∫⁻ x in B, ENNReal.ofReal (f x)).toReal := by
        dsimp only [Measure.real, μ]
        rw [Measure.restrict_apply hB, inter_eq_left.mpr hsub,
          withDensity_apply _ hB]
      _ = ∫ x in B, f x := by
        symm
        exact integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall hf_nonneg) hif.aestronglyMeasurable
      _ = 2 * (∫ x in B, J.ell U x) +
          vol (B ∩ symmDiff U H) * J.size := by
        dsimp only [f]
        rw [integral_add (hiell.const_mul 2) hiind, integral_const_mul,
          setIntegral_indicator hsymm]
        simp only [setIntegral_const, smul_eq_mul, Measure.real, vol]
  have htotal :
      μ.real univ =
        2 * (∫ x in box d b, J.ell U x) +
          vol (box d b ∩ symmDiff U H) * J.size := by
    calc
      μ.real univ = μ.real (box d b) := by
        simp only [Measure.real, μ, Measure.restrict_apply MeasurableSet.univ,
          univ_inter, Measure.restrict_apply hbox, inter_self]
      _ = _ := hmass (box d b) hbox (Subset.refl _)
  have hg : Measurable (gauge : Euc d → ℝ) := by
    have hLip : LipschitzWith 1 (gauge : Euc d → ℝ) := by
      refine LipschitzWith.of_dist_le_mul ?_
      intro x y
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using gauge_le_dist x y
    exact hLip.continuous.measurable
  have hstrip (a : ℝ) :
      {x : Euc d | gauge x < a ∧ a ≤ gauge x + 5*w} = rim d a w := by
    ext x
    simp only [rim, box, Set.mem_sdiff, mem_ofPred_eq, not_lt]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hx, by linarith⟩
    · rintro ⟨hx, hy⟩
      exact ⟨hx, by linarith⟩
  obtain ⟨a, ha, hcheap⟩ :=
    exists_strip_le (μ := μ) (g := gauge) (h := 5*w) hg (by positivity) hlb
  refine ⟨a, ha, ?_⟩
  have hrimSub : rim d a w ⊆ box d b := by
    intro x hx
    exact lt_of_lt_of_le hx.1 ha.2
  have hrim := hmass (rim d a w) (measurable_rim d a w) hrimSub
  rw [hstrip a, hrim, htotal] at hcheap
  simpa only [HeatSum.shellError] using hcheap

end DrumShape
