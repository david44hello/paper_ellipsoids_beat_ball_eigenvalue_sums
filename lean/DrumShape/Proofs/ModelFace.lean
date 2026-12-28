-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.CellValue
public import DrumShape.Proofs.CubeShell

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal

namespace DrumShape

variable {d : ℕ} {a b c w : ℝ}

/-- Integration of a function of one coordinate over a cube. -/
theorem box_integral_coord (i : Fin d) (ha : 0 < a)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x in box d a, f (x i)) =
      (2 * a) ^ (d - 1) * (∫ t in Ioo (-a) a, f t) := by
  let s : Set (Fin d → ℝ) := Set.univ.pi (fun _ : Fin d => Ioo (-a) a)
  have he : box d a = WithLp.ofLp ⁻¹' s := by
    ext x
    simp only [box, gauge, mem_ofPred_eq, mem_preimage, s, pi_norm_lt_iff ha,
      Real.norm_eq_abs, abs_lt, Set.mem_univ_pi, Set.mem_Ioo]
  let ν : Measure ℝ := volume.restrict (Ioo (-a) a)
  have hν : (volume : Measure (Fin d → ℝ)).restrict s =
      Measure.pi (fun _ : Fin d => ν) := by
    rw [volume_pi]
    exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ))
      (fun _ => Ioo (-a) a)
  have hm : Measurable (Function.eval i : (Fin d → ℝ) → ℝ) :=
    measurable_pi_apply i
  rw [he]
  calc
    _ = ∫ x in s, f (x i) :=
      (PiLp.volume_preserving_ofLp (Fin d)).setIntegral_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
        (fun x : Fin d → ℝ => f (x i)) s
    _ = ∫ t, f t ∂((Measure.pi (fun _ : Fin d => ν)).map (Function.eval i)) := by
      rw [hν]
      exact (integral_map (μ := Measure.pi (fun _ : Fin d => ν))
        hm.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by
      rw [Measure.pi_map_eval, integral_smul_measure, smul_eq_mul]
      simp only [ν, Measure.restrict_apply_univ, Real.volume_Ioo,
        sub_neg_eq_add, ← two_mul, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (show 0 ≤ 2 * a by positivity)]

/-- The average of a centered Gaussian decreases as the interval expands. -/
theorem gaussian_interval_comparison (hc : 0 < c) (hb : 0 < b) (hba : b ≤ a) :
    2 * b * (∫ t in Ioo (-a) a, Real.exp (-c * t ^ 2)) ≤
      2 * a * (∫ t in Ioo (-b) b, Real.exp (-c * t ^ 2)) := by
  let g (t : ℝ) := Real.exp (-c * t ^ 2)
  have hi : Integrable g := integrable_exp_neg_mul_sq hc
  have hs : Ioo (-b) b ⊆ Ioo (-a) a :=
    Ioo_subset_Ioo (neg_le_neg hba) hba
  have hfin : volume (Ioo (-a) a) ≠ ⊤ := by simp [Real.volume_Ioo]
  have hk : IntegrableOn (fun _ : ℝ => g b) (Ioo (-a) a) :=
    integrableOn_const hfin
  have hl : 2 * b * g b ≤ ∫ t in Ioo (-b) b, g t := by
    calc
      _ = ∫ _t in Ioo (-b) b, g b := by
        rw [setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioo_of_le (show -b ≤ b by linarith)]
        ring
      _ ≤ _ := by
        refine setIntegral_mono_on (hk.mono_set hs) hi.integrableOn
          measurableSet_Ioo ?_
        intro t ht
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (sq_le_sq' ht.1.le ht.2.le) (neg_nonpos.mpr hc.le))
  have hu : (∫ t in Ioo (-a) a, g t) - (∫ t in Ioo (-b) b, g t) ≤
      (2 * a - 2 * b) * g b := by
    rw [← setIntegral_sdiff measurableSet_Ioo hi.integrableOn hs]
    calc
      _ ≤ ∫ _t in Ioo (-a) a \ Ioo (-b) b, g b := by
        refine setIntegral_mono_on hi.integrableOn (hk.mono_set Set.sdiff_subset)
          (measurableSet_Ioo.diff measurableSet_Ioo) ?_
        intro t ht
        have hbt : b ≤ |t| := le_of_not_gt fun h => ht.2 (abs_lt.mp h)
        have hsq : b ^ 2 ≤ t ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hb])
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr hc.le))
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul,
          measureReal_sdiff hs measurableSet_Ioo hfin,
          Real.volume_real_Ioo_of_le (show -a ≤ a by linarith),
          Real.volume_real_Ioo_of_le (show -b ≤ b by linarith)]
        ring
  change 2 * b * (∫ t in Ioo (-a) a, g t) ≤
    2 * a * (∫ t in Ioo (-b) b, g t)
  linarith only [
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 2 * b by positivity),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * a - 2 * b by linarith)]

def halfModelLayerK (d : ℕ) (c : ℝ) : ℝ :=
  2 * (d : ℝ) * Real.sqrt (Real.pi / c)

theorem halfModelLayerK_pos (hd : 2 ≤ d) (hc : 0 < c) :
    0 < halfModelLayerK d c := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold halfModelLayerK
  exact mul_pos (mul_pos (by norm_num) hd')
    (Real.sqrt_pos.mpr (div_pos Real.pi_pos hc))

/-- The Gaussian mass of the shell is bounded by its volume times
the average Gaussian density on the outer cube. -/
theorem box_gaussian_coord_shell_le (hd : 2 ≤ d) (i : Fin d)
    (hc : 0 < c) (hw : 0 ≤ w) (ha : w < a) :
    (∫ x in box d a \ box d (a - w), Real.exp (-c * (x i) ^ 2)) ≤
      halfModelLayerK d c * w * (2 * a) ^ (d - 2) := by
  let b := a - w
  have hb : 0 < b := sub_pos.mpr ha
  have hba : b ≤ a := sub_le_self a hw
  have ha₀ : 0 < a := hb.trans_le hba
  have hsub : box d b ⊆ box d a := by
    intro x hx
    exact lt_of_lt_of_le hx hba
  let g (t : ℝ) := Real.exp (-c * t ^ 2)
  let G (r : ℝ) := ∫ t in Ioo (-r) r, g t
  have hg : Continuous g := by
    unfold g
    fun_prop
  have hi : IntegrableOn (fun x : Euc d => g (x i)) (box d a) := by
    have hp : Continuous (fun x : Euc d => x i) :=
      (EuclideanSpace.proj i).continuous
    refine (integrableOn_const (C := (1 : ℝ)) (box_finite d a)).mono'
      (hg.comp hp).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    change ‖Real.exp (-c * (x i) ^ 2)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
  have hcmp : 2 * b * G a ≤ 2 * a * G b :=
    gaussian_interval_comparison hc hb hba
  have hG0 : 0 ≤ G a :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  have hG : G a ≤ Real.sqrt (Real.pi / c) := by
    calc
      _ ≤ ∫ t : ℝ, Real.exp (-c * t ^ 2) :=
        setIntegral_le_integral (s := Ioo (-a) a) (integrable_exp_neg_mul_sq hc)
          (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      _ = _ := integral_gaussian c
  have hvol : (2 * a) ^ d - (2 * b) ^ d ≤
      2 * (d : ℝ) * w * (2 * a) ^ (d - 1) := by
    calc
      _ = vol (box d a) - vol (box d b) := by
        rw [box_volume d ha₀, box_volume d hb]
      _ = vol (box d a \ box d b) :=
        (measureReal_sdiff hsub (box_open d b).measurableSet (box_finite d a)).symm
      _ ≤ _ := box_shell_volume hd hw ha
  have hpow (r : ℝ) : (2 * r) ^ d = (2 * r) ^ (d - 1) * (2 * r) := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ d by omega)]
  change (∫ x in box d a \ box d b, g (x i)) ≤ _
  rw [setIntegral_sdiff (box_open d b).measurableSet hi hsub,
    box_integral_coord i ha₀ hg.measurable, box_integral_coord i hb hg.measurable]
  change (2 * a) ^ (d - 1) * G a - (2 * b) ^ (d - 1) * G b ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < 2 * a by positivity)
  calc
    _ ≤ ((2 * a) ^ d - (2 * b) ^ d) * G a := by
      rw [hpow a, hpow b]
      linarith only [mul_le_mul_of_nonneg_left hcmp
        (show 0 ≤ (2 * b) ^ (d - 1) by positivity)]
    _ ≤ 2 * (d : ℝ) * w * (2 * a) ^ (d - 1) * Real.sqrt (Real.pi / c) :=
      mul_le_mul hvol hG hG0 (by positivity)
    _ = _ := by
      unfold halfModelLayerK
      rw [show d - 1 = d - 2 + 1 by omega, pow_succ]
      ring

/-- Scalar Gaussian layer estimate for the boundary of `halfModel i`. -/
theorem halfModel_layer_le (hd : 2 ≤ d) (i : Fin d)
    (hc : 0 < c) (hw : 0 < w) (ha : 2 * w < a) :
    (∫ x in box d a \ box d (a - w), Real.exp (-c * (x i) ^ 2)) ≤
      halfModelLayerK d c * w * (2 * a) ^ (d - 2) :=
  box_gaussian_coord_shell_le hd i hc hw.le (by linarith)

end DrumShape
