-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.CubeShell

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ} {c a w : ℝ}

def gaussianDepthK (d : ℕ) (c : ℝ) : ℝ :=
  2 * (d : ℝ) / (1 - Real.exp (-3 * c))

theorem gaussianDepthK_pos (hd : 2 ≤ d) (hc : 0 < c) :
    0 < gaussianDepthK d c := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold gaussianDepthK
  exact div_pos (mul_pos (by norm_num) hd')
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

theorem box_gaussian_depth_le (hd : 2 ≤ d) (hc : 0 < c)
    (ha : 0 < a) (hw : 1 ≤ w) :
    (∫ x in box d a, Real.exp (-c * (w + (a - gauge x)) ^ 2)) ≤
      gaussianDepthK d c * Real.exp (-c * w ^ 2) * (2 * a) ^ (d - 1) := by
  have hK := gaussianDepthK_pos hd hc
  have hrec : 2 * (d : ℝ) + gaussianDepthK d c * Real.exp (-3 * c) =
      gaussianDepthK d c := by
    have hq : 0 < 1 - Real.exp (-3 * c) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have he : gaussianDepthK d c * (1 - Real.exp (-3 * c)) = 2 * (d : ℝ) := by
      unfold gaussianDepthK
      exact div_mul_cancel₀ _ hq.ne'
    linarith only [he]
  have hstep (t : ℝ) (ht : 1 ≤ t) :
      Real.exp (-c * (t + 1) ^ 2) ≤
        Real.exp (-3 * c) * Real.exp (-c * t ^ 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr ht)]
  let F (r t : ℝ) (x : Euc d) := Real.exp (-c * (t + (r - gauge x)) ^ 2)
  have hg : Continuous (gauge (d := d)) :=
    (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).continuous.norm
  have aux (n : ℕ) : ∀ r t : ℝ, 0 < r → r < (n : ℝ) → 1 ≤ t →
      (∫ x in box d r, F r t x) ≤
        gaussianDepthK d c * Real.exp (-c * t ^ 2) * (2 * r) ^ (d - 1) := by
    induction n with
    | zero =>
      intro r t hr hn ht
      rw [Nat.cast_zero] at hn
      exact (lt_asymm hr hn).elim
    | succ n ih =>
      intro r t hr hn ht
      have hpeak (x : Euc d) (hx : x ∈ box d r) :
          F r t x ≤ Real.exp (-c * t ^ 2) := by
        have hx' : gauge x < r := hx
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
          (pow_le_pow_left₀ (zero_le_one.trans ht)
            (le_add_of_nonneg_right (sub_nonneg.mpr hx'.le)) 2)
          (neg_nonpos.mpr hc.le))
      have hi : IntegrableOn (F r t) (box d r) := by
        have hf : Continuous (F r t) :=
          (show Continuous (fun y : ℝ => Real.exp (-c * (t + (r - y)) ^ 2)) by
            fun_prop).comp hg
        refine (integrableOn_const (C := Real.exp (-c * t ^ 2)) (box_finite d r)).mono'
          hf.aestronglyMeasurable
          (ae_restrict_of_forall_mem (box_open d r).measurableSet fun x hx => ?_)
        have hp : 0 < F r t x := Real.exp_pos _
        rw [Real.norm_eq_abs, abs_of_pos hp]
        exact hpeak x hx
      have hcap (s : Set (Euc d)) (hs : s ⊆ box d r) (hm : MeasurableSet s) :
          (∫ x in s, F r t x) ≤ vol s * Real.exp (-c * t ^ 2) := by
        have hv := measure_ne_top_of_subset hs (box_finite d r)
        have hle := setIntegral_mono_on (hi.mono_set hs)
          (integrableOn_const (C := Real.exp (-c * t ^ 2)) hv) hm
          (fun x hx => hpeak x (hs hx))
        rw [setIntegral_const, smul_eq_mul, measureReal_def] at hle
        exact hle
      rcases le_or_gt r 1 with hr1 | hr1
      · refine (hcap (box d r) (Set.Subset.refl _) (box_open d r).measurableSet).trans ?_
        have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
        have hsmall : 2 * r ≤ gaussianDepthK d c := by
          have hnonneg := mul_nonneg hK.le (Real.exp_pos (-3 * c)).le
          linarith only [hr1, hd', hrec, hnonneg]
        have hvol : vol (box d r) = (2 * r) ^ (d - 1) * (2 * r) := by
          rw [box_volume d hr, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ d by omega)]
        rw [hvol, mul_assoc, mul_comm ((2 * r) ^ (d - 1))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le) (by positivity)
      · have hsub : box d (r - 1) ⊆ box d r := by
          intro x hx
          exact lt_of_lt_of_le hx (sub_le_self r zero_le_one)
        have hout :
            (∫ x in box d r \ box d (r - 1), F r t x) ≤
              2 * (d : ℝ) * (2 * r) ^ (d - 1) * Real.exp (-c * t ^ 2) := by
          refine (hcap _ Set.sdiff_subset ((box_open d r).measurableSet.diff
            (box_open d (r - 1)).measurableSet)).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          simpa only [mul_one] using box_shell_volume hd zero_le_one hr1
        have hin :
            (∫ x in box d (r - 1), F r t x) ≤
              gaussianDepthK d c * (Real.exp (-3 * c) * Real.exp (-c * t ^ 2)) *
                (2 * r) ^ (d - 1) := by
          have hshift : F r t = F (r - 1) (t + 1) := by
            funext x
            dsimp only [F]
            rw [show t + (r - gauge x) = t + 1 + (r - 1 - gauge x) by ring]
          rw [hshift]
          rw [Nat.cast_succ] at hn
          have hp : 0 < r - 1 := sub_pos.mpr hr1
          have hpow : (2 * (r - 1)) ^ (d - 1) ≤ (2 * r) ^ (d - 1) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
          refine (ih (r - 1) (t + 1) hp (by linarith only [hn])
            (by linarith only [ht])).trans ?_
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hstep t ht) hK.le)
            hpow (by positivity) (by positivity)
        conv_lhs => rw [← sdiff_union_of_subset hsub]
        rw [setIntegral_union disjoint_sdiff_left (box_open d (r - 1)).measurableSet
          (hi.mono_set Set.sdiff_subset) (hi.mono_set hsub)]
        refine (add_le_add hout hin).trans_eq ?_
        calc
          _ = (2 * (d : ℝ) + gaussianDepthK d c * Real.exp (-3 * c)) *
              Real.exp (-c * t ^ 2) * (2 * r) ^ (d - 1) := by ring
          _ = _ := by rw [hrec]
  obtain ⟨n, hn⟩ := exists_nat_gt a
  exact aux n a w ha hn hw

end DrumShape
