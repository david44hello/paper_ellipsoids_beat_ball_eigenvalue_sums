-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import Drum.Proofs.Variational

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem cube_finite (z : Euc d) (a : ℝ) :
    MeasurableSet (cubeAt z a) ∧ volume (cubeAt z a) ≠ ⊤ := by
  constructor
  · have h : cubeAt z a = ⋂ i : Fin d, {x : Euc d | |x i - z i| < a} := by
      ext x; simp [cubeAt]
    rw [h]
    exact MeasurableSet.iInter fun i => (isOpen_lt
      (((EuclideanSpace.proj i).continuous.sub continuous_const).abs)
      continuous_const).measurableSet
  · have hs : cubeAt z a ⊆ Metric.closedBall z (Real.sqrt (∑ _i : Fin d, a^2)) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      refine Finset.sum_le_sum fun i _ => ?_
      change ‖x i - z i‖ ^ 2 ≤ a ^ 2
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx i).le 2
    exact ne_of_lt ((measure_mono hs).trans_lt Metric.isBounded_closedBall.measure_lt_top)

theorem cube_shift (z y : Euc d) (a : ℝ) :
    translateSet (cubeAt (z-y) a) y = cubeAt z a := by
  ext x
  simp only [translateSet, cubeAt, mem_setOf_eq]
  have he (i : Fin d) : (x-y) i - (z-y) i = x i-z i := by
    change x i - y i - (z i - y i) = x i - z i
    ring
  simp only [he]

theorem translated_cube_vol (F : Set (Euc d)) (z y : Euc d) (a : ℝ) :
    vol (translateSet F y ∩ cubeAt z a) = vol (F ∩ cubeAt (z-y) a) := by
  rw [← cube_shift z y a]
  exact vol_translateSet (F ∩ cubeAt (z-y) a) y

theorem cube_test {F : ℕ → Set (Euc d)} {g : Euc d → ℝ}
    (hg : WeakStarLimit F g) (z : Euc d) (a : ℝ) :
    Tendsto (fun i => vol (F i ∩ cubeAt z a)) atTop (𝓝 (∫ x in cubeAt z a, g x)) := by
  obtain ⟨hm,hv⟩ := cube_finite z a
  have ht := hg.2 ((cubeAt z a).indicator (fun _ => (1:ℝ)))
    ((integrable_indicator_iff hm).mpr (integrableOn_const hv))
  simp only [setIntegral_indicator hm,setIntegral_const, smul_eq_mul,mul_one,
    ← Set.indicator_mul_left,one_mul,integral_indicator hm] at ht
  exact ht

theorem error_decay {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (K : ℝ) :
    Tendsto (fun i => K * R i ^ (-(2:ℝ)/3)) atTop (𝓝 0) := by
  rw [neg_div]
  simpa using ((tendsto_rpow_neg_atTop (show 0 < (2:ℝ)/3 by norm_num)).comp hR).const_mul K

theorem stacks_vanish {σ a : ℝ} (hgt : 1 < bestRatio d .stacks σ) (K : ℝ)
    (hb : ∀ R : ℝ, 8 ≤ R → ∀ U : Set (Euc d), vol U = R ^ d → ∀ z : Euc d,
      Admissible .stacks U → (bestRatio d .stacks σ - 1) *
        vol (scaled R U ∩ Metric.ball z a) ≤ err .stacks σ R U + K * R ^ (-(2 : ℝ) / 3))
    {R : ℕ → ℝ} {U : ℕ → Set (Euc d)} (h : AdmissibleSequence .stacks σ R U) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ z : Euc d,
      vol (scaled (R i) (U i) ∩ Metric.ball z a) < ε := by
  intro ε hε
  have ht := h.2.1.add (error_decay h.1 K)
  rw [add_zero] at ht
  filter_upwards [h.1.eventually (eventually_ge_atTop 8),
    ht.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr hgt) hε))] with i hR hlt z
  exact lt_of_mul_lt_mul_left ((hb _ hR _ (h.2.2 i).2 z (h.2.2 i).1).trans_lt hlt)
    (sub_nonneg.mpr hgt.le)

theorem unrestricted_cube_limit {σ a : ℝ} (K : ℝ)
    (hb : ∀ R : ℝ, 8 ≤ R → ∀ U : Set (Euc d), vol U = R ^ d → ∀ z : Euc d,
      Admissible .unrestricted U → bestRatio d .unrestricted σ *
        vol (scaled R U ∩ cubeAt z a) ≤ vol (cubeAt z a) + err .unrestricted σ R U +
          K * R ^ (-(2 : ℝ) / 3))
    {R : ℕ → ℝ} {U : ℕ → Set (Euc d)} (h : AdmissibleSequence .unrestricted σ R U)
    (y : ℕ → Euc d) {g : Euc d → ℝ}
    (hg : WeakStarLimit (fun i => translateSet (scaled (R i) (U i)) (y i)) g)
    (z : Euc d) :
    bestRatio d .unrestricted σ * (∫ x in cubeAt z a, g x) ≤ vol (cubeAt z a) := by
  have ht := ((tendsto_const_nhds (x := vol (cubeAt z a))).add h.2.1).add (error_decay h.1 K)
  rw [add_zero,add_zero] at ht
  refine le_of_tendsto_of_tendsto ((cube_test hg z a).const_mul _) ht ?_
  filter_upwards [h.1.eventually (eventually_ge_atTop 8)] with i hR
  have hh := hb _ hR _ (h.2.2 i).2 (z-y i) (h.2.2 i).1
  have he : vol (cubeAt (z-y i) a) = vol (cubeAt z a) := by
    rw [← vol_translateSet (cubeAt (z-y i) a) (y i),cube_shift]
  rw [he,← translated_cube_vol] at hh
  exact hh

end DrumShape
