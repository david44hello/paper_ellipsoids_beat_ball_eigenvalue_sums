-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Enhanced

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem scaled_excess_two_le_cost {Y : Set (Euc d) → ℝ} {a K : ℝ}
    (ha : 0 < a) (hK : 0 < K)
    (hY : ∀ V : Set (Euc d), IsOpen V → volume V ≠ ⊤ → a * loss V 1 ≤ Y V)
    (hup : ∀ V : Set (Euc d), IsFiniteVolOpen V → excess 2 V ≤ K * loss V 1)
    (V : Set (Euc d)) (ho : IsOpen V) (hv : volume V ≠ ⊤) :
    a/K * excess 2 V ≤ Y V := by
  have hu : excess 2 V ≤ K * loss V 1 := by
    by_cases he : V = ∅
    · have hz : excess 2 V = 0 := by
        simp [he,excess,riesz,rieszMean,vol]
      rw [hz]
      exact mul_nonneg hK.le (loss_nonneg V zero_le_one)
    exact hup V ⟨ho,ho.measure_pos volume (Set.ne_empty_iff_nonempty.mp he),hv.lt_top⟩
  calc
    _ ≤ a/K * (K * loss V 1) := mul_le_mul_of_nonneg_left hu (div_pos ha hK).le
    _ = a * loss V 1 := by rw [← mul_assoc,div_mul_cancel₀ _ hK.ne']
    _ ≤ Y V := hY V ho hv

theorem profile_lower_of_two (h2 : ShapesTwoLower d)
    {Y : Set (Euc d) → ℝ} {a K : ℝ} (ha : 0 < a) (hK : 0 < K)
    (hY : ∀ V : Set (Euc d), IsOpen V → volume V ≠ ⊤ → a * loss V 1 ≤ Y V)
    (hup : ∀ V : Set (Euc d), IsFiniteVolOpen V → excess 2 V ≤ K * loss V 1) :
    ProfileLower Y (a/K * (weylConst 2 (d-1)/4)) := by
  intro R U C hR hU k hk y A hy hA
  have hlim := h2 R U C hR hU k hk y A hy hA
  have hq := div_pos ha hK
  rw [EReal.coe_mul,mul_assoc]
  apply (le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).mpr
  intro z hz
  obtain ⟨x,hzx,hx⟩ := EReal.lt_iff_exists_real_btwn.mp hz
  have hx' : ((x / (a/K) : ℝ) : EReal) <
      ((weylConst 2 (d-1)/4 : ℝ) : EReal) * (∑ j, (perimeter (A j) : EReal)) := by
    apply lt_of_not_ge
    intro hle
    apply hx.not_ge
    refine (mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr hq.le)).trans_eq ?_
    rw [← EReal.coe_mul,mul_div_cancel₀ _ hq.ne']
  filter_upwards [eventually_lt_of_lt_liminf (hx'.trans_le hlim),
    hR.eventually (eventually_gt_atTop 0)] with i hi hRi
  have hv := (hU i).2.trans_lt ENNReal.ofReal_lt_top
  have hbound := mul_le_mul_of_nonneg_left
    (scaled_excess_two_le_cost ha hK hY hup (U i) (hU i).1 hv.ne)
    (Real.rpow_nonneg hRi.le (1-(d:ℝ)))
  refine hzx.trans (EReal.coe_lt_coe_iff.mpr ?_)
  have hlt := (div_lt_iff₀ hq).mp (EReal.coe_lt_coe_iff.mp hi)
  linarith only [hlt,hbound]

theorem uniform_positive_cost (hd : 2 ≤ d) (hS : SphereArea d)
    (hm : MeansUpperOne d) (hex : ProfileExtraction d)
    {C : ℝ} (hC : 0 < C) (hi : QuantitativeIso d C) (h2 : ShapesTwoLower d)
    {Y : Set (Euc d) → ℝ} {a : ℝ} (ha : 0 < a)
    (hY : ∀ V : Set (Euc d), IsOpen V → volume V ≠ ⊤ → a * loss V 1 ≤ Y V)
    (hup : ∃ K : ℝ, 0 < K ∧ ∀ V : Set (Euc d),
      IsFiniteVolOpen V → excess 2 V ≤ K * loss V 1) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ E : ℝ in atTop,
      ∀ U : Set (Euc d), UnitDomain U → m ≤ energyCost Y E U := by
  obtain ⟨K,hK,hupper⟩ := hup
  have hw : 0 < a/K * (weylConst 2 (d-1)/4) :=
    mul_pos (div_pos ha hK) (div_pos (weylConst_pos (by norm_num) _) (by norm_num))
  have hball := mul_pos hw (ballArea_pos (by omega) hS)
  let M := a/K * (weylConst 2 (d-1)/4) * ballArea d / 2
  have hM : M < a/K * (weylConst 2 (d-1)/4) * ballArea d *
      (1 + isoGain d C * (0:ℝ)^2) := by
    simpa [M] using half_lt_self hball
  have ht := eventual_cost hd hm hex hC hi hw ha hY
    (profile_lower_of_two h2 ha hK hY hupper) (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 2) hM
  exact ⟨M,half_pos hball, ht.mono fun _ hlow U hU =>
    (hlow U hU fun _ => ENNReal.toReal_nonneg).le⟩

end DrumShape
