-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Capture

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

/-- Uniform lower bound, with a strict improvement whenever the sets
keep a fixed positive distance from every translate of the ball. -/
theorem eventual_cost (hd : 2 ≤ d) (hm : MeansUpperOne d) (hex : ProfileExtraction d)
    {C : ℝ} (hC : 0 < C) (hi : QuantitativeIso d C)
    {Y : Set (Euc d) → ℝ} {b c δ M : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hY : ∀ V : Set (Euc d), IsOpen V → volume V ≠ ⊤ → c*loss V 1 ≤ Y V)
    (h : ProfileLower Y b) (hδ : δ ∈ Icc (0:ℝ) 2)
    (hM : M < b * ballArea d * (1 + isoGain d C * δ^2)) :
    ∀ᶠ E in atTop, ∀ U, UnitDomain U → Far δ U → M < energyCost Y E U := by
  by_contra hfail
  have hw (n : ℕ) : ∃ E : ℝ, (n:ℝ)+1 ≤ E ∧
      ∃ U, UnitDomain U ∧ Far δ U ∧ energyCost Y E U ≤ M := by
    by_contra hnone
    apply hfail
    filter_upwards [eventually_ge_atTop ((n:ℝ)+1)] with E hE U hU hf
    exact lt_of_not_ge fun hle => hnone ⟨E,hE,U,hU,hf,hle⟩
  choose E he U hu hfar hle using hw
  have ht : Tendsto E atTop atTop :=
    tendsto_atTop_mono he (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact hM.not_ge (captured_bound hd hm hex hC hi hb hc hY h hδ E U ht
    (fun i => lt_of_lt_of_le (by positivity) (he i)) hu hfar hle)

theorem compactness_of_extraction (hd : 2 ≤ d) (hm : MeansUpperOne d)
    (hex : ProfileExtraction d) {C : ℝ} (hC : 0 < C) (hi : QuantitativeIso d C)
    (hP : 0 < ballArea d) : CompactnessStep d := by
  intro Y b c hb hc hY h
  constructor
  · intro ε hε
    have h0 : b*ballArea d - ε < b*ballArea d*(1+isoGain d C * (0:ℝ)^2) := by
      simp [hε]
    filter_upwards [eventual_cost hd hm hex hC hi hb hc hY h
      (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 2) h0] with E hE U hU
    exact (hE _ hU fun _ => ENNReal.toReal_nonneg).le
  intro U hU ht
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases he : ε = ⊤
  · exact Eventually.of_forall fun _ => he.symm ▸ le_top
  let δ := min ε.toReal 1
  have hd0 : 0 < δ := lt_min (ENNReal.toReal_pos hε.ne' he) one_pos
  have hd2 : δ ≤ 2 := (min_le_right _ _).trans (by norm_num)
  have hgap : b * ballArea d < b * ballArea d * (1+isoGain d C*δ^2) :=
    lt_mul_of_one_lt_right (mul_pos hb hP)
      (lt_add_of_pos_right _ (mul_pos (isoGain_pos hd hC) (sq_pos_of_pos hd0)))
  obtain ⟨M,hM,hM'⟩ := exists_between hgap
  have hcost := eventual_cost hd hm hex hC hi hb hc hY h ⟨hd0.le,hd2⟩ hM'
  filter_upwards [hU,hcost,ht.eventually (gt_mem_nhds hM)] with E hu hlow hupp
  by_contra! hlarge
  apply (hlow (U E) hu _).not_ge hupp.le
  intro y
  have hB := (measure_translate (normalizedBall d) y).trans (normalized_unit (by omega)).2
  have hf := symm_finite (hu.2.trans_ne ENNReal.one_ne_top) (hB.trans_ne ENNReal.one_ne_top)
  have hh : ε ≤ volume (symmDiff (U E) (translateSet (normalizedBall d) y)) :=
    hlarge.le.trans (iInf_le _ y)
  exact (min_le_left _ _).trans (ENNReal.toReal_mono hf hh)

end DrumShape
