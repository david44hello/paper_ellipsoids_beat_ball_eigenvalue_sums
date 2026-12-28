-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.PolySurface
public import DrumShape.Proofs.RestCost

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem back_to_unit (hd : 2 ≤ d) (Y : Set (Euc d) → ℝ) {W : Set (Euc d)} {E : ℝ}
    (hE : 0 < E) (ho : IsOpen W) (hv : volume W ≠ ⊤) (hvol : vol W = (Real.sqrt E)^d) :
    UnitDomain (scaled (Real.sqrt E) W) ∧
      energyCost Y E (scaled (Real.sqrt E) W) = Y W / (Real.sqrt E)^(d-1) := by
  let R := Real.sqrt E
  have hr := Real.sqrt_pos.mpr hE
  have hμ : volume W = ENNReal.ofReal (R^d) := by
    rw [← show vol W = R^d from hvol]
    exact (ENNReal.ofReal_toReal hv).symm
  have hW : IsFiniteVolOpen W := ⟨ho,by rw [hμ];exact ENNReal.ofReal_pos.mpr (pow_pos hr d),
    hv.lt_top⟩
  have h := admissible_dilate hW (inv_pos.mpr hr)
  have hu : vol (scaled (Real.sqrt E) W) = 1 := by
    rw [scaled,vol_dilateSet (inv_pos.mpr hr),hvol,inv_pow,inv_mul_cancel₀ (pow_pos hr d).ne']
  refine ⟨⟨h.1,(ENNReal.ofReal_toReal h.2.2.ne).symm.trans
    ((congrArg ENNReal.ofReal hu).trans ENNReal.ofReal_one)⟩,?_⟩
  rw [energyCost,scaled,dilate_twice,mul_inv_cancel₀ hr.ne',surface_inverse hd hr,inv_mul_eq_div]
  rw [show dilateSet 1 W = W by ext x; simp [dilateSet]]

namespace HeatSum

variable {J : HeatSum} {O : Set (Euc d)} {K a w C : ℝ} {i : Fin d}

theorem layout_limit (hd : 2 ≤ d) (hb : BridgeLaw d) (hk : J.OutsideCost d K)
    (hw : 1 ≤ w) (ha : 10*w < a) (hO : matchesCell O (halfModel i) a w)
    {A L : ℝ → ℝ} {T X Z : ℝ} (hA : Tendsto A atTop (𝓝 T)) (hL : Tendsto L atTop (𝓝 X))
    (hfit : ∀ᶠ R : ℝ in atTop, Layout i O a w R (A R) (L R))
    (hz : J.boundRate O a w K T X < Z) :
    ∀ᶠ E : ℝ in atTop, ∃ U : Set (Euc d), UnitDomain U ∧ energyCost J.value E U ≤ Z := by
  have ht : Tendsto (fun R => J.boundRate O a w K (A R) (L R)) atTop
      (𝓝 (J.boundRate O a w K T X)) :=
    (hA.mul_const _).add (((hL.sub hA).add ((hL.const_mul _).mul_const _)).const_mul _)
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_sqrt_atTop.eventually hfit,
    Real.tendsto_sqrt_atTop.eventually (ht.eventually (gt_mem_nhds hz))] with E he hf hu
  obtain ⟨W,ho,hv,hvol,hw'⟩ := layout_cost hd hb hk hw ha hO (Real.sqrt_pos.mpr he) hf
  obtain ⟨hV,hY⟩ := back_to_unit hd J.value he ho hv hvol
  exact ⟨_,hV,hY.trans_le (hw'.trans hu.le)⟩

theorem near_ball_cost (hd : 2 ≤ d) (hs : SphereArea d) (hpoly : PolytopeArea d)
    (hC : 0 < C) (hi : QuantitativeIso d C) (hb : BridgeLaw d)
    (hK : 0 < K) (hk : J.OutsideCost d K)
    (hw : 1 ≤ w) (ha : 10*w < a) (hO : matchesCell O (halfModel i) a w)
    {Z : ℝ} (hz : J.boundRate O a w K (ballArea d) (ballArea d) < Z) :
    ∀ᶠ E : ℝ in atTop, ∃ U : Set (Euc d), UnitDomain U ∧ energyCost J.value E U ≤ Z := by
  let P := ballArea d
  have hcont : ContinuousAt (fun δ => J.boundRate O a w K P (P+δ) +
      δ*(|J.tileRate O a w| + K)) 0 := by unfold boundRate;fun_prop
  have he := hcont.eventually (gt_mem_nhds (a := Z) (by simp only [add_zero,zero_mul];exact hz))
  obtain ⟨δ,hδ,hδ'⟩ := ((eventually_mem_nhdsWithin (a := 0) (s := Ioi (0:ℝ))).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  have hδ0 : 0 < δ := hδ
  obtain ⟨T,A,L,ht1,ht2,hA,hL,hfit⟩ := near_ball_layout hd hs hpoly hC hi hw ha hO hδ0
  apply layout_limit hd hb hk hw ha hO hA hL hfit
  apply lt_of_le_of_lt _ hδ'
  have hdiff : |T - P| ≤ δ := abs_le.mpr ⟨by unfold P;linarith,by unfold P;linarith⟩
  have h1 := (le_abs_self ((T-P)*J.tileRate O a w)).trans
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)))
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hdiff).1 hK.le
  unfold P at *
  unfold boundRate
  linarith only [h1,h2]

/-- Both remainders can be bounded by one Gaussian independent of
the cell size, the trial open set and the polytope. -/
def repeatFactor (J : HeatSum) (d : ℕ) (K : ℝ) :=
  J.prefactor d * gaussianDepthK d J.decay +
    K * (1+shellFactor d) * Real.exp (J.decay/2)

theorem rate_bound (hd : 2 ≤ d) (hK : 0 < K) (J : HeatSum) (O : Set (Euc d))
    (a w : ℝ) :
    J.boundRate O a w K (ballArea d) (ballArea d) ≤
      ((∫ x in box d a, J.j O x) / faceArea d a +
        J.repeatFactor d K * Real.exp (-(J.decay/4)*w^2)) * ballArea d := by
  have hc := J.decay_pos
  have hP : 0 ≤ ballArea d := ENNReal.toReal_nonneg
  have he : Real.exp (-J.decay*w^2) ≤ Real.exp (-(J.decay/4)*w^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hl : J.leak w ≤ Real.exp (J.decay/2) * Real.exp (-(J.decay/4)*w^2) := by
    rw [leak,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_nonneg hc.le (sq_nonneg (w-2))]
  have h1 := mul_le_mul_of_nonneg_left he
    (mul_nonneg hP (mul_nonneg (J.prefactor_pos d).le (gaussianDepthK_pos hd hc).le))
  have h2 := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ K*(1+shellFactor d)*ballArea d by unfold shellFactor;positivity)
  unfold boundRate tileRate repeatFactor tail
  linarith only [h1,h2]

theorem repeat_cell (hd : 2 ≤ d) (hs : SphereArea d) (hpoly : PolytopeArea d)
    (hC : 0 < C) (hi : QuantitativeIso d C) (hb : BridgeLaw d) (J : HeatSum) (i : Fin d) :
    ∃ D q : ℝ, 0 < D ∧ 0 < q ∧ J.Repetition i D q := by
  obtain ⟨K,hK,hk⟩ := J.outside_cost hd
  have hpos : 0 < J.repeatFactor d K := by
    have := J.prefactor_pos d
    have := gaussianDepthK_pos hd J.decay_pos
    unfold repeatFactor shellFactor
    positivity
  refine ⟨_,_,hpos,div_pos J.decay_pos (by norm_num : (0:ℝ)<4),?_⟩
  rintro t ⟨w,a,O,hw,ha,hO,rfl⟩ ε hε
  exact near_ball_cost hd hs hpoly hC hi hb hK hk hw ha hO
    ((rate_bound hd hK J O a w).trans_lt (lt_add_of_pos_right _ hε))

end HeatSum

theorem insertion_step (hd : 2 ≤ d) (hs : SphereArea d) (hpoly : PolytopeArea d)
    {C : ℝ} (hC : 0 < C) (hi : QuantitativeIso d C) (hb : BridgeLaw d) :
    InsertionStep d := by
  intro J _ _ _
  exact ⟨⟨0,by omega⟩,HeatSum.repeat_cell hd hs hpoly hC hi hb J _⟩

end DrumShape
