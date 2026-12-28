-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.LocalScale
public import DrumShape.Proofs.Central
public import DrumShape.Proofs.Peel

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {σ a : ℝ}

theorem stack_bound (hd : 2 ≤ d) (hp : SpectralProjection d) (hI : IMS d)
    (hL : SpectralLayers d) (hs : 0 ≤ σ) (ha : 0 < a)
    (hC : 1 ≤ bestRatio d .stacks σ) (hsh : ShiftCount d) (hl : LiftIdentity d) :
    ∃ M : ℝ, 0 < M ∧ ∀ R : ℝ, 8 ≤ R → ∀ U : Set (Euc d), vol U = R ^ d →
      ∀ z : Euc d, Admissible .stacks U → ∃ x, vol (scaled R U ∩ Metric.ball z a) ≤ x ∧
        localized .stacks σ R U x x M := by
  obtain ⟨D,hD,hcent⟩ := central_estimate hd hsh hl hs (by positivity : 0 < a+4)
  let n := (sides d).length
  let D' := D + 3*n
  have hD' : 0 < D' := by unfold D'; positivity
  obtain ⟨M,hM,h⟩ := cut_normalize _ hs hC hD' zero_le_one n
  refine ⟨M,hM,?_⟩
  intro R hR U hV z hu
  let T := cutoffEnergy n R
  have ht : 1 ≤ T := energy_ge hR n
  have ht' := zero_lt_one.trans_le ht
  have hr : 0 < R := by linarith
  have hrd := pow_pos hr d
  obtain ⟨hw,hwr,h0,_,he,hi⟩ := cutWidth_props hR
  obtain ⟨G,hg,hsub,hball,hbox,hcost⟩ := stack_cut hd hp hI hL hs hC hr hw hwr
    (R • z) a hu hV (T := T) rfl
  let x := vol G / R^d
  have hxe : x * R^d = vol G := div_mul_cancel₀ _ hrd.ne'
  have hx : 0 ≤ x := div_nonneg ENNReal.toReal_nonneg hrd.le
  have hx' : x ≤ 1 := (div_le_one hrd).mpr ((measureReal_mono hsub hu.1.2.2.ne).trans_eq hV)
  have hx'' : vol (scaled R U ∩ Metric.ball z a) ≤ x := by
    apply le_of_mul_le_mul_left _ hrd
    rw [scaled_ball hr,mul_comm _ x,hxe]
    exact measureReal_mono hball (measure_ne_top_of_subset hsub hu.1.2.2.ne)
  refine ⟨x,hx'',h R hR U x x hx hx' ?_⟩
  have hW := weylConst_pos hs d
  have hcp := zero_lt_one.trans_le hC
  let F := weylConst σ d * T^((d:ℝ)/2+σ)
  have hf : 0 < F := by unfold F; positivity
  refine hcost.trans (add_le_add ((hcent R T hr ht G _ hg hbox).trans ?_) ?_)
  · apply mul_le_mul_of_nonneg_left _ hf.le
    rw [add_mul,hxe]
    have hd1 : D * (1/R) ≤ D' * shrinking R :=
      mul_le_mul (show D ≤ D' from le_add_of_nonneg_right (by positivity)) hi
        (by positivity) hD'.le
    rw [show D*R^d/R = D*(1/R)*R^d by ring]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hd1 hrd.le)
  · rw [mul_assoc (bestRatio d .stacks σ) (weylConst σ d)]
    apply mul_le_mul_of_nonneg_left _ (mul_pos hcp hf).le
    rw [add_mul,sub_mul,one_mul,hxe]
    have hd1 : 3*(n:ℝ) ≤ D' := le_add_of_nonneg_left hD.le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd1 h0.le) hrd.le
    rw [show ((sides d).length:ℝ) * (3*cutWidth R*R^d/R) =
      3*(n:ℝ)*(cutWidth R/R)*R^d by unfold n; ring,he]
    exact add_le_add le_rfl h2

end DrumShape
