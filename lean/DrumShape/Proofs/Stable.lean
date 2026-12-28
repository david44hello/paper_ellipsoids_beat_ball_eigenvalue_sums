-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.BallCount

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Records
variable {U : Set (Euc d)} {ε κ z : ℝ}

/-- The improvement in the order-two average required from quantitative
isoperimetry and the profile theorem in the proof of Corollary 13.2. -/
def EnhancedAverage (d : ℕ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ b ≤ 1/16 ∧ ∀ δ ∈ Ioc (0:ℝ) 2, ∀ᶠ N : ℝ in atTop,
    ∀ U : Set (Euc d), IsFiniteVolOpen U → δ ≤ asymmetry U →
      AveragingBound (b*δ^2/4) N U (1+b*δ^2)

theorem stable_from_average (hd : 2 ≤ d) (hA : AreaScaling d) (hp : 0 < ballArea d)
    (hcount : BallCountBound d) (havg : EnhancedAverage d) (hblocks : MultiplierBlocks d) :
    StableConclusion d := by
  obtain ⟨b,hb,hb',hav⟩ := havg
  let c := min (b^2 / (16 * 2^30)) (b * shiftConstant d / 4)
  have hc : 0 < c := by
    have := shiftConstant_pos hp
    unfold c
    positivity
  refine ⟨c,hc,?_⟩
  intro δ hδ
  let s := b*δ^2
  have hs : s ∈ Ioc (0:ℝ) (1/4) := by
    have hδ0 := hδ.1
    have h2 : δ^2 ≤ 4 := by nlinarith [hδ.2]
    exact ⟨mul_pos hb (by positivity),
      (mul_le_mul_of_nonneg_left h2 hb.le).trans (by linarith)⟩
  have hs0 := hs.1
  have he : s/4 ∈ Ioo (0:ℝ) (1/2) := ⟨by positivity,by linarith [hs.2]⟩
  have hk : 1+s ∈ Icc (1:ℝ) 2 := ⟨by linarith,by linarith [hs.2]⟩
  obtain ⟨w,hw,hwin⟩ := hblocks _ he
  let θ := (s/4)^2 / 2^21
  have hθ : 0 < θ := by unfold θ; positivity
  have ht : Tendsto (fun N : ℝ => θ*N) atTop atTop := tendsto_id.const_mul_atTop hθ
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hcount (s/8) (by positivity))
  refine ⟨w,hw,?_⟩
  filter_upwards [eventually_gt_atTop 0, hav δ hδ,hwin,ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop M),uniform_shift hd hA hp hθ (show 0 < s/16 by positivity)]
    with N hN havN hbN hl hm hsh U hu hδu
  have hr := hbN U hu _ hk (havN U hu hδu)
  have hid : θ*N = (s/4)^2*N/2^21 := by unfold θ;ring
  rw [hid] at hl hm
  have htarget : c*δ^4*N ≤ (s/4)^2*N/2^30 := by
    calc
      _ ≤ b^2 / (16 * 2^30) * δ^4*N := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (min_le_left _ _) (by positivity)) hN.le
      _ = _ := by unfold s; ring
  refine map_blocks hr hl htarget ?_
  intro j hj hgood
  have hj' : 1 ≤ j := by exact_mod_cast hl.trans hj
  have hj0 : (0:ℝ) < j := by exact_mod_cast hj'
  obtain ⟨hq,hq'⟩ := hsh U hu _ (hid.trans_le hj)
  refine count_to_ball hd hu hj' hs hq.le hq' (fun y hy => hM y ((hm.trans hj).trans hy)
    U hu) ?_ hgood.1
  rw [shift_mul hA hu hj0]
  have hpow : 0 < rankPower d j := by unfold rankPower; positivity
  refine (Nat.floor_le (show 0 ≤ c*δ^2*rankPower d j by positivity)).trans ?_
  calc
    _ ≤ b * shiftConstant d / 4 * δ^2 * rankPower d j := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hpow.le
    _ = _ := by unfold s;ring

theorem stable_with_inputs (hd : 2 ≤ d) (hA : AreaScaling d) (hp : 0 < ballArea d)
    (hm : RecordBounds d) (hpersist : Persistence d)
    (hcount : BallCountBound d) (havg : EnhancedAverage d) : StableConclusion d :=
  stable_from_average hd hA hp hcount havg (multiplier_blocks hd hA hp hm hpersist)

end DrumShape
