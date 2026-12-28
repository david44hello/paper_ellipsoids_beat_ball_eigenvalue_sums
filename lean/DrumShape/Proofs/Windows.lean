-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Records
public import DrumShape.Proofs.Rounding

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Records

def lowerRank (ε z q : ℝ) := z * (1 - (1-ε/2)*q)
def upperRank (ε z q : ℝ) := z * (1 - (1-3*ε/4)*q)

theorem rankPower_grows (hd : 2 ≤ d) : Tendsto (rankPower d) atTop atTop := by
  have hd' : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  exact tendsto_rpow_atTop (sub_pos.mpr (div_lt_one (by linarith : 0 < (d:ℝ)) |>.mpr hd'))

theorem left_separation {ε x y p q : ℝ} (hε : ε ∈ Ioo (0:ℝ) (1/2))
    (hx : 0 ≤ x) (hxy : x ≤ y) (hp : p ≤ 1/2) (hq : q ≤ p) :
    (y-x)/2 ≤ lowerRank ε y q - lowerRank ε x p := by
  have h1 : (1-ε/2)*p ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left hp (by linarith [hε.2] : 0 ≤ 1-ε/2)).trans (by linarith [hε.1])
  have h2 : 0 ≤ y := hx.trans hxy
  unfold lowerRank
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hxy),
    mul_le_mul_of_nonneg_left hq (mul_nonneg h2 (show 0 ≤ 1-ε/2 by linarith [hε.2]))]

theorem interval_location {ε N x q W : ℝ} (hε : ε ∈ Ioo (0:ℝ) (1/2)) (hN : 0 < N)
    (hx : x ∈ Ioo (x0 ε) 1) (hq : q ∈ Icc (0:ℝ) (1/2)) (hw : W+1 ≤ ε*(N*x*q)/4) :
    ε^2*N / 2^21 ≤ lowerRank ε (N*x) q ∧
    lowerRank ε (N*x) q + 1 + W ≤ upperRank ε (N*x) q ∧ upperRank ε (N*x) q ≤ N := by
  have he : ε^2 / 2^21 ≤ x / 2 := by
    have h := hx.1
    unfold x0 at h
    linarith [sq_nonneg ε]
  have hz := mul_pos hN ((x0_bounds hε.1 hε.2).1.trans hx.1)
  have hq' := hq.1
  unfold lowerRank upperRank
  refine ⟨?_,by linarith only [hw],?_⟩
  · have hsmall : (1-ε/2)*q ≤ 1/2 := by nlinarith [hε.1,hq.2]
    linarith only [mul_le_mul_of_nonneg_left he hN.le, mul_le_mul_of_nonneg_left hsmall hz.le]
  · have hp : 0 ≤ 1-3*ε/4 := by linarith [hε.2]
    nlinarith only [mul_nonneg hz.le (mul_nonneg hp hq'),mul_le_mul_of_nonneg_left hx.2.le hN.le]

/-- The inverse square root of the Weyl prediction is decreasing. -/
theorem shift_anti {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) : boundaryShift U y ≤ boundaryShift U x := by
  have hp : 0 < surfaceRatio 0 d := surfaceRatio_pos le_rfl _
  have hv := hU.vol_pos
  have hw := weylConst_pos (show (0:ℝ) ≤ 0 from le_rfl) d
  have he := predict_pos hU hx
  have hl : predict U x ≤ predict U y := by
    unfold predict
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hxy (by positivity))
      (by positivity)
  unfold boundaryShift
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hv (Real.sqrt_pos.mpr he))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) hv.le)

theorem group_records {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    {ε N κ W : ℝ} (hε : ε ∈ Ioo (0:ℝ) (1/2)) (hN : 0 < N)
    (hk : 0 ≤ κ) (hw : 0 ≤ W)
    (hR : ε^2/2^28 ≤ volume.real (recordSet ε N U κ))
    (hb : ∀ x ∈ recordSet ε N U κ, κ * boundaryShift U (N*x) ∈ Icc (0:ℝ) (1/2) ∧
      W + 1 ≤ ε * (N*x * (κ * boundaryShift U (N*x))) / 4)
    {good : ℕ → Prop}
    (hg : ∀ x ∈ recordSet ε N U κ, ∀ j : ℕ, (j:ℝ) ∈
      Icc (lowerRank ε (N*x) (κ * boundaryShift U (N*x)))
          (upperRank ε (N*x) (κ * boundaryShift U (N*x))) → good j) :
    Blocks (ε^2 * N / 2^21) N W (ε^2 * N / 2^30) good := by
  let p := fun x => lowerRank ε (N*x) (κ * boundaryShift U (N*x))
  have hl x (hx : x ∈ recordSet ε N U κ) :=
    interval_location hε hN hx.1 (hb x hx).1 (hb x hx).2
  refine round_records hN hw hR p (fun x hx => ⟨(hl x hx).1,
    (hl x hx).2.1.trans (hl x hx).2.2⟩) ?_ ?_
  · intro x hx y hy hxy
    have hx0 := mul_pos hN ((x0_bounds hε.1 hε.2).1.trans hx.1.1)
    have hn := mul_le_mul_of_nonneg_left hxy hN.le
    have he := left_separation hε hx0.le hn (hb x hx).1.2
      (mul_le_mul_of_nonneg_left (shift_anti hU hx0 hn) hk)
    rw [show N/2*(y-x) = (N*y-N*x)/2 by ring]
    exact he
  · intro x hx j ha hb'
    exact hg x hx j ⟨ha,hb'.trans (hl x hx).2.1⟩

end DrumShape
