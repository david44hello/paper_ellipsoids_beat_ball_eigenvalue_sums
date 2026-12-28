-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.RankBlocks

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Records
variable {U : Set (Euc d)} {ε κ z : ℝ}

/-- Lower side of the two-term ball counting law in the rank variable.
The common threshold over volumes is obtained by dilation. -/
def BallCountBound (d : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ y : ℝ in atTop, ∀ U : Set (Euc d), IsFiniteVolOpen U →
    y - (1+η)*y*boundaryShift U y ≤
      (dirichletCount (equalVolBall U) (predict U y) : ℝ)

theorem equalBall_admissible (hU : IsFiniteVolOpen U) : IsFiniteVolOpen (equalVolBall U) := by
  have hp : 0 < unitBallVol d := (unitBall_example d).vol_pos
  have hv := hU.vol_pos
  have hr : 0 < volRadius U := Real.rpow_pos_of_pos (div_pos hv hp) _
  exact ⟨Metric.isOpen_ball,Metric.isOpen_ball.measure_pos volume
    ⟨0,Metric.mem_ball_self hr⟩,Metric.isBounded_ball.measure_lt_top⟩

theorem count_buffer {s j q p : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/4)) (hj : 0 ≤ j)
    (hq : 0 ≤ q) (hq' : 2*q ≤ s/16) (hp : p ≤ q) :
    let y := j*(1+(1+s/2)*q)
    j + s/4 * (j*q) ≤ y - (1+s/8)*y*p := by
  intro y
  have hs0 := hs.1
  have hyn : 0 ≤ y := by unfold y; positivity
  have h1 : 1+(1+s/2)*q ≤ 1+s/16 := by nlinarith [hs.2]
  have h2 : (1+s/8)*(1+(1+s/2)*q) ≤ 1+s/4 := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1+s/8)
    nlinarith [hs.2]
  have h3 := mul_le_mul_of_nonneg_left hp (show 0 ≤ (1+s/8)*y by positivity)
  have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hj hq)
  unfold y at *
  linarith only [h3,h4]

theorem advance_buffer {s j q : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/4)) (hj : 0 ≤ j)
    (hq : 0 ≤ q) :
    j*(1+(1+s/2)*q) ≤ j*(1+(1-s/4)*((1+s)*q)) := by
  apply mul_le_mul_of_nonneg_left _ hj
  apply add_le_add_right
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [hs.1,hs.2]) hq

theorem count_to_ball (hd : 2 ≤ d) (hU : IsFiniteVolOpen U)
    {j k : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/4))
    (hq : 0 ≤ boundaryShift U j) (hq' : 2 * boundaryShift U j ≤ s/16)
    (hcount : ∀ y : ℝ, (j:ℝ) ≤ y →
      y - (1+s/8)*y*boundaryShift U y ≤ (dirichletCount (equalVolBall U) (predict U y) : ℝ))
    (hk : (k:ℝ) ≤ s/4 * (j*boundaryShift U j))
    (hgain : advanced (s/4) (1+s) U j < dirichletEig U j) :
    dirichletEig (equalVolBall U) (j+k) < dirichletEig U j := by
  let y := (j:ℝ)*(1+(1+s/2)*boundaryShift U j)
  have hj0 : (0:ℝ) < j := by exact_mod_cast hj
  have hs0 := hs.1
  have hy : (j:ℝ) ≤ y := le_mul_of_one_le_right hj0.le
    (le_add_of_nonneg_right (by positivity))
  have hle : (j:ℝ)+k ≤ (dirichletCount (equalVolBall U) (predict U y) : ℝ) :=
    (add_le_add le_rfl hk).trans ((count_buffer hs hj0.le hq hq'
      (shift_anti hU hj0 hy)).trans (hcount y hy))
  have he := (le_dirichletCount_iff_eig_le (by omega : 1 ≤ d)
    (equalBall_admissible hU) (E := predict U y) (by omega : 1 ≤ j+k)).mp
    (by exact_mod_cast hle)
  exact he.trans_lt ((predict_le hU (hj0.le.trans hy) (advance_buffer hs hj0.le hq)).trans_lt hgain)

/-- Decrease the lower endpoint and count target, keeping the same
disjoint blocks, and weaken the predicate only inside their original range. -/
theorem map_blocks {lo hi width total lo' total' : ℝ} {g g' : ℕ → Prop}
    (hb : Blocks lo hi width total g) (hlo : lo' ≤ lo) (ht : total' ≤ total)
    (h : ∀ j : ℕ, lo ≤ j → g j → g' j) :
    Blocks lo' hi width total' g' := by
  obtain ⟨F,hF,hd,hc⟩ := hb
  refine ⟨F,?_,hd,ht.trans hc⟩
  intro B hB
  obtain ⟨a,b,hab,he,hl,hu,hw,hg⟩ := hF B hB
  refine ⟨a,b,hab,he,hlo.trans hl,hu,hw,?_⟩
  intro j hj
  have hj' := hj
  rw [he,Finset.mem_Icc] at hj'
  exact h j (hl.trans (Nat.cast_le.mpr hj'.1)) (hg j hj)

end DrumShape
