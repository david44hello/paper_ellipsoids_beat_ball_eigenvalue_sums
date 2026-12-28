-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Advance

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Records
variable {U : Set (Euc d)} {ε κ z : ℝ}

def onSegment (ε κ : ℝ) (U : Set (Euc d)) (j : ℕ) : Prop :=
  ∀ t ∈ Icc (predict U j) (advanced ε κ U j),
    (∀ σ : ℝ, 0 ≤ σ → riesz U σ t < discrete U σ t) ∧
    ∀ σ ∈ Icc (0:ℝ) 1, (ε/8) * surfaceRatio σ d * scaledPerim U κ /
      Real.sqrt t ≤ deficit U σ t

def recordRank (ε κ : ℝ) (U : Set (Euc d)) (j : ℕ) : Prop :=
  advanced ε κ U j < dirichletEig U j ∧ onSegment ε κ U j

/-- The part of Section 13 that propagates a record surplus through the
energy interval, including the comparison with the discrete Weyl sum. -/
def Persistence (d : ℕ) : Prop :=
  ∀ ε ∈ Ioo (0:ℝ) (1/2), ∀ᶠ N : ℝ in atTop, ∀ U : Set (Euc d), IsFiniteVolOpen U →
    ∀ κ ∈ Icc (1:ℝ) 2, ∀ x ∈ Ioo (x0 ε) 1,
    κ * boundaryShift U (N*x) ∈ Icc (0:ℝ) (ε/1024) →
    0 < Z ε U κ (predict U (N*x)) → AllOrdersAt ε U κ (predict U (N*x)) →
    ∀ j : ℕ, (j:ℝ) ∈ Icc (lowerRank ε (N*x) (κ * boundaryShift U (N*x)))
      (upperRank ε (N*x) (κ * boundaryShift U (N*x))) → onSegment ε κ U j

/-- The perimeter multiplier can be changed before the ranks are selected. -/
def MultiplierBlocks (d : ℕ) : Prop :=
  ∀ ε ∈ Ioo (0:ℝ) (1/2), ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℝ in atTop,
    ∀ U : Set (Euc d), IsFiniteVolOpen U → ∀ κ ∈ Icc (1:ℝ) 2, AveragingBound ε N U κ →
      Blocks (ε^2*N/2^21) N (c*rankPower d N) (ε^2*N/2^30) (recordRank ε κ U)

theorem multiplier_blocks (hd : 2 ≤ d) (hA : AreaScaling d) (hp : 0 < ballArea d)
    (hm : RecordBounds d) (hpersist : Persistence d) : MultiplierBlocks d := by
  intro ε he
  obtain ⟨c,hc,hwin⟩ := shift_window hd hA hp he
  refine ⟨c,hc,?_⟩
  filter_upwards [hwin,hpersist ε he,eventually_gt_atTop 0] with N hw hper hN U hU κ hk hav
  have hk0 := zero_le_one.trans hk.1
  obtain ⟨h1,h2,h3⟩ := hm ε he N hN U hU
  have hR := (recordSet_many hd he.1 he.2 hN hU hk0 hav h1 h2 h3).2.2
  have hW : 0 ≤ c*rankPower d N := by unfold rankPower; positivity
  apply group_records hU he hN hk0 hW hR
  · intro x hx
    obtain ⟨hq,hsize⟩ := hw U hU κ hk x hx.1
    exact ⟨⟨hq.1,by linarith [hq.2,he.2]⟩,hsize⟩
  · intro x hx j hj
    have hx' := (x0_bounds he.1 he.2).1.trans hx.1.1
    have hz := mul_pos hN hx'
    have hq := (hw U hU κ hk x hx.1).1
    have hs := Z_pos_of_mem_recordSet (by omega) he.1 he.2 hN hU hk0 h1 hx
    have ho := allOrdersAt_of_mem_recordSet hd he.1 he.2 hN hU hk0 h1 hx
    exact ⟨advanced_rank hd hA hp hU he hk0 hz hq.1 hs ho hj,
      hper U hU κ hk x hx.1 hq hs ho j hj⟩

def AverageAtOne (d : ℕ) : Prop :=
  ∀ ε ∈ Ioo (0:ℝ) (1/2), ∀ᶠ N : ℝ in atTop, ∀ U : Set (Euc d), IsFiniteVolOpen U →
    AveragingBound ε N U 1

theorem blocks_from_average (hd : 2 ≤ d) (he : ε ∈ Ioo (0:ℝ) (1/2))
    (hA : AreaScaling d) (hp : 0 < ballArea d) (hm : RecordBounds d)
    (hpersist : Persistence d) (hav : AverageAtOne d) :
    BlocksConclusion d ε := by
  obtain ⟨c,hc,hb⟩ := multiplier_blocks hd hA hp hm hpersist ε he
  refine ⟨c,hc,?_⟩
  filter_upwards [hb,hav ε he] with N hN hA' U hU
  have hrank := hN U hU 1 ⟨le_rfl,by norm_num⟩ (hA' U hU)
  have heq : recordRank ε 1 U = improvedRank ε U := by
    funext j
    simp [recordRank,onSegment,advanced,improvedRank,improved,scaledPerim]
  rw [heq] at hrank
  exact hrank

end DrumShape
