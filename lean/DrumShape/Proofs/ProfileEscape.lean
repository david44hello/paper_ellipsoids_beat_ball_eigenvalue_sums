-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Profiles

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

def BoundedLower (Y : Set (Euc d) → ℝ) (b : ℝ) : Prop :=
  ∀ (R : ℕ → ℝ) (U : ℕ → Set (Euc d)) (C : ℝ), Tendsto R atTop atTop →
    (∀ i, IsOpen (U i) ∧ volume (U i) ≤ ENNReal.ofReal (C * R i ^ d)) →
    ∀ (k : ℕ), 1 ≤ k → ∀ (y : ℕ → Fin k → Euc d) (A : Fin k → Set (Euc d)),
    (∀ j l, j ≠ l → Tendsto (fun i => dist (y i j) (y i l)) atTop atTop) →
    (∀ j, MeasurableSet (A j) ∧
      localLimit (fun i => translateSet (scaled (R i) (U i)) (-y i j)) (A j)) →
    ∀ L : ℝ, Tendsto (fun i => R i ^ (1 - (d : ℝ)) * Y (U i)) atTop (𝓝 L) →
    (b : EReal) * (∑ j, (perimeter (A j) : EReal)) ≤ (L : EReal)

theorem profileLower_of_bounded {Y : Set (Euc d) → ℝ} {b : ℝ}
    (hY : ∀ U, IsOpen U → volume U ≠ ⊤ → 0 ≤ Y U)
    (hb : 0 < b) (h : BoundedLower Y b) : ProfileLower Y b := by
  intro R U C hR hU k hk y A hy hA
  let f : ℕ → EReal := fun i => ((R i ^ (1 - (d : ℝ)) * Y (U i) : ℝ) : EReal)
  change _ ≤ liminf f atTop
  by_cases ht : liminf f atTop = ⊤
  · rw [ht]
    exact le_top
  have h0 : ((0 : ℝ) : EReal) ≤ liminf f atTop := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hR.eventually (eventually_gt_atTop 0)] with i hi
    have hv := lt_of_le_of_lt (hU i).2 ENNReal.ofReal_lt_top
    exact EReal.coe_le_coe_iff.mpr (mul_nonneg
      (Real.rpow_nonneg hi.le (1 - (d : ℝ))) (hY _ (hU i).1 hv.ne))
  have hbot : liminf f atTop ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le h0).ne'
  obtain ⟨L,hL⟩ : ∃ L : ℝ, (L : EReal) = liminf f atTop :=
    ⟨_, EReal.coe_toReal ht hbot⟩
  let u (n : ℕ) : ℝ := L + b * (1 / ((n : ℝ) + 1))
  have hu : Tendsto (fun n => (u n : EReal)) atTop (𝓝 (liminf f atTop)) := by
    rw [← hL]
    apply EReal.tendsto_coe.mpr
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := L)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul b)
  have hnext (n m : ℕ) : ∃ i, m < i ∧ f i < (u n : EReal) := by
    have hlt : liminf f atTop < (u n : EReal) := by
      rw [← hL]
      apply EReal.coe_lt_coe_iff.mpr
      unfold u
      exact lt_add_of_pos_right _ (mul_pos hb (by positivity))
    by_contra hn
    apply hlt.not_ge
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop m] with i hi
    exact le_of_not_gt fun hfi => hn ⟨i,hi,hfi⟩
  choose g hg using hnext
  let φ : ℕ → ℕ := Nat.rec (g 0 0) (fun n i => g (n+1) i)
  have hφ : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    exact (hg (n+1) (φ n)).1
  have hupper (n : ℕ) : f (φ n) < (u n : EReal) := by
    cases n with
    | zero => exact (hg 0 0).2
    | succ n => exact (hg (n+1) (φ n)).2
  have hlim : Tendsto (fun n => f (φ n)) atTop (𝓝 (liminf f atTop)) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro x hx
      have hx' : ∀ᶠ i in atTop, x < f i := eventually_lt_of_lt_liminf hx
      exact hφ.tendsto_atTop.eventually hx'
    · intro x hx
      exact ((tendsto_order.1 hu).2 x hx).mono fun n hn => (hupper n).trans hn
  rw [← hL] at hlim ⊢
  refine h (R ∘ φ) (U ∘ φ) C (hR.comp hφ.tendsto_atTop)
    (fun i => hU (φ i)) k hk (y ∘ φ) A
    (fun j l hjl => (hy j l hjl).comp hφ.tendsto_atTop)
    (fun j => ⟨(hA j).1, fun r hr => ((hA j).2 r hr).comp hφ.tendsto_atTop⟩)
    L ?_
  apply EReal.tendsto_coe.mp
  exact hlim

end DrumShape
