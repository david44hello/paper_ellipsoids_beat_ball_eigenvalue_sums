-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace DrumShape

/-- Successively closer multiplicative approximations with known
asymptotic values determine a single positive limiting surface cost. -/
theorem relative_squeeze (F b : ℝ → ℝ)
    (h : ∀ q ∈ Ioo (0:ℝ) 1, 0 < b q ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ R in atTop, b q - ε ≤ (1+q)*F R ∧ (1-q)*F R ≤ b q + ε) :
    ∃ s : ℝ, 0 < s ∧ Tendsto F atTop (𝓝 s) ∧ Tendsto b (𝓝[>] 0) (𝓝 s) ∧
      ∀ q ∈ Ioo (0:ℝ) 1, (1-q)*s ≤ b q ∧ b q ≤ (1+q)*s := by
  let A : Set ℝ := {x | ∀ᶠ R in atTop, x ≤ F R}
  have hupper (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) (x : ℝ) (hx : x ∈ A) :
      (1-q)*x ≤ b q := by
    by_contra! hn
    have he : 0 < ((1-q)*x - b q)/2 := by linarith
    obtain ⟨R,hx',_,hu⟩ := (Filter.Eventually.and (show ∀ᶠ R in atTop, x ≤ F R from hx)
      ((h q hq).2 _ he)).exists
    linarith [mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr hq.2.le)]
  have hhalf : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have hbd : BddAbove A := by
    refine ⟨2*b (1/2),fun x hx => ?_⟩
    linarith [hupper _ hhalf x hx]
  have hpos := (h _ hhalf).1
  have hlo : b (1/2)/3 ∈ A := by
    filter_upwards [(h _ hhalf).2 _ (half_pos hpos)] with R hR
    linarith [hR.1]
  have hne : A.Nonempty := ⟨_,hlo⟩
  let s := sSup A
  have hs : 0 < s := lt_of_lt_of_le (by positivity : 0 < b (1/2)/3) (le_csSup hbd hlo)
  have hrange (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) :
      (1-q)*s ≤ b q ∧ b q ≤ (1+q)*s := by
    have hp := sub_pos.mpr hq.2
    have hp' : 0 < 1+q := by linarith [hq.1]
    constructor
    · rw [mul_comm, ← le_div_iff₀ hp]
      exact csSup_le hne fun x hx => (le_div_iff₀ hp).mpr (by
        rw [mul_comm]; exact hupper q hq x hx)
    · by_contra! hn
      let ε := (b q - (1+q)*s)/2
      have he : 0 < ε := by unfold ε; linarith
      have hmem : (b q - ε)/(1+q) ∈ A := by
        filter_upwards [(h q hq).2 ε he] with R hR
        rw [div_le_iff₀ hp',mul_comm]
        exact hR.1
      have hw := (div_le_iff₀ hp').mp (show (b q - ε)/(1+q) ≤ s from le_csSup hbd hmem)
      unfold ε at hw
      linarith
  have hqsmall : ∀ᶠ q in 𝓝[>] (0:ℝ), q ∈ Ioo (0:ℝ) 1 :=
    Ioo_mem_nhdsGT zero_lt_one
  have hb : Tendsto b (𝓝[>] (0:ℝ)) (𝓝 s) := by
    have hl : Tendsto (fun q : ℝ => (1-q)*s) (𝓝[>] 0) (𝓝 s) := by
      simpa using (show ContinuousWithinAt (fun q : ℝ => (1-q)*s) (Ioi 0) 0 by fun_prop).tendsto
    have hu : Tendsto (fun q : ℝ => (1+q)*s) (𝓝[>] 0) (𝓝 s) := by
      simpa using (show ContinuousWithinAt (fun q : ℝ => (1+q)*s) (Ioi 0) 0 by fun_prop).tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
      (hqsmall.mono fun q hq => (hrange q hq).1) (hqsmall.mono fun q hq => (hrange q hq).2)
  refine ⟨s,hs,?_,hb,hrange⟩
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup hne hx
    exact (show ∀ᶠ R in atTop, y ≤ F R from hy).mono fun R hR => hxy.trans_le hR
  · intro x hx
    have ht : Tendsto (fun q : ℝ => (1-q)*x - b q) (𝓝[>] 0) (𝓝 (x-s)) := by
      have hu := (show ContinuousWithinAt (fun q : ℝ => (1-q)*x) (Ioi 0) 0 by fun_prop).tendsto
      simpa using hu.sub hb
    obtain ⟨q,hq,hpos'⟩ := (hqsmall.and (ht.eventually (lt_mem_nhds (sub_pos.mpr hx)))).exists
    have he : 0 < ((1-q)*x - b q)/2 := half_pos hpos'
    filter_upwards [(h q hq).2 _ he] with R hR
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hq.2.le)
    linarith [hR.2]

end DrumShape
