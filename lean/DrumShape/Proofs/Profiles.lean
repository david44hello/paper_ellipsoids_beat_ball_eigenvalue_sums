-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import DrumShape.Proofs.Dilation
public import DrumShape.Proofs.Squeeze

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

def Relative (X Y : Set (Euc d) → ℝ) (q : ℝ) : Prop :=
  ∀ U, IsOpen U → volume U ≠ ⊤ → (1-q)*X U ≤ Y U ∧ Y U ≤ (1+q)*X U

/-- Sending the relative tolerance to zero. The coefficient is positive
so that multiplication stays continuous even at infinite perimeter. -/
theorem profile_transfer {X : Set (Euc d) → ℝ} {s : ℝ} (hs : 0 < s)
    (b : ℝ → ℝ) (hb : Tendsto b (𝓝[>] 0) (𝓝 s))
    (h : ∀ q ∈ Ioo (0:ℝ) 1, ∃ Y, Relative X Y q ∧ ProfileLower Y (b q)) :
    ProfileLower X s := by
  intro R U C hR hU k hk y A hy hA
  let P : EReal := ∑ j, (perimeter (A j) : EReal)
  have hs' : (s : EReal) ≠ 0 := by exact_mod_cast hs.ne'
  have ht : Tendsto (fun q => P * (b q : EReal)) (𝓝[>] (0:ℝ)) (𝓝 (P * (s:EReal))) :=
    EReal.Tendsto.const_mul (EReal.tendsto_coe.mpr hb) (Or.inr hs') (Or.inr hs')
  rw [mul_comm (s:EReal)]
  apply (le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).mpr
  intro z hz
  obtain ⟨x,hzx,hx⟩ := EReal.lt_iff_exists_real_btwn.mp hz
  have hu : Tendsto (fun q : ℝ => (↑((1+q)*x) : EReal)) (𝓝[>] 0) (𝓝 (x:EReal)) := by
    apply EReal.tendsto_coe.mpr
    simpa using (show ContinuousWithinAt (fun q : ℝ => (1+q)*x) (Ioi 0) 0 by fun_prop).tendsto
  obtain ⟨q,hq,hlt⟩ := ((show ∀ᶠ q in 𝓝[>] (0:ℝ), q ∈ Ioo (0:ℝ) 1 from
    Ioo_mem_nhdsGT zero_lt_one).and (hu.eventually_lt ht hx)).exists
  obtain ⟨Y,hrel,hY⟩ := h q hq
  have he := hY R U C hR hU k hk y A hy hA
  rw [mul_comm (b q:EReal)] at he
  filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le he),
    hR.eventually (eventually_gt_atTop 0)] with i hi hRi
  have hi' := EReal.coe_lt_coe_iff.mp hi
  have hv := lt_of_le_of_lt (hU i).2 ENNReal.ofReal_lt_top
  have hbound := mul_le_mul_of_nonneg_left (hrel _ (hU i).1 hv.ne).2
    (Real.rpow_nonneg hRi.le (1 - (d:ℝ)))
  refine hzx.trans (EReal.coe_lt_coe_iff.mpr ?_)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+q by linarith [hq.1])
  linarith only [hi', hbound]

/-- A uniform heat-loss error is relative to any coercive deficit. -/
theorem relative_from_loss {X Y : Set (Euc d) → ℝ} {c q : ℝ} (hq : 0 ≤ q)
    (hX : ∀ U, IsOpen U → volume U ≠ ⊤ → c * loss U 1 ≤ X U)
    (hY : ∀ U, IsOpen U → volume U ≠ ⊤ → |Y U-X U| ≤ (q*c)*loss U 1) :
    Relative X Y q := by
  intro U ho hv
  have hx := mul_le_mul_of_nonneg_left (hX U ho hv) hq
  obtain ⟨hl,hu⟩ := abs_le.mp (hY U ho hv)
  constructor <;> linarith

end DrumShape
