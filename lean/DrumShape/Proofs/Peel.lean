-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Overlap
public import DrumShape.Proofs.Coordinate
public import DrumShape.Proofs.CutRiesz
public import DrumShape.Proofs.LocalRatio

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {σ a E T w R V B : ℝ} {U : Set (Euc d)}

theorem open_finite_of_optional {f : Family} (h : Admissible f U ∨ U = ∅) :
    IsOpen U ∧ volume U ≠ ⊤ := by
  rcases h with h|rfl
  · exact ⟨h.1.1,h.1.2.2.ne⟩
  · simp

theorem stack_peel (hd : 2 ≤ d) (hp : SpectralProjection d) (hI : IMS d)
    (hL : SpectralLayers d) (hs : 0 ≤ σ)
    (hR : 0 < R) (hw : 0 < w) (hwR : w ≤ R) (z : Euc d)
    (hB : 0 ≤ B) (hcost : ∀ s : ℝ, 0 < s → s ≤ T → ∀ W : Set (Euc d),
      Admissible .stacks W ∨ W = ∅ → riesz W σ s ≤ B * vol W)
    (l : List (Fin d × Bool)) (hU : Admissible .stacks U ∨ U = ∅) (hV : vol U ≤ V)
    (hE : 0 < E) (ht : E + l.length * jump w = T) :
    ∃ G : Set (Euc d), (Admissible .stacks G ∨ G = ∅) ∧ G ⊆ U ∧
      U ∩ Metric.ball z (a*R) ⊆ G ∧
      (∀ x ∈ G, ∀ p ∈ l, side z p x < (a+4)*R) ∧
      riesz U σ E ≤ riesz G σ T + B * (vol U - vol G + l.length * (3*w*V/R)) := by
  induction l generalizing U E with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero] at ht
    exact ⟨U,hU,Subset.rfl,inter_subset_left,by simp,by simp [ht]⟩
  | cons p l ih =>
    obtain ⟨ho,hf⟩ := open_finite_of_optional hU
    have hg := side_lip z p
    obtain ⟨c,hc,hvol⟩ := overlap_cut (a := a) hR hw ho hf hg
    let L := U ∩ lowerCut (side z p) c w
    let H := U ∩ upperCut (side z p) c w
    have hL' : Admissible .stacks L ∨ L = ∅ :=
      stacks_cap hU (lowerCut_open hg _ _) (side_convex z p c w).1
    have hH : Admissible .stacks H ∨ H = ∅ :=
      stacks_cap hU (upperCut_open hg _ _) (side_convex z p c w).2
    have hLV : vol L ≤ V := (measureReal_mono inter_subset_left hf).trans hV
    have hj : 0 < jump w := by unfold jump; positivity
    have he := add_pos hE hj
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at ht ⊢
    have ht' : E+jump w + l.length * jump w = T := by linarith
    obtain ⟨G,hG,hsub,hball,hinside,hprice⟩ := ih hL' hLV he ht'
    refine ⟨G,hG,hsub.trans inter_subset_left,?_,?_,?_⟩
    · intro x hx
      apply hball
      refine ⟨⟨hx.1,?_⟩,hx.2⟩
      change side z p x < c+2*w
      exact ((side_le p).trans_lt (Metric.mem_ball.mp hx.2)).trans (by linarith [hc.1])
    · intro x hx p' hp'
      rcases List.mem_cons.mp hp' with rfl|h
      · have hh : side z p' x < c+2*w := (hsub hx).2
        linarith only [hh,hc.2,hwR]
      exact hinside x hx p' h
    · have hest := cut_riesz (by omega) hp hI hL ho hf hg c hw hE hs
      have hbound := hcost _ he (by nlinarith [show 0 ≤ (l.length:ℝ) * jump w by positivity]) H hH
      have ho' : vol L + vol H ≤ vol U + 3*w*V/R :=
        hvol.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hV (by positivity)) hR.le))
      refine hest.trans ((add_le_add hprice hbound).trans ?_)
      linarith only [mul_le_mul_of_nonneg_left ho' hB]

def sides (d : ℕ) := (Finset.univ : Finset (Fin d × Bool)).toList

theorem stack_cut (hd : 2 ≤ d) (hp : SpectralProjection d) (hI : IMS d)
    (hL : SpectralLayers d) (hs : 0 ≤ σ)
    (hC : 1 ≤ bestRatio d .stacks σ)
    (hR : 0 < R) (hw : 0 < w) (hwR : w ≤ R) (z : Euc d) (a : ℝ)
    (hU : Admissible .stacks U) (hV : vol U = R^d)
    (ht : 1 + (sides d).length * jump w = T) :
    ∃ G : Set (Euc d), (Admissible .stacks G ∨ G = ∅) ∧ G ⊆ U ∧
      U ∩ Metric.ball z (a*R) ⊆ G ∧ G ⊆ cubeAt z ((a+4)*R) ∧
      riesz U σ 1 ≤ riesz G σ T +
        bestRatio d .stacks σ * weylConst σ d * T^((d:ℝ)/2+σ) *
          (R^d - vol G + (sides d).length * (3*w*R^d/R)) := by
  have hj : 0 < jump w := by unfold jump; positivity
  have ht0 : 0 < T := ht ▸ by positivity
  have hc := zero_lt_one.trans_le hC
  have hW := weylConst_pos hs d
  let B := bestRatio d .stacks σ * weylConst σ d * T^((d:ℝ)/2+σ)
  have hcost : ∀ s : ℝ, 0 < s → s ≤ T → ∀ W : Set (Euc d),
      Admissible .stacks W ∨ W = ∅ → riesz W σ s ≤ B * vol W := by
    intro s h h' W hW'
    refine (local_ratio (by omega) hs h hW').trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow h.le h' (by positivity)) (by positivity)) ENNReal.toReal_nonneg
  obtain ⟨G,hg,hgu,hbg,hh,he⟩ := stack_peel (a := a) hd hp hI hL hs hR hw hwR z
    (show 0 ≤ B by unfold B; positivity) hcost (sides d) (Or.inl hU) hV.le one_pos ht
  rw [hV] at he
  refine ⟨G,hg,hgu,hbg,?_,he⟩
  intro x hx i
  refine abs_lt.mpr ⟨?_,?_⟩
  · have h : z i - x i < (a+4)*R := hh x hx (i,false) (by simp [sides])
    linarith
  exact hh x hx (i,true) (by simp [sides])

end DrumShape
