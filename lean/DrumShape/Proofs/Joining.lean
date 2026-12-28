-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.HeatLocal
public import DrumShape.Proofs.CubeShell

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

def joinSet (U H : Set (Euc d)) (a w : ℝ) :=
  (U ∩ box d (a - 2*w)) ∪ (H ∩ {x | a - 4*w < gauge x})

variable {U H : Set (Euc d)} {a w : ℝ} {x : Euc d}

theorem joinSet_open (ho : IsOpen U) (hh : IsOpen H) (a w : ℝ) :
    IsOpen (joinSet U H a w) := by
  have hc : Continuous (gauge (d := d)) :=
    (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).continuous.norm
  exact (ho.inter (box_open d (a - 2*w))).union
    (hh.inter (isOpen_lt continuous_const hc))

theorem joinSet_outside (hw : 0 < w) :
    joinSet U H a w \ {x | gauge x ≤ a - w} =
      H \ {x | gauge x ≤ a - w} := by
  ext x
  by_cases hx : gauge x ≤ a - w
  · simp [hx]
  have h₁ : ¬ gauge x < a - 2*w := by linarith
  have h₂ : a - 4*w < gauge x := by linarith
  simp [joinSet, box, h₁, h₂]

namespace HeatSum

variable (J : HeatSum)

theorem j_joinSet_inner (hd : 2 ≤ d) (hb : BridgeLaw d) (ho : IsOpen U)
    (hh : IsOpen H) (hw : 0 < w) (_ha : 10*w < a)
    (hx : x ∈ box d (a - 5*w)) :
    J.j (joinSet U H a w) x - J.j U x ≤ J.tail d (a - 4*w - gauge x) := by
  change gauge x < a - 5*w at hx
  have hr : 0 < a - 4*w - gauge x := by linarith
  have hagree : ∀ y ∈ Metric.ball x (a - 4*w - gauge x),
      y ∈ U ↔ y ∈ joinSet U H a w := by
    intro y hy
    have hg := (abs_lt.mp ((gauge_le_dist y x).trans_lt (Metric.mem_ball.mp hy))).2
    have h₁ : gauge y < a - 2*w := by linarith
    have h₂ : ¬ a - 4*w < gauge y := by linarith
    simp [joinSet, box, h₁, h₂]
  exact (abs_le.mp (J.lemma_8_2 (by omega) hb ho
    (joinSet_open ho hh a w) hr hagree).1).2

theorem j_joinSet_shell (hd : 2 ≤ d) (hb : BridgeLaw d) (ho : IsOpen U)
    (hh : IsOpen H) (hw : 0 < w) (_ha : 10*w < a)
    (_hx : x ∈ box d a \ box d (a - 5*w)) :
    J.j (joinSet U H a w) x - J.j U x ≤
      2 * J.ell U x + J.ell H x + J.tail d w +
        (symmDiff U H).indicator (fun _ => J.size) x := by
  have hd' : 1 ≤ d := by omega
  have hj := joinSet_open ho hh a w
  have hu := J.ell_nonneg U x
  have hv := J.ell_nonneg H x
  have ht := J.tail_pos d w
  have hbound : J.j (joinSet U H a w) x - J.j U x ≤
      J.ell (joinSet U H a w) x + J.ell U x := by
    linarith only [(abs_le.mp (J.abs_le_ell (joinSet U H a w) x)).2,
      (abs_le.mp (J.abs_le_ell U x)).1]
  by_cases hdiff : x ∈ symmDiff U H
  · rw [indicator_of_mem hdiff]
    linarith only [hbound, J.ell_le_size (joinSet U H a w) x, hu, hv, ht]
  rw [indicator_of_notMem hdiff, add_zero]
  by_cases hxU : x ∈ U
  · have hxH : x ∈ H := by
      by_contra hn
      exact hdiff (Or.inl ⟨hxU, hn⟩)
    have hdist {y : Euc d} (hy : y ∈ Metric.ball x w) :
        -w < gauge y - gauge x ∧ gauge y - gauge x < w :=
      abs_lt.mp ((gauge_le_dist y x).trans_lt (Metric.mem_ball.mp hy))
    rcases le_or_gt (gauge x) (a - 3*w) with hg | hg
    · have hsub : U ∩ Metric.ball x w ⊆ joinSet U H a w := by
        rintro y ⟨hy, hyw⟩
        refine Or.inl ⟨hy, ?_⟩
        change gauge y < a - 2*w
        linarith only [hg, (hdist hyw).2]
      have hloc := J.ell_local_mono hd' hb ho hj hw hxU hsub
      linarith only [hbound, hloc, hv]
    · have hsub : H ∩ Metric.ball x w ⊆ joinSet U H a w := by
        rintro y ⟨hy, hyw⟩
        refine Or.inr ⟨hy, ?_⟩
        change a - 4*w < gauge y
        linarith only [hg, (hdist hyw).1]
      have hloc := J.ell_local_mono hd' hb hh hj hw hxH hsub
      linarith only [hbound, hloc, hu]
  · have hxH : x ∉ H := fun h => hdiff (Or.inr ⟨h, hxU⟩)
    have hxJ : x ∉ joinSet U H a w := by
      simp [joinSet, hxU, hxH]
    rw [J.j_off hxJ, J.j_off hxU]
    linarith only [hu, hv, ht]

end HeatSum
end DrumShape
