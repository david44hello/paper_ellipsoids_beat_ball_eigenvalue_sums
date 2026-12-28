-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Patch

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {ι : Type} {u : ι → Site d} {V O : Set (Euc d)} {a w : ℝ} {i : Fin d}
variable {x : Euc d}

theorem changes_subset (hw : 0 < w) : changes u a w ⊆ covered u a := by
  apply iUnion_mono
  intro j
  exact (u j).core_mem (sub_lt_self _ hw)

namespace Sites

variable (hu : Sites V i a u) (hw : 1 ≤ w) (ha : 10*w < a) (hO : matchesCell O (halfModel i) a w)

include hu hw ha hO in
theorem off_cores (hx : x ∉ changes u a w) :
    x ∈ pasteCells u a w V O ↔ x ∈ V := by
  refine ⟨?_,fun h => Or.inl ⟨h,hx⟩⟩
  rintro (h|h)
  · exact h.1
  obtain ⟨j,hj,hc⟩ := mem_iUnion.mp h
  have hn : x ∉ (u j).core (a-w) := fun h => hx (mem_iUnion.mpr ⟨j,h⟩)
  have hs : (u j).coords x ∈ O \ {v | gauge v ≤ a-w} := ⟨hc,hn⟩
  rw [hO.2] at hs
  exact (hu.flat j x ((u j).cell_mono (by linarith : a ≤ 3*a) hj)).mpr hs.1

include hu hw ha hO in
theorem inside_tile (j : ι) (hj : x ∈ (u j).cell a) :
    x ∈ pasteCells u a w V O ↔ (u j).coords x ∈ O := by
  refine ⟨?_,fun h => Or.inr (mem_iUnion.mpr ⟨j,hj,h⟩)⟩
  rintro (⟨hv,hn⟩|h)
  · have hm := (hu.flat j x ((u j).cell_mono (by linarith : a ≤ 3*a) hj)).mp hv
    have hg : (u j).coords x ∉ {v | gauge v ≤ a-w} :=
      fun h => hn (mem_iUnion.mpr ⟨j,h⟩)
    have hs : (u j).coords x ∈ halfModel i \ {v | gauge v ≤ a-w} := ⟨hm,hg⟩
    rw [← hO.2] at hs
    exact hs.1
  obtain ⟨k,hk,hc⟩ := mem_iUnion.mp h
  by_cases he : j = k
  · rwa [he]
  exact (Set.disjoint_left.mp (hu.disjoint he) hj hk).elim

include hu hw ha hO in
theorem agrees_near (j : ι) (hx : x ∈ (u j).cell a) (y : Euc d)
    (hy : y ∈ Metric.ball x (w + (a-(u j).radius x))) :
    y ∈ ((u j).coords ⁻¹' O) ↔ y ∈ pasteCells u a w V O := by
  have h0 : (u j).radius x < a := hx
  by_cases hh : y ∈ (u j).cell a
  · exact (hu.inside_tile hw ha hO j hh).symm
  have hn : a ≤ (u j).radius y := le_of_not_gt hh
  have houter : y ∈ (u j).cell (3*a) := by
    change (u j).radius y < _
    linarith only [hw,ha,(abs_lt.mp (((u j).radius_bound y x).trans_lt (Metric.mem_ball.mp hy))).2]
  have hoff : y ∉ changes u a w := by
    intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    have hk' : (u k).radius y ≤ a-w := hk
    have hne : j ≠ k := by
      intro he
      subst k
      linarith
    have hdis := (hu.disjoint hne).mono ((u j).ball_inside x a) ((u k).ball_inside y a)
    have hd := (disjoint_ball_ball_iff (by linarith : 0 < a-(u j).radius x)
      (by linarith : 0 < a-(u k).radius y)).mp hdis
    have he := Metric.mem_ball.mp hy
    rw [dist_comm] at he
    linarith
  rw [hu.off_cores hw ha hO hoff,hu.flat j y houter,mem_preimage]
  have hne : (u j).coords y ∉ {v | gauge v ≤ a-w} := by
    change ¬(u j).radius y ≤ a-w
    linarith
  simpa only [Set.mem_sdiff,hne,not_false_eq_true,and_true] using
    Set.ext_iff.mp hO.2 ((u j).coords y)

end Sites

end DrumShape
