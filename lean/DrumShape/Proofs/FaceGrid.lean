-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.GridCenters

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

abbrev FaceIndex {d : ℕ} (i : Fin d) (n : ℕ) := ({l : Fin d // l ≠ i} → Fin n)

def faceCenter (a : ℝ) {i : Fin d} {n : ℕ} (j : FaceIndex i n) : Euc d :=
  WithLp.toLp 2 (fun l => if h : l ≠ i then
    a * (2 * ((j ⟨l,h⟩).val : ℝ) + 1 - n) else 0)

theorem faceIndex_card (i : Fin d) (n : ℕ) : Fintype.card (FaceIndex i n) = n^(d-1) := by
  classical
  have hc : Fintype.card {l : Fin d // l ≠ i} = d - 1 := by
    simp
  simp [FaceIndex, hc]

theorem faceCenter_zero {a : ℝ} {i : Fin d} {n : ℕ} (j : FaceIndex i n) :
    faceCenter a j i = 0 := by
  simp [faceCenter]

theorem faceCenter_inside {a : ℝ} {i : Fin d} {n : ℕ} (ha : 0 < a) (hn : 1 ≤ n)
    (j : FaceIndex i n) : gauge (faceCenter a j) ≤ ((n:ℝ)-1)*a := by
  classical
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  have hnonneg : 0 ≤ ((n : ℝ) - 1) * a :=
    mul_nonneg (sub_nonneg.mpr hnR) ha.le
  let J : Fin d → Fin n := fun l =>
    if h : l ≠ i then j ⟨l, h⟩ else ⟨0, by omega⟩
  have hJ := center_inner ha hn J
  change ‖WithLp.ofLp (faceCenter a j)‖ ≤ ((n : ℝ) - 1) * a
  apply (pi_norm_le_iff_of_nonneg hnonneg).2
  intro l
  by_cases hl : l ≠ i
  · have hcoord :=
      (norm_le_pi_norm (WithLp.ofLp (cellCenter a J)) l).trans hJ
    simpa [faceCenter, cellCenter, J, hl] using hcoord
  · have hli : l = i := by
      simpa only [ne_eq, not_not] using hl
    subst l
    simpa [faceCenter] using hnonneg

theorem faceCenter_apart {a : ℝ} {i : Fin d} {n : ℕ} (ha : 0 < a)
    (j k : FaceIndex i n) (h : j ≠ k) : 2*a ≤ gauge (faceCenter a j - faceCenter a k) := by
  classical
  have hex : ∃ l, j l ≠ k l := by
    by_contra! he
    exact h (funext he)
  obtain ⟨l, hl⟩ := hex
  let J : Fin d → Fin n := fun r =>
    if hr : r ≠ i then j ⟨r, hr⟩ else j l
  let K : Fin d → Fin n := fun r =>
    if hr : r ≠ i then k ⟨r, hr⟩ else j l
  have hJK : J ≠ K := by
    intro heq
    apply hl
    simpa [J, K, l.property] using congrFun heq l.val
  have hdiff :
      cellCenter a J - cellCenter a K = faceCenter a j - faceCenter a k := by
    ext r
    by_cases hr : r ≠ i
    · simp [cellCenter, faceCenter, J, K, hr]
    · have hri : r = i := by
        simpa only [ne_eq, not_not] using hr
      subst r
      simp [cellCenter, faceCenter, J, K]
  rw [← hdiff]
  exact center_apart ha J K hJK

end DrumShape
