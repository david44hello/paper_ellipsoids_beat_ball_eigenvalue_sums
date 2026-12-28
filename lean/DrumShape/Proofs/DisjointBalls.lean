-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Profiles

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
namespace DrumShape

variable {d k : ℕ}

section
variable [Nonempty (Fin k)] (c : Fin k → Euc d)

/-- Distance to the nearest of a nonempty finite family of centers. -/
def nearestDist (x : Euc d) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => dist x (c j))

theorem nearestDist_le_iff (x : Euc d) (t : ℝ) :
    nearestDist c x ≤ t ↔ ∃ j, dist x (c j) ≤ t := by
  simp [nearestDist, Finset.inf'_le_iff]

theorem abs_nearestDist_sub_le (x y : Euc d) :
    |nearestDist c x - nearestDist c y| ≤ dist x y := by
  have h (u v : Euc d) : nearestDist c u ≤ dist u v + nearestDist c v := by
    obtain ⟨j,hj⟩ := (nearestDist_le_iff c v (nearestDist c v)).mp le_rfl
    exact (nearestDist_le_iff c u _).mpr
      ⟨j, (dist_triangle u v (c j)).trans (add_le_add le_rfl hj)⟩
  have hyx := h y x
  rw [dist_comm y x] at hyx
  exact abs_le.mpr ⟨by linarith only [hyx], by linarith only [h x y]⟩

theorem nearestDist_sublevel (t : ℝ) :
    {x | nearestDist c x ≤ t} = ⋃ j, Metric.closedBall (c j) t := by
  ext x
  simp only [mem_ofPred_eq, nearestDist_le_iff, mem_iUnion, Metric.mem_closedBall]

end

/-- The rescaled profile balls are eventually disjoint simultaneously
for all radii up to twice the prescribed scale. -/
theorem eventually_pairwise_disjoint_closedBall
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {y : ℕ → Fin k → Euc d}
    (hy : ∀ j l, j ≠ l → Tendsto (fun i => dist (y i j) (y i l)) atTop atTop)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in atTop, ∀ t : ℝ, t ≤ 2 * r * R i →
      Pairwise (fun j l => Disjoint
        (Metric.closedBall (R i • y i j) t)
        (Metric.closedBall (R i • y i l) t)) := by
  have hsep : ∀ᶠ i in atTop, ∀ j l : Fin k, j ≠ l →
      4 * r < dist (y i j) (y i l) := by
    refine Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun l => ?_
    by_cases hjl : j = l
    · exact Eventually.of_forall fun _ h => (h hjl).elim
    · filter_upwards [(hy j l hjl).eventually (eventually_gt_atTop (4 * r))] with i hi
      exact fun _ => hi
  filter_upwards [hR.eventually (eventually_ge_atTop r), hsep] with i hRi hi
  have hpos : 0 < R i := hr.trans_le hRi
  intro t ht j l hjl
  refine Set.disjoint_left.mpr fun x hxj hxl => ?_
  have hle : dist (R i • y i j) (R i • y i l) ≤ t + t := by
    refine (dist_triangle _ x _).trans (add_le_add ?_ (Metric.mem_closedBall.mp hxl))
    rw [dist_comm]
    exact Metric.mem_closedBall.mp hxj
  rw [dist_smul₀, Real.norm_of_nonneg hpos.le] at hle
  have hlt := mul_lt_mul_of_pos_left (hi j l hjl) hpos
  linarith only [hle, hlt, ht]

end DrumShape
