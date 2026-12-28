-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.GridCenters
public import DrumShape.Proofs.CubeLower

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {a w : ℝ} {n : ℕ} {O : Set (Euc d)}

theorem gauge_triangle (x y z : Euc d) :
    gauge (x-z) ≤ gauge (y-x) + gauge (y-z) := by
  have h := norm_sub_le (WithLp.ofLp (y-z)) (WithLp.ofLp (y-x))
  have he : WithLp.ofLp (y-z) - WithLp.ofLp (y-x) = WithLp.ofLp (x-z) := by
    change WithLp.ofLp (y-z-(y-x)) = _
    congr 1
    abel
  rw [he,add_comm] at h
  exact h

theorem gauge_add (x y : Euc d) : gauge x ≤ gauge (x-y) + gauge y := by
  have h := norm_add_le (WithLp.ofLp (x-y)) (WithLp.ofLp y)
  have he : WithLp.ofLp (x-y) + WithLp.ofLp y = WithLp.ofLp x := by
    change WithLp.ofLp (x-y+y) = _
    rw [sub_add_cancel]
  rw [he] at h
  exact h

theorem gauge_near {x y z : Euc d} {r : ℝ} (h : y ∈ Metric.ball x r) :
    gauge (y-z) < r + gauge (x-z) := by
  have hh := (gauge_le_dist (y-z) (x-z)).trans_lt
    (show dist (y-z) (x-z) < r by rw [dist_sub_right];exact h)
  exact sub_lt_iff_lt_add.mp (abs_lt.mp hh).2

theorem translated_open (ho : IsOpen O) (z : Euc d) : IsOpen (translateSet O z) :=
  ho.preimage (continuous_id.sub continuous_const)

theorem integral_translated (f : Euc d → ℝ) (B : Set (Euc d)) (z : Euc d) :
    (∫ x in translateSet B z, f x) = ∫ x in B, f (x+z) := by
  have h := (measurePreserving_sub_right (volume : Measure (Euc d)) z).setIntegral_preimage_emb
    (MeasurableEquiv.subRight z).measurableEmbedding (fun x => f (x+z)) B
  change (∫ x in (fun y => y-z) ⁻¹' B, f x) = _
  simpa only [sub_add_cancel] using h

theorem HeatSum.j_translate (J : HeatSum) (hb : BridgeLaw d) (ho : IsOpen O)
    (z x : Euc d) : J.j (translateSet O z) x = J.j O (x-z) := by
  unfold j
  refine Finset.sum_congr rfl fun t ht => congrArg (J.coeff t * ·) ?_
  have h := density_rigid hb (J.time_pos ht) ho (LinearIsometryEquiv.refl ℝ (Euc d)) (-z) x
  have he : (fun y : Euc d => -z + LinearIsometryEquiv.refl ℝ (Euc d) y) =
      (fun y => y-z) := by
    funext y
    change -z+y = y-z
    rw [sub_eq_add_neg,add_comm]
  change density ((fun y : Euc d => y-z) ⁻¹' O) _ x = _
  rw [← he]
  exact h.trans (congrArg (density O (t+1)) (congrFun he x))

def tile (a : ℝ) (j : Fin d → Fin n) := translateSet (box d a) (cellCenter a j)

def housing (d n : ℕ) (a : ℝ) := box d (((n:ℝ)+2)*a)

theorem tile_disjoint (ha : 0 < a) : Pairwise
    (fun j k : Fin d → Fin n => Disjoint (tile a j) (tile a k)) := by
  intro j k hjk
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  change gauge (x-cellCenter a j) < a at hx
  change gauge (x-cellCenter a k) < a at hy
  linarith only [hx,hy,center_apart ha j k hjk,gauge_triangle (cellCenter a j) x (cellCenter a k)]

theorem tile_inside (ha : 0 < a) (hn : 1 ≤ n) (j : Fin d → Fin n) :
    tile a j ⊆ housing d n a := by
  intro x hx
  change gauge (x-cellCenter a j) < a at hx
  change gauge x < ((n:ℝ)+2)*a
  linarith only [ha,hx,gauge_add x (cellCenter a j),center_inner ha hn j]

def perforate (O : Set (Euc d)) (a : ℝ) (n : ℕ) :=
  housing d n a ∩ ⋂ j : Fin d → Fin n, translateSet O (cellCenter a j)

theorem perforate_open (ho : IsOpen O) (a : ℝ) (n : ℕ) : IsOpen (perforate O a n) :=
  (box_open _ _).inter (isOpen_iInter_of_finite fun _ => translated_open ho _)

theorem perforate_agrees (hw : 1 ≤ w) (ha : 10*w < a) (hn : 1 ≤ n)
    (hO : matchesCell O univ a w) (j : Fin d → Fin n) {x : Euc d}
    (_hx : x ∈ tile a j) (y : Euc d)
    (hy : y ∈ Metric.ball x (w+(a-gauge (x-cellCenter a j)))) :
    y ∈ translateSet O (cellCenter a j) ↔ y ∈ perforate O a n := by
  have ha' : 0 < a := by linarith
  have hnear : gauge (y-cellCenter a j) < a+w := by
    linarith only [gauge_near (z := cellCenter a j) hy]
  refine ⟨fun h => ⟨?_,mem_iInter.mpr fun k => ?_⟩, fun h => mem_iInter.mp h.2 j⟩
  · change gauge y < ((n:ℝ)+2)*a
    linarith only [ha,hw,hnear,gauge_add y (cellCenter a j),center_inner ha' hn j]
  · by_cases he : j = k
    · exact he ▸ h
    have hfar : a-w < gauge (y-cellCenter a k) := by
      linarith only [center_apart ha' j k he,hnear,
        gauge_triangle (cellCenter a j) y (cellCenter a k)]
    have hs : y-cellCenter a k ∈ (univ : Set (Euc d)) \ {u | gauge u ≤ a-w} :=
      ⟨mem_univ _,not_le.mpr hfar⟩
    rw [← hO.2] at hs
    exact hs.1

end DrumShape
