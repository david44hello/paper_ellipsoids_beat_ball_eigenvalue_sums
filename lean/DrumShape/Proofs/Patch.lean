-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Frame
public import DrumShape.Proofs.Perforate

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace Site
variable (u : Site d) {a r : ℝ} {x : Euc d}

def world (x : Euc d) := u.z + u.A.symm x
def radius (x : Euc d) := gauge (u.coords x)
def core (a : ℝ) := {x | u.radius x ≤ a}

theorem coords_world (x : Euc d) : u.coords (u.world x) = x := by
  simp [world,coords,localCoord]

theorem world_coords (x : Euc d) : u.world (u.coords x) = x := by
  simp [world,coords,localCoord]

theorem coords_cont : Continuous u.coords :=
  u.A.continuous.comp (continuous_id.sub continuous_const)

theorem radius_cont : Continuous u.radius :=
  ((PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).continuous.norm).comp u.coords_cont

theorem radius_bound (x y : Euc d) : |u.radius x - u.radius y| ≤ dist x y := by
  have h := gauge_le_dist (u.coords x) (u.coords y)
  unfold coords localCoord at h
  rw [u.A.isometry.dist_eq,dist_sub_right] at h
  exact h

theorem cell_open (a : ℝ) : IsOpen (u.cell a) := localCube_open _ _ _

theorem core_closed (a : ℝ) : IsClosed (u.core a) := isClosed_le u.radius_cont continuous_const

theorem cell_mono (h : a ≤ r) : u.cell a ⊆ u.cell r := cube_mono _ _ h

theorem core_mem (h : a < r) : u.core a ⊆ u.cell r :=
  fun _ hx => lt_of_le_of_lt hx h

theorem ball_inside (x : Euc d) (a : ℝ) :
    Metric.ball x (a-u.radius x) ⊆ u.cell a := by
  intro y hy
  have h := (abs_lt.mp ((u.radius_bound y x).trans_lt (Metric.mem_ball.mp hy))).2
  change u.radius y < a
  linarith only [h]

theorem coords_preserving : MeasurePreserving u.coords volume volume :=
  u.A.measurePreserving.comp (measurePreserving_sub_right volume u.z)

theorem coords_emb : MeasurableEmbedding u.coords :=
  u.A.toMeasurableEquiv.measurableEmbedding.comp (MeasurableEquiv.subRight u.z).measurableEmbedding

theorem measure_in (V : Set (Euc d)) : volume (u.coords ⁻¹' V) = volume V :=
  u.coords_preserving.measure_preimage_emb u.coords_emb _

theorem integrate (f : Euc d → ℝ) (V : Set (Euc d)) :
    (∫ x in u.coords ⁻¹' V, f x) = ∫ y in V, f (u.world y) := by
  have h := u.coords_preserving.setIntegral_preimage_emb u.coords_emb (fun y => f (u.world y)) V
  simp_rw [u.world_coords] at h
  exact h

theorem cell_finite (a : ℝ) : volume (u.cell a) ≠ ⊤ :=
  (u.measure_in (box d a)).trans_ne (box_finite _ _)

theorem cell_volume (ha : 0 < a) : vol (u.cell a) = (2*a)^d :=
  (congrArg ENNReal.toReal (u.measure_in (box d a))).trans (box_volume d ha)

theorem j_coords (J : HeatSum) (hb : BridgeLaw d) {O : Set (Euc d)} (ho : IsOpen O)
    (x : Euc d) : J.j (u.coords ⁻¹' O) x = J.j O (u.coords x) := by
  have he : u.coords = fun y => -u.A u.z + u.A y := by
    funext y
    rw [coords,localCoord,map_sub,sub_eq_add_neg, add_comm]
  rw [he]
  unfold HeatSum.j
  exact Finset.sum_congr rfl fun a ha =>
    congrArg (J.coeff a * ·) (density_rigid hb (J.time_pos ha) ho u.A _ x)

end Site

variable {ι : Type} [Fintype ι]

/-- The scaled domain is flat throughout each enlarged cube. -/
structure Sites (V : Set (Euc d)) (i : Fin d) (a : ℝ) (u : ι → Site d) : Prop where
  disjoint : Pairwise (fun j k => Disjoint ((u j).cell a) ((u k).cell a))
  flat : ∀ j x, x ∈ (u j).cell (3*a) → (x ∈ V ↔ (u j).coords x ∈ halfModel i)

def covered (u : ι → Site d) (a : ℝ) := ⋃ j, (u j).cell a

def changes (u : ι → Site d) (a w : ℝ) := ⋃ j, (u j).core (a-w)

def pasteCells (u : ι → Site d) (a w : ℝ) (V O : Set (Euc d)) :=
  (V \ changes u a w) ∪ ⋃ j, (u j).cell a ∩ ((u j).coords ⁻¹' O)

theorem paste_open (u : ι → Site d) (a w : ℝ) {V O : Set (Euc d)}
    (hv : IsOpen V) (ho : IsOpen O) : IsOpen (pasteCells u a w V O) :=
  (hv.sdiff (isClosed_iUnion_of_finite fun j => (u j).core_closed (a-w))).union
    (isOpen_iUnion fun j => ((u j).cell_open a).inter (ho.preimage (u j).coords_cont))

omit [Fintype ι] in
theorem covered_open (u : ι → Site d) (a : ℝ) : IsOpen (covered u a) :=
  isOpen_iUnion fun j => (u j).cell_open a

theorem covered_finite (u : ι → Site d) (a : ℝ) : volume (covered u a) ≠ ⊤ :=
  ne_top_of_le_ne_top (by
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun j _ => (u j).cell_finite a)
    (measure_iUnion_le fun j => (u j).cell a)

end DrumShape
