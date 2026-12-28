-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.CellValue

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem localCube_open (z : Euc d) (A : Frame d) (r : ℝ) :
    IsOpen (localCube z A r) :=
  (box_open _ _).preimage (A.continuous.comp (continuous_id.sub continuous_const))

theorem plain_open (z : Euc d) (r : ℝ) : IsOpen (plain z r) :=
  localCube_open _ _ _

theorem plain_volume (z : Euc d) {r : ℝ} (hr : 0 < r) :
    volume.real (plain z r) = (2*r)^d := by
  change (volume (translateSet (box d r) z)).toReal = _
  rw [measure_translate]
  exact box_volume _ hr

theorem cube_mono (z : Euc d) (A : Frame d) {r s : ℝ} (h : r ≤ s) :
    localCube z A r ⊆ localCube z A s :=
  fun _ hx => lt_of_lt_of_le hx h

/-- Bounds on pairs of concentric cubes. P and N are separate positive
limits, with no assumption of mutual singularity. -/
structure CubeEstimates (P N : Measure (Euc d)) (E : Set (Euc d)) (i : Fin d) (b : ℝ) :
    Prop where
  boundary : ∃ (error : ℝ → ℝ) (D : ℝ), Tendsto error atTop (𝓝 0) ∧
    ∀ (z : Euc d) (A : Frame d), ∀ u ∈ Ioo (0:ℝ) 1, ∀ w : ℝ, 1 ≤ w → ∀ r : ℝ, 0 < r →
      b * faceArea d (u*r) - error w * faceArea d r -
        D*w/((1-u)*r) * miss E (plane z A i) (localCube z A r) ≤
        P.real (localCube z A r) - N.real (localCube z A (u*r))
  bulk : ∀ u ∈ Ioo (0:ℝ) 1, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ z : Euc d, ∀ r : ℝ, 0 < r → ∀ H : Set (Euc d), (H = ∅ ∨ H = univ) →
      ∀ w : ℝ, 1 ≤ w →
        -(C * (Real.exp (-c*w^2)*r^(d-1) + w/r * miss E H (plain z r))) ≤
          P.real (plain z r) - N.real (plain z (u*r))

end DrumShape
