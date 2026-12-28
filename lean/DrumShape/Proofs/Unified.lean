-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Decay
public import DrumShape.Proofs.CubeLower
public import DrumShape.Proofs.Nested
public import DrumShape.Proofs.Rescale

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

def ModelWeight (i : Fin d) (b : ℝ) (H : Set (Euc d)) (β : ℝ) :=
  (H = halfModel i ∧ β = b) ∨ ((H = ∅ ∨ H = univ) ∧ β = 0)

theorem ModelWeight.facts {i : Fin d} {b β : ℝ} {H : Set (Euc d)}
    (h : ModelWeight i b H β) (hb : 0 < b) : Model i H ∧ IsOpen H ∧ 0 ≤ β := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl|rfl,rfl⟩
  · exact ⟨Or.inr (Or.inr rfl),halfModel_open i,hb.le⟩
  · exact ⟨Or.inl rfl,isOpen_empty,le_rfl⟩
  · exact ⟨Or.inr (Or.inl rfl),isOpen_univ,le_rfl⟩

namespace HeatSum

variable (J : HeatSum) {i : Fin d} {b C c : ℝ}

theorem edge_nonneg (hd : 2 ≤ d) : 0 ≤ J.edgeFactor d :=
  (mul_pos (mul_pos (J.prefactor_pos d) (halfModelLayerK_pos hd J.decay_pos)) (by norm_num)).le

theorem size_nonneg : 0 ≤ J.size := Finset.sum_nonneg fun _ _ => abs_nonneg _

def Joined (i : Fin d) (b D q : ℝ) : Prop :=
  ∀ (w a : ℝ), 1 ≤ w → 10*w < a → ∀ (U H : Set (Euc d)) (β : ℝ), IsOpen U →
    ModelWeight i b H β →
    β * faceArea d a - D * Real.exp (-q*w^2) * faceArea d a -
      J.edgeFactor d * w * (2*a)^(d-2) - J.shellError U H a w ≤
        ∫ x in box d a, J.j U x

theorem join_models (hd : 2 ≤ d) (hC : 0 < C) (hc : 0 < c)
    (hh : J.HalfBound i b C c) (hf : J.ConstantBound d) :
    ∃ D q : ℝ, 0 < D ∧ 0 < q ∧ J.Joined i b D q := by
  obtain ⟨D,q,hD,hq,he⟩ := J.common_decay hd hC hc
  refine ⟨D,q,hD,hq,?_⟩
  intro w a hw ha U H β ho hH
  have hp : 0 < a := by linarith
  have hpos := (face_pos d hp).le
  rcases hH with ⟨rfl,rfl⟩ | ⟨h0,rfl⟩
  · linarith only [mul_le_mul_of_nonneg_right (he w hw).1 hpos,hh w a hw ha U ho]
  have hedge : 0 ≤ J.edgeFactor d * w * (2*a)^(d-2) :=
    mul_nonneg (mul_nonneg (J.edge_nonneg hd) (zero_le_one.trans hw)) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (he w hw).2 hpos,hf w a hw ha U H ho h0,hedge]

end HeatSum
end DrumShape
