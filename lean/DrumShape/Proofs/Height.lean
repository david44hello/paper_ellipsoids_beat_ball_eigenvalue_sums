-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

theorem heights_ae (k : Fin d) {P : ℝ → Prop} (h : ∀ᵐ t ∂volume, P t) :
    ∀ᵐ x : Euc d ∂volume, P (x k) := by
  have hnull : volume {t : ℝ | ¬ P t} = 0 := by
    simpa only [ae_iff] using h
  have hpi :
      ∀ᵐ x : Fin d → ℝ
        ∂(Measure.pi (fun _ : Fin d => (volume : Measure ℝ))), P (x k) := by
    rw [ae_iff]
    change
      (Measure.pi (fun _ : Fin d => (volume : Measure ℝ)))
        ((fun x : Fin d → ℝ => x k) ⁻¹' {t : ℝ | ¬ P t}) = 0
    apply_rules [Measure.pi_eval_preimage_null]
  have hvol : ∀ᵐ x : Fin d → ℝ ∂volume, P (x k) := by
    simpa only [volume_pi] using hpi
  simpa only using
    (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae hvol

end DrumShape
