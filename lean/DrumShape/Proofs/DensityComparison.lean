-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Bulk
public import DrumShape.Proofs.Tangent
public import DrumShape.Proofs.NoNegative
public import DrumShape.Proofs.BoundaryScalar

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {P N p : Measure (Euc d)} {b : ℝ} {E : Set (Euc d)} {i : Fin d}

/-- At almost every point of the reference measure, the positive
limit must have density at least one. The argument allows overlap
between the weak limits of the positive and negative parts. -/
theorem lower_density [IsFiniteMeasure P] [IsFiniteMeasure N] [IsFiniteMeasure p]
    (hd : 2 ≤ d) (hdiff : MeasureDifferentiation d) (hb : 0 < b)
    (ht : ∀ᵐ z ∂p, Tangent E p i z) (hiso : RelativeCubeIso E p)
    (h : CubeEstimates P N E i b) :
    ∀ᵐ z ∂(referenceMass N p b), 1 ≤ derivAt P (referenceMass N p b) z := by
  let μ := referenceMass N p b
  have hμ (S : Set (Euc d)) : μ.real S = N.real S + b * p.real S := reference_apply hb S
  have hdb := mass_doubling (μ := μ) hdiff
  have ht' := Measure.ae_rnDeriv_ne_zero_imp_of_ae μ ht
  filter_upwards [hdb, ht', hdiff P μ inferInstance inferInstance,
    hdiff p μ inferInstance inferInstance] with z hdbl htan hP hp
  rcases (show 0 ≤ derivAt p μ z from ENNReal.toReal_nonneg).eq_or_lt with hz | hz
  · have hp0 := hp.2.1
    rw [← hz] at hp0
    exact no_negative (d := d) (f := fun r => μ.real (plain z r))
      (P := fun r => P.real (plain z r)) (p := fun r => p.real (plain z r))
      hp.1 hp0 hP.2.1 hdbl (bulk_reference hd hiso hb h z)
  have hne : p.rnDeriv μ z ≠ 0 := fun he => hz.ne' (by simp [derivAt, he])
  obtain ⟨A,hmiss,hpA,hball⟩ := htan hne
  obtain ⟨hpos,hneg⟩ := tangent_masses (by omega) hz hP.2.2 hp.2.2 hμ hball hpA
  obtain ⟨error,D,herr,hcube⟩ := h.boundary
  exact boundary_limit hd (P := fun r => P.real (localCube z A r))
    (N := fun r => N.real (localCube z A r))
    (M := fun r => miss E (plane z A i) (localCube z A r)) (D := D)
    hz hpos hneg hmiss herr (hcube z A)

/-- Proposition 10.1 in the form of an inequality between measures. -/
theorem measure_domination [IsFiniteMeasure P] [IsFiniteMeasure N] [IsFiniteMeasure p]
    (hd : 2 ≤ d) (hdiff : MeasureDifferentiation d) (hb : 0 < b)
    (ht : ∀ᵐ z ∂p, Tangent E p i z) (hiso : RelativeCubeIso E p)
    (h : CubeEstimates P N E i b) :
    referenceMass N p b ≤ P := by
  let μ := referenceMass N p b
  have hg := lower_density hd hdiff hb ht hiso h
  refine Measure.le_iff.mpr fun S hS => ?_
  calc
    μ S = ∫⁻ _ in S, (1:ℝ≥0∞) ∂μ := by simp
    _ ≤ ∫⁻ z in S, P.rnDeriv μ z ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hg] with z hz
      simpa using (ENNReal.ofReal_le_of_le_toReal
        (show 1 ≤ (P.rnDeriv μ z).toReal from hz))
    _ ≤ _ := Measure.setLIntegral_rnDeriv_le _

end DrumShape
