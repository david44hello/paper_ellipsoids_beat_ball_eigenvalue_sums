-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.HotEnergy
public import DrumShape.Proofs.BandWeyl

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable [NeZero d]
theorem count_ellipsoid_bound (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ E : ℝ, E ≤ 2*L → ∀ t : ℝ,
      (dirichletCount (ellipsoid d t) E:ℝ) ≤ C*L*bandUnit d L := by
  have hπ : 0 < 4*Real.pi := by positivity
  have hB : 0 < vol (ball d) := (unitBall_example d).vol_pos
  refine ⟨Real.exp 2 * ((4*Real.pi)^(-(d:ℝ)/2) * vol (ball d)),
    mul_pos (Real.exp_pos _) (mul_pos (Real.rpow_pos_of_pos hπ _) hB), ?_⟩
  intro L hL E hE t
  have hU := ellipsoid_adm hd t
  have hv : vol (ellipsoid d t) = vol (ball d) := by
    change (volume (diagonalDomain (logAxis d t))).toReal = (volume (ball d)).toReal
    rw [axes_domain, (axes_mp (logAxis_det hd t)).measure_preimage_emb (axes_emb _) (ball d)]
  have hs : 0 < 1/L := one_div_pos.mpr hL
  have he : E*(1/L) ≤ 2 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hL]
    exact hE
  have hscale : (1/L)^(-(d:ℝ)/2) = L*bandUnit d L := by
    rw [one_div, Real.inv_rpow hL.le, neg_div, Real.rpow_neg hL.le, inv_inv,
      bandUnit, Real.rpow_sub hL, Real.rpow_one, mul_div_cancel₀ _ hL.ne']
  refine (closed_count_le (by omega) hU.1 hU.2.2.ne hs E).trans ?_
  rw [hv]
  calc
    _ ≤ Real.exp 2 * ((4*Real.pi*(1/L))^(-(d:ℝ)/2) * vol (ball d)) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
        (mul_nonneg (Real.rpow_nonneg (mul_pos hπ hs).le _) hB.le)
    _ = _ := by
      rw [Real.mul_rpow hπ.le hs.le, hscale]
      ring

end DrumShape
