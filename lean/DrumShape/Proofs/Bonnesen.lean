-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.DiskContinuity

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Real

theorem convex_stable (h : Bonnesen) : ConvexStability := by
  rintro δ ⟨hδ,hδ'⟩
  have hπ : 0 < π := Real.pi_pos
  refine ⟨π*δ^2/100,by positivity,?_⟩
  intro U ho hc hb hv hp
  obtain ⟨r,R,y,z,hr,hr1,hR,hin,hout,hbon⟩ := h U ho hc hb hv
  have hfin : perimeter U ≠ ∞ := (hp.trans_le le_top).ne
  have hp' := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hp
  rw [ENNReal.toReal_ofReal (by positivity)] at hp'
  have hgap : R-r < δ/3 := by
    have hδ2 : δ^2 < 1 := by
      simpa only [one_pow] using (sq_lt_sq₀ hδ.le zero_le_one).mpr hδ'
    have hsq : (perimeter U).toReal^2 < (2*π + π*δ^2/100)^2 :=
      (sq_lt_sq₀ ENNReal.toReal_nonneg (by positivity)).mpr hp'
    apply (sq_lt_sq₀ (sub_nonneg.mpr (hr1.trans hR))
      (by positivity : 0 ≤ δ/3)).mp
    apply lt_of_mul_lt_mul_left _ (sq_nonneg π)
    calc
      π^2*(R-r)^2 ≤ (perimeter U).toReal^2 - 4*π^2 := hbon
      _ < (2*π + π*δ^2/100)^2 - 4*π^2 := sub_lt_sub_right hsq _
      _ = π^2*δ^2*(4/100 + δ^2/10000) := by ring
      _ < π^2*δ^2*(1/9 : ℝ) :=
        mul_lt_mul_of_pos_left (by linarith only [hδ2]) (by positivity)
      _ = π^2*(δ/3)^2 := by ring
  have hyz : dist y z ≤ R-r := by
    by_cases he : y = z
    · rw [he,dist_self]
      exact sub_nonneg.mpr (hr1.trans hR)
    have hn : 0 < ‖y-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    let t := r / ‖y-z‖
    have ht : 0 < t := div_pos hr hn
    have htn : t * ‖y-z‖ = r := div_mul_cancel₀ _ hn.ne'
    have hcl : Metric.closedBall y r ⊆ Metric.closedBall z R := by
      rw [← closure_ball y hr.ne',← closure_ball z (zero_lt_one.trans_le hR).ne']
      exact closure_mono (hin.trans hout)
    have hx : dist (y + t • (y-z)) y = r := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le,htn]
    have hx' := Metric.mem_closedBall.mp (hcl (Metric.mem_closedBall.mpr hx.le))
    have heq : y + t • (y-z) - z = (1+t) • (y-z) := by
      rw [add_sub_right_comm,add_smul,one_smul]
    rw [dist_eq_norm,heq,norm_smul,Real.norm_of_nonneg (add_pos zero_lt_one ht).le,
      add_mul,one_mul,htn] at hx'
    rw [dist_eq_norm]
    exact le_sub_iff_add_le.mpr hx'
  have hmem (x : Euc 2) {s : ℝ} (hs : 0 < s) :
      x ∈ roundDisk s y ↔ dist x y < s := by
    change s⁻¹ • (x-y) ∈ Metric.ball (0:Euc 2) 1 ↔ _
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs),inv_mul_lt_iff₀ hs,mul_one,dist_eq_norm]
  refine ⟨y,?_,?_⟩
  · intro x hx
    have hx' := (hmem x (sub_pos.mpr hδ')).mp hx
    refine hin (Metric.mem_ball.mpr ?_)
    linarith only [hx',hgap,hR,hδ]
  · intro x hx
    have hxz := Metric.mem_ball.mp (hout hx)
    apply (hmem x (add_pos zero_lt_one hδ)).mpr
    refine lt_of_le_of_lt (dist_triangle x z y) ?_
    rw [dist_comm z y]
    linarith only [hxz,hyz,hgap,hr1,hδ]

end DrumShape
