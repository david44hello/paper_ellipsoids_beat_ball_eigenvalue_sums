-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Unified
public import DrumShape.Proofs.GoodLayer

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace HeatSum

variable {J : HeatSum} {s t r R w D q b β : ℝ} {i : Fin d}
variable {U H : Set (Euc d)}

theorem physical_layer (hB : BridgeLaw d) (ho : IsOpen U) (hv : volume U ≠ ⊤)
    (hR : 0 < R) (hs : s < t) (ht : t < r) (hw : 0 < w)
    (y z : Euc d) (A : Frame d) (hm : Model i H) (hh : IsOpen H) (J : HeatSum) :
    ∃ a ∈ Ioc (s*R) (t*R),
      J.shellError (place R y z A ⁻¹' U) H a w ≤
        5*w * (2*(∫ x, J.ell U x) + R^d *
          miss (translateSet (scaled R U) (-y)) (localCoord z A ⁻¹' H) (localCube z A r) *
            J.size) / (t*R-s*R) := by
  let V := place R y z A ⁻¹' U
  have hV := place_open ho R y z A
  have hfin : volume V ≠ ⊤ := (place_volume R y z A U).trans_ne hv
  have hst := mul_lt_mul_of_pos_right hs hR
  obtain ⟨a,ha,hL⟩ := J.good_layer hV hh.measurableSet hw hst
  refine ⟨a,ha,hL.trans ?_⟩
  have he : (∫ x in box d (t*R), J.ell V x) ≤ ∫ x, J.ell U x := by
    rw [← J.total_ell_place hB ho R y z A]
    exact setIntegral_le_integral (J.absolute.integrable_j hV hfin)
      (Eventually.of_forall fun _ => J.ell_nonneg _ _)
  have hs' : box d (t*R) ⊆ box d (r*R) :=
    fun _ hx => lt_trans hx (mul_lt_mul_of_pos_right ht hR)
  have hf : volume (box d (r*R) ∩ symmDiff V H) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left (box_finite _ _)
  have hmiss : vol (box d (t*R) ∩ symmDiff V H) ≤
      R^d * miss (translateSet (scaled R U) (-y)) (localCoord z A ⁻¹' H) (localCube z A r) :=
    (measureReal_mono (inter_subset_inter_left _ hs') hf).trans_eq (scale_miss hR y z A r hm U)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
      (mul_le_mul_of_nonneg_right hmiss J.size_nonneg)) (by positivity)) (sub_pos.mpr hst).le

theorem finite_cube (hd : 2 ≤ d) (hB : BridgeLaw d) (hD : 0 < D)
    (hj : J.Joined i b D q) (hb : 0 < b) (hH : ModelWeight i b H β)
    (ho : IsOpen U) (hv : volume U ≠ ⊤)
    (hR : 0 < R) (hs : 0 < s) (hst : s < t) (htr : t < r)
    (hw : 1 ≤ w) (hbig : 10*w ≤ s*R)
    (y z : Euc d) (A : Frame d) :
    ∃ a ∈ Ioc (s*R) (t*R),
      β * faceArea d s - D * Real.exp (-q*w^2) * faceArea d r -
        J.edgeFactor d*w*(2*r)^(d-2)/R -
        5*w/(t-s) * (2*(R^(1-(d:ℝ))*(∫ x, J.ell U x))/R +
          miss (translateSet (scaled R U) (-y)) (localCoord z A ⁻¹' H) (localCube z A r)*J.size)
        ≤ R^(1-(d:ℝ)) * (∫ x in box d a, J.j (place R y z A ⁻¹' U) x) := by
  obtain ⟨hm,hh,hβ⟩ := hH.facts hb
  obtain ⟨a,ha,hl⟩ := physical_layer hB ho hv hR hst htr (by linarith : 0 < w) y z A hm hh J
  refine ⟨a,ha,rescale_layer hd hR hs hst htr hw ha hβ
    (mul_nonneg hD.le (Real.exp_pos _).le) (J.edge_nonneg hd) ?_ hl⟩
  exact hj w a hw (hbig.trans_lt ha.1) _ _ β (place_open ho R y z A) hH

end HeatSum
end DrumShape
