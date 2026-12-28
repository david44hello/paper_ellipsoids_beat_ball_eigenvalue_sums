-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.Tangent
public import DrumShape.Proofs.Vague

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {R r : ℝ} {U : Set (Euc d)}

/-- Place an unscaled test cube in the physical domain. -/
def place (R : ℝ) (y z : Euc d) (A : Frame d) (x : Euc d) :=
  R • (y+z) + A.symm x

theorem place_preserving (R : ℝ) (y z : Euc d) (A : Frame d) :
    MeasurePreserving (place R y z A) volume volume :=
  (measurePreserving_add_left volume (R • (y+z))).comp A.symm.measurePreserving

theorem place_embedding (R : ℝ) (y z : Euc d) (A : Frame d) :
    MeasurableEmbedding (place R y z A) :=
  (MeasurableEquiv.addLeft (R • (y+z))).measurableEmbedding.comp
    A.symm.toMeasurableEquiv.measurableEmbedding

theorem place_open (ho : IsOpen U) (R : ℝ) (y z : Euc d) (A : Frame d) :
    IsOpen (place R y z A ⁻¹' U) := ho.preimage (continuous_const.add A.symm.continuous)

theorem place_volume (R : ℝ) (y z : Euc d) (A : Frame d) (U : Set (Euc d)) :
    volume (place R y z A ⁻¹' U) = volume U :=
  (place_preserving _ _ _ _).measure_preimage_emb (place_embedding _ _ _ _) _

theorem view_place (hR : 0 < R) (y z : Euc d) (A : Frame d) (x : Euc d) :
    localCoord z A (viewAt R y (place R y z A x)) = R⁻¹ • x := by
  unfold localCoord viewAt place
  rw [smul_add,inv_smul_smul₀ hR.ne',
    show y+z+R⁻¹ • A.symm x-y-z = R⁻¹ • A.symm x by abel,map_smul,A.apply_symm_apply]

theorem gauge_smul {t : ℝ} (ht : 0 < t) (x : Euc d) : gauge (t • x) = t * gauge x := by
  change ‖t • (WithLp.ofLp x)‖ = _
  rw [norm_smul,Real.norm_of_nonneg ht.le]
  rfl

theorem box_view (hR : 0 < R) (y z : Euc d) (A : Frame d) (r : ℝ) :
    place R y z A ⁻¹' (viewAt R y ⁻¹' localCube z A r) = box d (r*R) := by
  ext x
  change gauge (localCoord z A (viewAt R y (place R y z A x))) < r ↔ gauge x < r*R
  rw [view_place hR,gauge_smul (inv_pos.mpr hR),inv_mul_eq_div,div_lt_iff₀ hR]

def Model (i : Fin d) (H : Set (Euc d)) : Prop := H = ∅ ∨ H = univ ∨ H = halfModel i

theorem model_view (hR : 0 < R) (y z : Euc d) (A : Frame d) {i : Fin d}
    {H : Set (Euc d)} (hH : Model i H) :
    place R y z A ⁻¹' (viewAt R y ⁻¹' (localCoord z A ⁻¹' H)) = H := by
  ext x
  change localCoord z A (viewAt R y (place R y z A x)) ∈ H ↔ x ∈ H
  rw [view_place hR]
  rcases hH with rfl|rfl|rfl
  · simp
  · simp
  change R⁻¹ * x i < 0 ↔ x i < 0
  constructor
  · exact fun h => lt_of_not_ge fun hx => h.not_ge (mul_nonneg (inv_pos.mpr hR).le hx)
  exact fun h => mul_neg_of_pos_of_neg (inv_pos.mpr hR) h

theorem view_volume (hR : 0 < R) (y : Euc d) (S : Set (Euc d)) :
    vol (viewAt R y ⁻¹' S) = R^d * vol S := by
  change (volume ((fun x => R⁻¹ • x) ⁻¹' (translateSet S y))).toReal = _
  rw [Measure.addHaar_preimage_smul volume (inv_ne_zero hR.ne'),measure_translate,
    finrank_euclideanSpace_fin,inv_pow,inv_inv,abs_of_pos (pow_pos hR d),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_pos hR d).le]
  rfl

theorem view_original (hR : 0 < R) (y : Euc d) (U : Set (Euc d)) :
    viewAt R y ⁻¹' translateSet (scaled R U) (-y) = U := by
  ext x
  change (R⁻¹)⁻¹ • (R⁻¹ • x-y- -y) ∈ U ↔ x ∈ U
  rw [sub_neg_eq_add,sub_add_cancel,inv_inv,smul_inv_smul₀ hR.ne']

theorem scale_miss (hR : 0 < R) (y z : Euc d) (A : Frame d) (r : ℝ) {i : Fin d}
    {H : Set (Euc d)} (hH : Model i H) (U : Set (Euc d)) :
    miss (place R y z A ⁻¹' U) H (box d (r*R)) =
      R^d * miss (translateSet (scaled R U) (-y)) (localCoord z A ⁻¹' H) (localCube z A r) := by
  unfold miss
  rw [← view_volume hR y]
  conv_rhs => unfold vol; rw [← place_volume R y z A]
  rw [preimage_inter, preimage_symmDiff, view_original hR, preimage_inter,preimage_symmDiff,
    box_view hR,model_view hR _ _ _ hH]
  rfl

namespace HeatSum
variable (J : HeatSum)

theorem j_place (hB : BridgeLaw d) (ho : IsOpen U) (R : ℝ) (y z : Euc d)
    (A : Frame d) (x : Euc d) :
    J.j (place R y z A ⁻¹' U) x = J.j U (place R y z A x) := by
  unfold j
  exact Finset.sum_congr rfl fun a ha =>
    congrArg (J.coeff a * ·) (density_rigid hB (J.time_pos ha) ho A.symm _ x)

theorem total_ell_place (hB : BridgeLaw d) (ho : IsOpen U)
    (R : ℝ) (y z : Euc d) (A : Frame d) :
    (∫ x, J.ell (place R y z A ⁻¹' U) x) = ∫ x, J.ell U x := by
  simp_rw [ell,J.absolute.j_place hB ho]
  exact (place_preserving R y z A).integral_comp (place_embedding R y z A) _

theorem place_cost (hB : BridgeLaw d) (ho : IsOpen U) (hR : 0 < R)
    (y z : Euc d) (A : Frame d) (r : ℝ) :
    (∫ x in box d (r*R), J.j (place R y z A ⁻¹' U) x) =
      ∫ x in viewAt R y ⁻¹' localCube z A r, J.j U x := by
  simp_rw [← box_view hR y z A, J.j_place hB ho]
  exact (place_preserving R y z A).setIntegral_preimage_emb (place_embedding R y z A) _ _

end HeatSum
end DrumShape
