-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.LayerSum
public import DrumShape.Proofs.Remainder
public import DrumShape.Proofs.Layout
public import DrumShape.Proofs.Unified

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

namespace HeatSum

def leak (J : HeatSum) (w : ℝ) := Real.exp (-(J.decay/2)*(w-1)^2)

def OutsideCost (J : HeatSum) (d : ℕ) (K : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {u : ι → Site d} {V O : Set (Euc d)} {a w P : ℝ} {i : Fin d},
    Sites V i a u → IsOpen V → volume V ≠ ⊤ → StripLaw V P →
    1 ≤ w → 10*w < a → matchesCell O (halfModel i) a w →
      (∫ x in V \ covered u a, J.j (pasteCells u a w V O) x) ≤
        K*((P-totalFace d a ι) + (1+shellFactor d)*P*J.leak w)

theorem outside_cost (J : HeatSum) (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ J.OutsideCost d K := by
  obtain ⟨K,hK,h⟩ := discrete_layers d J.decay_pos
  let M := J.size + J.prefactor d
  have hM : 0 < M := add_pos_of_nonneg_of_pos J.size_nonneg (J.prefactor_pos d)
  refine ⟨K*M,mul_pos hK hM,?_⟩
  intro ι hι u V O a w P i hu ho hv hP hw ha hO
  let S := V \ covered u a
  let W := pasteCells u a w V O
  let A := fun n : ℕ => restBand u a w n V O
  have hm : MeasurableSet S := ho.measurableSet.diff (covered_open _ _).measurableSet
  have hf : volume S ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hv
  have hW : IsOpen W := paste_open u a w ho hO.1
  have hle := hu.face_le ho hv hP (by linarith : 0 < a)
  have hp := sub_nonneg.mpr hle
  have hp' : 0 ≤ P := (mul_nonneg (Nat.cast_nonneg _) (face_pos d (by linarith : 0 < a)).le).trans hle
  have hs : 0 ≤ shellFactor d := by unfold shellFactor;positivity
  refine h M _ _ w hM.le hp (by positivity : 0 ≤ (1+shellFactor d)*P) hw S (J.j W) A
    hm hf (J.integrable_j_on hW hf) ?_ ?_ ?_ ?_
  · intro n
    exact ⟨hm.inter (innerBand_measurable hW _),inter_subset_left⟩
  · intro n
    simpa only [A,Nat.cast_succ] using hu.remainder_area hd ho hv hP hw ha
      (by simp : (1:ℝ) ≤ (n:ℝ)+1) O
  · intro x _
    exact (J.abs_le_ell _ _).trans ((J.ell_le_size _ _).trans
      (le_add_of_nonneg_right (J.prefactor_pos _).le))
  intro n x hx hx'
  have hxW : x ∈ W := Or.inl ⟨hx.1,fun h => hx.2 (changes_subset (by linarith : 0 < w) h)⟩
  have hball : Metric.ball x ((n:ℝ)+1) ⊆ W := by
    by_contra hn
    apply hx'
    exact ⟨hx,hxW,by simpa using hn⟩
  apply (J.abs_le_ell W x).trans
  exact (J.ell_interior (by omega) hW (by positivity : 0 < (n:ℝ)+1) hball).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left J.size_nonneg) (Real.exp_pos _).le)

def tileRate (J : HeatSum) (O : Set (Euc d)) (a w : ℝ) :=
  (∫ x in box d a, J.j O x) / faceArea d a + J.tail d w * gaussianDepthK d J.decay

def boundRate (J : HeatSum) (O : Set (Euc d)) (a w K A L : ℝ) :=
  A * J.tileRate O a w + K*((L-A) + (1+shellFactor d)*L*J.leak w)

variable {J : HeatSum} {a w K A L R : ℝ} {O : Set (Euc d)} {i : Fin d}

theorem layout_cost (hd : 2 ≤ d) (hb : BridgeLaw d) (hk : J.OutsideCost d K)
    (hw : 1 ≤ w) (ha : 10*w < a) (hO : matchesCell O (halfModel i) a w)
    (hR : 0 < R) (hl : Layout i O a w R A L) :
    ∃ W : Set (Euc d), IsOpen W ∧ volume W ≠ ⊤ ∧ vol W = R^d ∧
      J.value W / R^(d-1) ≤ J.boundRate O a w K A L := by
  obtain ⟨ι,hι,u,V,ho,hf,hu,hs,rfl,hvol⟩ := hl
  refine ⟨_,paste_open u a w ho hO.1,Sites.paste_finite _ _ _ _ hf,hvol,?_⟩
  have hsum := (hu.sum_cost hd hb hw ha hO ho hf J).trans
    (add_le_add_right (hk hu ho hf hs hw ha hO) _)
  refine (div_le_div_of_nonneg_right hsum (pow_pos hR _).le).trans_eq ?_
  have hfa := face_pos d (by linarith : 0 < a)
  unfold boundRate tileRate totalFace
  field_simp

end HeatSum
end DrumShape
