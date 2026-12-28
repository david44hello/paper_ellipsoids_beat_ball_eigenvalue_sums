-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.AreaCount
public import DrumShape.Proofs.FaceGrid
public import DrumShape.Proofs.GridLimit
public import DrumShape.Proofs.AdjustVolume

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

/-- Mutually disjoint patches of flat boundary on the reference domain.
Within each patch the domain coincides with an open half-space. -/
structure Patches {ι : Type} (V : Set (Euc d)) (i : Fin d)
    (u : ι → Site d) (q : ι → ℝ) : Prop where
  pos : ∀ j, 0 < q j
  sep : Pairwise (fun j k => Disjoint ((u j).cell (q j)) ((u k).cell (q k)))
  wall : ∀ j x, x ∈ (u j).cell (q j) → (x ∈ V ↔ (u j).coords x ∈ halfModel i)

variable {ι : Type} {V : Set (Euc d)} {i : Fin d} {u : ι → Site d} {q : ι → ℝ}
  {a S : ℝ} {n : ι → ℕ}

abbrev GridIndex (i : Fin d) (n : ι → ℕ) := Σ j : ι, FaceIndex i (n j)

def gridSite (u : ι → Site d) (i : Fin d) (n : ι → ℕ) (a S : ℝ)
    (j : GridIndex i n) : Site d where
  z := S • (u j.1).z + (u j.1).A.symm (faceCenter a j.2)
  A := (u j.1).A

theorem grid_coords (u : ι → Site d) (i : Fin d) (n : ι → ℕ) (a S : ℝ)
    (j : GridIndex i n) (x : Euc d) :
    (gridSite u i n a S j).coords x =
      (u j.1).A (x-S • (u j.1).z) - faceCenter a j.2 := by
  simp only [Site.coords,localCoord,gridSite,← sub_sub,map_sub,LinearIsometryEquiv.apply_symm_apply]

theorem patch_coords (v : Site d) (hS : 0 < S) (x : Euc d) :
    v.coords (S⁻¹ • x) = S⁻¹ • v.A (x-S • v.z) := by
  rw [← map_smul,smul_sub,inv_smul_smul₀ hS.ne']
  rfl

namespace Patches
variable (hp : Patches V i u q) (ha : 0 < a) (hS : 0 < S)
  (hn : ∀ j, 1 ≤ n j) (hfit : ∀ j, ((n j : ℝ)+2)*a < S*q j)

include ha hS hn hfit in
theorem in_patch (j : GridIndex i n) (x : Euc d)
    (hx : x ∈ (gridSite u i n a S j).cell (3*a)) :
    S⁻¹ • x ∈ (u j.1).cell (q j.1) := by
  change gauge ((gridSite u i n a S j).coords x) < 3*a at hx
  rw [grid_coords] at hx
  change gauge ((u j.1).coords (S⁻¹ • x)) < q j.1
  rw [patch_coords _ hS,gauge_smul (inv_pos.mpr hS),inv_mul_eq_div,div_lt_iff₀ hS]
  have hl := gauge_add ((u j.1).A (x-S • (u j.1).z)) (faceCenter a j.2)
  linarith only [hl,hx,faceCenter_inside ha (hn j.1) j.2,hfit j.1]

include hp ha hS hn hfit in
theorem grid_sites : Sites (dilateSet S V) i a (gridSite u i n a S) := by
  have hin := in_patch (u := u) (i := i) ha hS hn hfit
  constructor
  · rintro ⟨j,l⟩ ⟨k,m⟩ hne
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    by_cases he : j = k
    · subst k
      have hne' : l ≠ m := fun he => hne (by rw [he])
      change gauge ((gridSite u i n a S ⟨j,l⟩).coords x) < a at hx
      change gauge ((gridSite u i n a S ⟨j,m⟩).coords x) < a at hy
      rw [grid_coords] at hx hy
      dsimp only at hx hy
      have htri := gauge_triangle (faceCenter a l) ((u j).A (x-S • (u j).z)) (faceCenter a m)
      linarith only [hx,hy,htri,faceCenter_apart ha l m hne']
    have hle : a ≤ 3*a := by linarith
    exact Set.disjoint_left.mp (hp.sep he)
      (hin ⟨j,l⟩ x ((gridSite u i n a S ⟨j,l⟩).cell_mono hle hx))
      (hin ⟨k,m⟩ x ((gridSite u i n a S ⟨k,m⟩).cell_mono hle hy))
  intro j x hx
  refine (hp.wall j.1 _ (hin j x hx)).trans ?_
  rw [patch_coords _ hS,grid_coords]
  change S⁻¹ * ((u j.1).A (x-S • (u j.1).z) i) < 0 ↔
    (u j.1).A (x-S • (u j.1).z) i - faceCenter a j.2 i < 0
  rw [faceCenter_zero,sub_zero]
  constructor
  · exact fun h => lt_of_not_ge fun h' => h.not_ge (mul_nonneg (inv_pos.mpr hS).le h')
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hS)

end Patches

theorem grid_area [Fintype ι] (n : ι → ℕ) (i : Fin d) (a : ℝ) :
    totalFace d a (GridIndex i n) = ∑ j, (n j:ℝ)^(d-1) * faceArea d a := by
  simp only [totalFace,GridIndex,Fintype.card_sigma,faceIndex_card,Nat.cast_sum,Nat.cast_pow,
    Finset.sum_mul]

theorem grid_area_limit [Fintype ι] (q : ι → ℝ) (hq : ∀ j, 0 < q j)
    (i : Fin d) (ha : 0 < a) (B : ℝ) :
    Tendsto (fun R => totalFace d a (GridIndex i (fun j => fit R B a (q j))) / R^(d-1))
      atTop (𝓝 (∑ j, faceArea d (q j))) := by
  apply (fit_area q hq d ha B).congr'
  filter_upwards with R
  rw [grid_area, Finset.sum_div]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [div_pow,div_mul_eq_mul_div]

end DrumShape
