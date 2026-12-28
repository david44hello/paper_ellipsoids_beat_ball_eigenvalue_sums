-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.HotMass
public import DrumShape.Proofs.HotCard
public import DrumShape.Proofs.BandWeyl
public import DrumShape.Proofs.HeavyDrop
public import DrumShape.Proofs.VitalBands

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Real
variable {L b C A : ℝ}

theorem ball_index (hd : 3 ≤ d) (E : ℝ) (i : ℕ) :
    i < ballCount d E ↔ dirichletEig0 (ball d) i ≤ E := by
  simpa only [ball,ballCount,dirichletEig,Nat.add_sub_cancel,Nat.succ_le_iff] using
    le_dirichletCount_iff_eig_le (d := d) (by omega) (unitBall_example d) (E := E)
      (show 1 ≤ i+1 by omega)

namespace BallSpectrum
variable (S : BallSpectrum d)

theorem count_end (hd : 3 ≤ d) (E : ℝ) :
    ballCount d E = 0 ∨ S.right (ballCount d E) = ballCount d E := by
  let n := ballCount d E
  by_cases hn : n = 0
  · exact Or.inl hn
  right
  have hp : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  obtain ⟨hl,hu⟩ := S.contains n hp
  change S.right n = n
  refine le_antisymm (le_of_not_gt fun h => ?_) hu
  have he : dirichletEig0 (ball d) n = dirichletEig0 (ball d) (n-1) :=
    S.eigen n hp n (Finset.mem_Ico.mpr ⟨hl.le,h⟩)
  exact lt_irrefl n ((ball_index hd E n).mpr
    (he.trans_le ((ball_index hd E (n-1)).mp (show n-1 < n by omega))))

theorem block_above (hd : 3 ≤ d) (E : ℝ) (n : ℕ) (hn : ballCount d E < n) :
    ballCount d E ≤ S.left n := by
  have hp : 1 ≤ n := by omega
  have h := S.contains n hp
  by_contra! hh
  have he : dirichletEig0 (ball d) (S.left n) = dirichletEig0 (ball d) (n-1) :=
    S.eigen n hp _ (Finset.mem_Ico.mpr ⟨le_rfl,h.1.trans_le h.2⟩)
  have hlt := (ball_index hd E _).mp hh
  rw [he] at hlt
  have := (ball_index hd E _).mpr hlt
  omega

theorem zero_at_count (hd : 3 ≤ d) (E : ℝ) :
    ∑ i ∈ Finset.range (ballCount d E), dirichletEig0 (ball d) i * S.slope i = 0 := by
  let n := ballCount d E
  have he : S.left (n+1) = ballCount d E :=
    le_antisymm (Nat.le_of_lt_succ (S.contains (n+1) (by omega)).1)
      (S.block_above hd E _ (Nat.lt_succ_self n))
  exact he ▸ S.full_trace_zero (n+1) (Nat.succ_pos n)

def atomRate (d : ℕ) (b : ℝ) := variance d * b / 8

theorem many_atoms (hd : 3 ≤ d) (hL : 1 ≤ L) (hb : 0 < b) (h : WindowBounds d b C L)
    (hP : 32 ≤ b*bandUnit d L) :
    ∃ J : Finset ℕ, atomRate d b/2*L*bandUnit d L ≤ J.card ∧
      (∀ i ∈ J, dirichletEig0 (ball d) i ∈ Icc (centerLo L) (centerHi L) ∧
        variance d/4 ≤ S.slope i) ∧
      ∀ i ∈ J, atomRate d b/16*bandUnit d L ≤
        ((J.filter fun j => dirichletEig0 (ball d) j = dirichletEig0 (ball d) i).card:ℝ) := by
  let lo := ballCount d (centerLo L)
  let hi := ballCount d (centerHi L)
  let K := S.goodModes lo hi
  have hl := zero_lt_one.trans_le hL
  have hu : 0 < bandUnit d L := rpow_pos_of_pos hl _
  have hv := variance_pos hd
  have hle : lo ≤ hi := count_mono (by omega) (unitBall_example d)
    (show centerLo L ≤ centerHi L by unfold centerLo centerHi; linarith)
  have h2 : centerHi L ≤ 2*L := by unfold centerHi; linarith
  have hgood (i : ℕ) (hi' : i ∈ K) :
      dirichletEig0 (ball d) i ∈ Icc (centerLo L) (centerHi L) ∧ variance d/4 ≤ S.slope i := by
    obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hi'
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hm
    exact ⟨⟨(lt_of_not_ge (mt (ball_index hd _ _).mpr (not_lt.mpr h1))).le,
      (ball_index hd _ _).mp h2⟩,hg⟩
  have hc := (S.small_indices_card (J := K) hL (fun i hi => (hgood i hi).1.2.trans h2)).1
  have he : ((S.ends hi).card:ℝ) ≤ 8*L :=
    (S.small_indices_card (J := Finset.range hi) hL (fun i hi' =>
      ((ball_index hd _ _).mp (Finset.mem_range.mp hi')).trans h2)).2
  have hm := S.good_mass hd hle (fun n hn _ => S.block_above hd _ n hn) (S.count_end hd _)
  have hbig : atomRate d b * L * bandUnit d L ≤ K.card := by
    have hh : b*L*bandUnit d L ≤ (hi:ℝ)-lo := h.many
    unfold atomRate K
    linarith only [hm,mul_le_mul_of_nonneg_left he hv.le,mul_le_mul_of_nonneg_left hh hv.le,
      mul_le_mul_of_nonneg_left hP (show 0 ≤ variance d * L by positivity)]
  obtain ⟨J,hJ,hm',he'⟩ := drop_light hu (show 0 < atomRate d b by unfold atomRate; positivity)
    hc hbig
  exact ⟨J,hm',fun i hi => hgood i (hJ hi),he'⟩

end BallSpectrum

end DrumShape
