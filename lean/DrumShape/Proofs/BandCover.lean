-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.BandAtoms
public import DrumShape.Proofs.CutLevels

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Real BallSpectrum
variable {S : BallSpectrum d} {L b C A ρ : ℝ} {J : Finset ℕ}

def chosen (S : BallSpectrum d) (L : ℝ) (i : ℕ) :=
  dirichletEig0 (ball d) i ∈ Icc (centerLo L) (centerHi L) ∧
  variance d/4 ≤ S.slope i

theorem shell_bound (hd : 3 ≤ d) (hL : 1 ≤ L) (hC : 0 < C) (h : WindowBounds d b C L)
    (hA : 16*C < A) (hJ : ∀ i ∈ J, chosen S L i) (i : ℕ) (hi : i ∈ J)
    (r : ℝ) (hr : sqrt L ≤ r) :
    ((nearby J (dirichletEig0 (ball d)) i r).card:ℝ) < A*r*bandUnit d L := by
  let x := dirichletEig0 (ball d) i
  let K := nearby J (dirichletEig0 (ball d)) i r
  have hl := zero_lt_one.trans_le hL
  have hr0 := (sqrt_pos.mpr hl).trans_le hr
  have hP : 0 < bandUnit d L := rpow_pos_of_pos hl _
  rcases lt_or_ge r (L/16) with hsm|hbig
  · have hsub : K ⊆ Finset.Ico (ballCount d (x-2*r)) (ballCount d (x+r)) := by
      intro j hj
      have he : |dirichletEig0 (ball d) j-x| ≤ r := (Finset.mem_filter.mp hj).2
      refine Finset.mem_Ico.mpr ⟨le_of_not_gt (fun h' => ?_),(ball_index hd _ _).mpr ?_⟩
      · linarith [(abs_le.mp he).1,(ball_index hd _ _).mp h']
      linarith [(abs_le.mp he).2]
    have hn := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
    have hle : ballCount d (x-2*r) ≤ ballCount d (x+r) :=
      count_mono (by omega) (unitBall_example d) (show x-2*r ≤ x+r by linarith)
    rw [Nat.card_Ico,Nat.cast_sub hle] at hn
    exact (hn.trans (h.interval x (hJ i hi).1 r hr hsm)).trans_lt
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hr0) hP)
  have hsub : K ⊆ Finset.range (ballCount d (2*L)) := by
    intro j hj
    have hj' := (hJ j (Finset.mem_filter.mp hj).1).1.2
    exact Finset.mem_range.mpr ((ball_index hd _ _).mpr
      (hj'.trans (show centerHi L ≤ 2*L by unfold centerHi; linarith)))
  have hn := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
  rw [Finset.card_range] at hn
  exact (hn.trans h.cap).trans_lt (mul_lt_mul_of_pos_right
    (by nlinarith only [mul_lt_mul_of_pos_right hA hr0,
      mul_le_mul_of_nonneg_left hbig hC.le]) hP)

structure Selected (S : BallSpectrum d) (L A ρ : ℝ) where
  J : Finset ℕ
  mode : ∀ i ∈ J, chosen S L i
  tag : ℕ → ℕ
  size : ∀ i ∈ J, let r := radiusBin ρ (tag i)
    ρ ≤ r ∧ r < sqrt L ∧ A*r*bandUnit d L ≤
      (nearby J (dirichletEig0 (ball d)) i r).card

def Selected.span (s : Selected S L A ρ) (i : ℕ) :=
  leftSpan (dirichletEig0 (ball d) i) (radiusBin ρ (s.tag i))

theorem band_selection (hd : 3 ≤ d) (hL : 1 ≤ L) (hb : 0 < b) (hC : 0 < C)
    (h : WindowBounds d b C L) (hP : 32 ≤ b*bandUnit d L) (hA : 16*C < A)
    (hρ : 0 < ρ) (he : A*ρ = atomRate d b/16) (S : BallSpectrum d) :
    ∃ s : Selected S L A ρ, ρ*L ≤ volume.real (⋃ i ∈ s.J, s.span i) := by
  obtain ⟨J,hbig,hJ,hheavy⟩ := S.many_atoms hd hL hb h hP
  have hl := zero_lt_one.trans_le hL
  have hP' : 0 < bandUnit d L := rpow_pos_of_pos hl _
  have ha : 0 < A := by linarith
  let x := dirichletEig0 (ball d)
  have hchoose (i : ℕ) (hi : i ∈ J) :
      ∃ n : ℕ, let r := radiusBin ρ n
        ρ ≤ r ∧ r < sqrt L ∧ A*r*bandUnit d L ≤ (nearby J x i r).card ∧
        ((nearby J x i (8*r)).card:ℝ) ≤ 8*A*bandUnit d L*r := by
    refine last_heavy hρ (fun r => ((nearby J x i r).card:ℝ)) ?_
      (shell_bound (S := S) hd hL hC h hA hJ i hi)
    rw [he]
    refine (hheavy i hi).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro j hj
    obtain ⟨hj,hej⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj,by simp [x,hej,hρ.le]⟩
  choose! k hk using hchoose
  let s : Selected S L A ρ :=
    ⟨J,hJ,k,fun i hi => ⟨(hk i hi).1,(hk i hi).2.1,(hk i hi).2.2.1⟩⟩
  have hvol := vital_bands J x (fun i => radiusBin ρ (k i))
    (show 0 < 8*A*bandUnit d L by positivity) (B := sqrt L)
    (fun i hi => ⟨hρ.trans_le (hk i hi).1,(hk i hi).2.1.le⟩)
    (fun i hi => (hk i hi).2.2.2)
  refine ⟨s,le_of_mul_le_mul_left ?_ (show 0 < 8*A*bandUnit d L by positivity)⟩
  refine le_trans ?_ (hbig.trans hvol)
  linarith only [congrArg (fun q => q * L * bandUnit d L) he]

end DrumShape
