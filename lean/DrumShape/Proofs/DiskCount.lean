-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.DiskRoots
public import DrumShape.Proofs.BesselTail

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

variable {z f : ℕ → ℕ → ℝ}

theorem levels_from_series (hs : BesselSeries f) (hz : DiskZeroLaws z f) :
    DiskZeroBounds z := by
  have pos (l x : ℕ) (hx : x ≤ 50) (hp : 0 < besselPolynomial l x 15) :
      0 < f l x :=
    (Rat.cast_pos.mpr hp).trans_le (besselPolynomial_bounds _ _ hx (hs l x)).1
  have neg (l x : ℕ) (hx : x ≤ 50) (hn : besselPolynomial l x 16 < 0) :
      f l x < 0 :=
    (besselPolynomial_bounds _ _ hx (hs l x)).2.trans_lt (Rat.cast_lt_zero.mpr hn)
  obtain ⟨a,b,c,d₀,e,g,h,i,j,k,l,m,n,p⟩ := disk_signs
  exact disk_zero_bounds hz
    ⟨pos _ _ (by decide) a,pos _ _ (by decide) b,pos _ _ (by decide) c,
     neg _ _ (by decide) d₀,neg _ _ (by decide) e,pos _ _ (by decide) g,
     pos _ _ (by decide) h,neg _ _ (by decide) i,neg _ _ (by decide) j,
     pos _ _ (by decide) k,neg _ _ (by decide) l,pos _ _ (by decide) m,
     neg _ _ (by decide) n,pos _ _ (by decide) p⟩

def tenModes : Finset (ℤ × ℕ) :=
  {(0,0),(1,0),(-1,0),(2,0),(-2,0),(0,1),(3,0),(-3,0),(1,1),(-1,1)}

theorem modes_through_fifty (h : DiskZeroBounds z) (hm : ∀ l, StrictMono (z l)) :
    diskIndices z 50 = (tenModes : Set (ℤ × ℕ)) := by
  ext ⟨l,n⟩
  change z l.natAbs n ≤ 50 ↔ (l,n) ∈ tenModes
  rw [h.le_fifty_iff hm]
  simp only [tenModes, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

theorem modes_through_last (h : DiskZeroBounds z) (hm : ∀ l, StrictMono (z l)) :
    diskIndices z (z 1 1) = diskIndices z 50 := by
  refine Subset.antisymm (fun k hk => le_trans hk h.hf.2.le) ?_
  rintro ⟨l,n⟩ hk
  change z l.natAbs n ≤ 50 at hk
  change z l.natAbs n ≤ z 1 1
  rcases (h.le_fifty_iff hm _ _).mp hk with
    ⟨hl,hn⟩ | ⟨hl,hn⟩ | ⟨hl,hn⟩ | ⟨hl,hn⟩ | ⟨hl,hn⟩ | ⟨hl,hn⟩ <;>
    rw [hl,hn] <;> linarith only [h.ha.2,h.hb.2,h.hc.2,h.hd.2,h.he.2,h.hf.1]

theorem tenth_mode (h : DiskZeroBounds z) (hm : ∀ l, StrictMono (z l))
    (hs : DiskSeparation z) :
    dirichletEig (ball 2) 10 = z 1 1 ∧ 50 < dirichletEig (ball 2) 11 := by
  have he := modes_through_fifty h hm
  have hc : (diskIndices z 50).ncard = 10 := by
    rw [he,Set.ncard_coe_finset]
    decide
  have hl : dirichletEig (ball 2) 10 ≤ z 1 1 :=
    (hs _ 9).mpr (by rw [modes_through_last h hm,hc];decide)
  refine ⟨le_antisymm hl ?_,lt_of_not_ge fun hw => ?_⟩
  · by_contra! hlt
    let E := dirichletEig (ball 2) 10
    have hsub : diskIndices z E ⊆ diskIndices z 50 := fun _ hk =>
      le_trans hk (hl.trans h.hf.2.le)
    have hst : diskIndices z E ⊂ diskIndices z 50 :=
      (Set.ssubset_iff_of_subset hsub).mpr ⟨(1,1),h.hf.2.le,not_le.mpr hlt⟩
    have hu := Set.ncard_lt_ncard hst (by rw [he];exact tenModes.finite_toSet)
    have hlo := (hs E 9).mp le_rfl
    omega
  · exact (Nat.lt_irrefl 10) (hc ▸ (hs 50 10).mp hw)

end DrumShape
