-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Proofs.DiskVariation

@[expose] public noncomputable section
open Set
namespace DrumShape

/-- The six squared zeros through 50 and lower bounds for every
remaining radial sequence. -/
structure DiskZeroBounds (z : ℕ → ℕ → ℝ) : Prop where
  ha : z 0 0 ∈ Ioo (5:ℝ) 6
  hb : z 1 0 ∈ Ioo (14:ℝ) 15
  hc : z 2 0 ∈ Ioo (26:ℝ) 27
  hd : z 0 1 ∈ Ioo (30:ℝ) 31
  he : z 3 0 ∈ Ioo (40:ℝ) 41
  hf : z 1 1 ∈ Ioo (49:ℝ) 50
  h02 : 50 < z 0 2
  h12 : 50 < z 1 2
  h21 : 50 < z 2 1
  h31 : 50 < z 3 1
  h4 : ∀ l, 4 ≤ l → 50 < z l 0

variable {z f : ℕ → ℕ → ℝ}

namespace DiskZeroLaws

theorem gap_bound (h : DiskZeroLaws z f) (l n r : ℕ) {b : ℝ}
    (hl : 1 ≤ l) (hr : (r:ℝ)^2 < z l n) (hb : b ≤ ((r:ℝ) + 3)^2) :
    b < z l (n+1) := by
  have h1 : (r:ℝ) < Real.sqrt (z l n) :=
    (Real.lt_sqrt (Nat.cast_nonneg r)).mpr hr
  have h2 : (r:ℝ) + 3 < Real.sqrt (z l (n+1)) := by
    linarith only [h1, h.gap l hl n]
  exact lt_of_le_of_lt hb
    ((Real.lt_sqrt (show 0 ≤ (r:ℝ) + 3 by positivity)).mp h2)

theorem before_first (h : DiskZeroLaws z f) {l x : ℕ}
    (hp : 0 < f l x) (hx : (x:ℝ) < z l 1) : (x:ℝ) < z l 0 := by
  have hx2 := hx.trans (h.radial l (show 1 < 2 by norm_num))
  exact ((h.pos_iff l x hx2).mp hp).resolve_right
    (fun ht => lt_asymm hx ht.1)

theorem first_mem (h : DiskZeroLaws z f) {l x y : ℕ}
    (hp : 0 < f l x) (hn : f l y < 0)
    (hxy : (x:ℝ) < (y:ℝ)) (hy : (y:ℝ) < z l 1) :
    z l 0 ∈ Ioo (x:ℝ) (y:ℝ) := by
  have hy2 := hy.trans (h.radial l (show 1 < 2 by norm_num))
  exact ⟨h.before_first hp (hxy.trans hy), ((h.neg_iff l y hy2).mp hn).1⟩

theorem second_mem (h : DiskZeroLaws z f) {l x y : ℕ}
    (hn : f l x < 0) (hp : 0 < f l y)
    (hxy : (x:ℝ) < (y:ℝ)) (hy : (y:ℝ) < z l 2) :
    z l 1 ∈ Ioo (x:ℝ) (y:ℝ) := by
  have hx := (h.neg_iff l x (hxy.trans hy)).mp hn
  have hs := (h.pos_iff l y hy).mp hp
  exact ⟨hx.2, (hs.resolve_left (lt_asymm (hx.1.trans hxy))).1⟩

theorem before_third (h : DiskZeroLaws z f) {l x : ℕ}
    (hp : 0 < f l x) (hx : (x:ℝ) < z l 3) : (x:ℝ) < z l 2 := by
  rcases lt_trichotomy (x:ℝ) (z l 2) with ht | he | ht
  · exact ht
  · exact (hp.ne' (h.at_root l x 2 he)).elim
  · exact (lt_asymm hp (h.neg_after_third l x ht hx)).elim

end DiskZeroLaws

/-- The fourteen endpoint signs in the order of `disk_signs` locate
all six levels and exclude every other squared zero through 50. -/
theorem disk_zero_bounds (h : DiskZeroLaws z f)
    (hs : 0 < f 0 5 ∧ 0 < f 0 31 ∧
      0 < f 0 50 ∧ f 0 6 < 0 ∧
      f 0 30 < 0 ∧ 0 < f 1 14 ∧
      0 < f 1 50 ∧ f 1 15 < 0 ∧
      f 1 49 < 0 ∧ 0 < f 2 26 ∧
      f 2 27 < 0 ∧ 0 < f 3 40 ∧
      f 3 41 < 0 ∧ 0 < f 4 50) :
    DiskZeroBounds z := by
  obtain ⟨p05,p031,p050,n06,n030,p114,p150,n115,n149,
    p226,n227,p340,n341,p450⟩ := hs
  have h11 : 16 < z 1 1 :=
    h.gap_bound 1 0 1 le_rfl (by simpa using h.one_lt) (by norm_num)
  have hb : z 1 0 ∈ Ioo (14:ℝ) 15 := by
    simpa only [Nat.cast_ofNat] using
      h.first_mem p114 n115 (by norm_num) (lt_trans (by norm_num) h11)
  have h36 (l : ℕ) (hl : 1 ≤ l) : 36 < z l 1 := by
    have h14 : 14 < z l 0 := hb.1.trans_le (h.first_mono.monotone hl)
    exact h.gap_bound l 0 3 hl (lt_trans (by norm_num) h14) (by norm_num)
  have h12 : 50 < z 1 2 :=
    h.gap_bound 1 1 5 le_rfl
      (lt_trans (by norm_num) (h36 1 le_rfl)) (by norm_num)
  have hf : z 1 1 ∈ Ioo (49:ℝ) 50 := by
    simpa only [Nat.cast_ofNat] using
      h.second_mem n149 p150 (by norm_num)
        (by simpa only [Nat.cast_ofNat] using h12)
  have hc : z 2 0 ∈ Ioo (26:ℝ) 27 := by
    simpa only [Nat.cast_ofNat] using
      h.first_mem p226 n227 (by norm_num)
        (lt_trans (by norm_num) (h36 2 (by norm_num)))
  have hnext (l : ℕ) (hl : 2 ≤ l) : 50 < z l 1 := by
    have h26 : 26 < z l 0 := hc.1.trans_le (h.first_mono.monotone hl)
    exact h.gap_bound l 0 5 (by omega)
      (lt_trans (by norm_num) h26) (by norm_num)
  have he : z 3 0 ∈ Ioo (40:ℝ) 41 := by
    simpa only [Nat.cast_ofNat] using
      h.first_mem p340 n341 (by norm_num)
        (lt_trans (by norm_num) (hnext 3 (by norm_num)))
  have h40 : 50 < z 4 0 := by
    simpa only [Nat.cast_ofNat] using
      h.before_first p450 (by simpa only [Nat.cast_ofNat] using hnext 4 (by norm_num))
  have h4 (l : ℕ) (hl : 4 ≤ l) : 50 < z l 0 :=
    h40.trans_le (h.first_mono.monotone hl)
  have h01 : 14 < z 0 1 := hb.1.trans (h.interlace 0).2
  have ha : z 0 0 ∈ Ioo (5:ℝ) 6 := by
    simpa only [Nat.cast_ofNat] using
      h.first_mem p05 n06 (by norm_num) (lt_trans (by norm_num) h01)
  have h03 : 50 < z 0 3 := h12.trans (h.interlace 2).2
  have h02 : 50 < z 0 2 := by
    simpa only [Nat.cast_ofNat] using
      h.before_third p050 (by simpa only [Nat.cast_ofNat] using h03)
  have hd : z 0 1 ∈ Ioo (30:ℝ) 31 := by
    simpa only [Nat.cast_ofNat] using
      h.second_mem n030 p031 (by norm_num) (lt_trans (by norm_num) h02)
  exact ⟨ha,hb,hc,hd,he,hf,h02,h12,hnext 2 le_rfl,hnext 3 (by norm_num),h4⟩

def DiskZeroBounds.toDiskLevels (h : DiskZeroBounds z) : DiskLevels where
  a := z 0 0
  b := z 1 0
  c := z 2 0
  d := z 0 1
  e := z 3 0
  f := z 1 1
  ha := h.ha
  hb := h.hb
  hc := h.hc
  hd := h.hd
  he := h.he
  hf := h.hf

/-- Exactly the six indicated index pairs contribute through 50. -/
theorem DiskZeroBounds.le_fifty_iff (h : DiskZeroBounds z)
    (hm : ∀ l, StrictMono (z l)) (l n : ℕ) :
    z l n ≤ 50 ↔
      (l = 0 ∧ n = 0) ∨ (l = 1 ∧ n = 0) ∨
      (l = 2 ∧ n = 0) ∨ (l = 0 ∧ n = 1) ∨
      (l = 3 ∧ n = 0) ∨ (l = 1 ∧ n = 1) := by
  constructor
  · intro hle
    have hn (k : ℕ) (hk : 50 < z l k) : n < k := by
      apply lt_of_not_ge
      intro hkn
      exact (not_lt_of_ge hle) (hk.trans_le ((hm l).monotone hkn))
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ 4 ≤ l by omega) with
      rfl | rfl | rfl | rfl | hl
    · have ht := hn 2 h.h02
      omega
    · have ht := hn 2 h.h12
      omega
    · have ht := hn 1 h.h21
      omega
    · have ht := hn 1 h.h31
      omega
    · exact (Nat.not_lt_zero n (hn 0 (h.h4 l hl))).elim
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact h.ha.2.le.trans (by norm_num)
    · exact h.hb.2.le.trans (by norm_num)
    · exact h.hc.2.le.trans (by norm_num)
    · exact h.hd.2.le.trans (by norm_num)
    · exact h.he.2.le.trans (by norm_num)
    · exact h.hf.2.le

end DrumShape
