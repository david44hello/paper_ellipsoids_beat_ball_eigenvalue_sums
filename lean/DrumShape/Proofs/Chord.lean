-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

def startStrip (G : Set (Euc d)) (q : Euc d) := G \ translateSet G q

theorem strip_disjoint {G : Set (Euc d)} (x q : Euc d)
    (hq : ∀ k : Fin d, k.val = 0 → q k = 0)
    (hx : ∀ k : Fin d, k.val = 0 →
      Convex ℝ {y ∈ G | ∀ l : Fin d, l.val = 0 → y l = x k})
    (hd : 2 ≤ d) {i j : ℕ} (hij : i < j)
    (hi : x ∈ translateSet (startStrip G q) ((i:ℝ) • q)) :
    x ∉ translateSet (startStrip G q) ((j:ℝ) • q) := by
  intro hj
  let k : Fin d := ⟨0,by omega⟩
  let S := {y ∈ G | ∀ l : Fin d, l.val = 0 → y l = x k}
  have hs (r : ℕ) (h : x ∈ translateSet (startStrip G q) ((r:ℝ) • q)) :
      x - (r:ℝ) • q ∈ S := by
    refine ⟨h.1,fun l hl => ?_⟩
    have hkl : l = k := Fin.ext hl
    simp [hkl,hq k rfl]
  have h1 : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  let t := 1/((j:ℝ)-i)
  have hp : 0 < (j:ℝ)-i := by linarith
  have ht : 0 ≤ t := (one_div_pos.mpr hp).le
  have hu : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have h := (hx k rfl) (hs i hi) (hs j hj) hu ht (by ring)
  apply hi.2
  change x - (i:ℝ) • q - q ∈ G
  have he : (1-t) • (x-(i:ℝ) • q) + t • (x-(j:ℝ) • q) = x - (i:ℝ) • q - q := by
    ext l
    simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,t]
    field_simp
    ring
  rw [← he]
  exact h.1

end DrumShape
