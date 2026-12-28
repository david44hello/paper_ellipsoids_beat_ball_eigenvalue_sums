-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import DrumShape.Defs.Claims
public import Drum.Proofs.Variational

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Drum
open scoped ENNReal
namespace DrumShape

variable {d : ℕ}

open Classical

/-- Distance to the nearer endpoint of the block of rank n. -/
def margin (a b n : ℕ) : ℝ := min ((n:ℝ) - a) ((b:ℝ) - n)

def countBad (N : ℕ) (r : ℕ → ℝ) (w : ℝ) : ℝ :=
  ((Finset.Icc 1 (2*N)).filter (fun n => r n ≤ w)).card

theorem misses_le_countBad {N lo hi : ℕ} (hlo : 1 ≤ lo) (hhi : hi ≤ 2*N)
    {r : ℕ → ℝ} {w : ℝ} {P : ℕ → Prop}
    (h : ∀ n, lo ≤ n → n ≤ hi → w < r n → P n) :
    misses lo hi P ≤ countBad N r w := by
  unfold misses countBad
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hn
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo.trans ha,hb.trans hhi⟩,
    le_of_not_gt fun hw => hp (h n ha hb hw)⟩

/-- The linear term retains half its size if the quadratic error is small. -/
theorem retain_gain {g t eigen r κ n : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ eigen)
    (h : 2*t*κ*r*eigen - 8*t^2*n*eigen ≤ g) (hs : 8*t*n ≤ κ*r) :
    t * κ * r * eigen ≤ g := by
  have hh := mul_le_mul_of_nonneg_left hs (mul_nonneg ht hl)
  linarith only [h, hh]

def width (d N : ℕ) := (N : ℝ) ^ (1 - 2 / (d : ℝ))

theorem scale_mul_width (d N : ℕ) (hp : 0 < (N : ℝ)) : scale d N * width d N = N := by
  unfold scale width
  rw [← Real.rpow_add hp, add_sub_cancel, Real.rpow_one]

theorem width_large (hd : 3 ≤ d) : Tendsto (width d) atTop atTop := by
  have hd' : 2 < (d:ℝ) := by exact_mod_cast (show 2 < d by omega)
  have hp : 0 < 1 - 2 / (d:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hd')
  exact (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop

theorem scale_large (hd : 3 ≤ d) : Tendsto (scale d) atTop atTop := by
  have : 0 < d := by omega
  exact (tendsto_rpow_atTop (show (0:ℝ) < 2 / (d:ℝ) by positivity)).comp
    tendsto_natCast_atTop_atTop

/-- For large N one deformation gives the first bound outside O(N^(2/d)) ranks.
For each 0 < ε < 1 a second choice gives the other bound on [N,2N] outside
at most εN ranks for sufficiently large N.
The input inequalities here are intermediate proof obligations of Section 3. -/
theorem rank_from_margins (hd : 3 ≤ d) (r : ℕ → ℝ) {K κ b : ℝ}
    (hK : 0 < K) (hk : 0 < κ) (hb : 0 < b)
    (htrial : ∀ n : ℕ, 1 ≤ n → ∀ t : ℝ, 0 < t → t ≤ 1/2 →
      2*t*κ*r n*dirichletEig (ball d) n - 8*t^2*n*dirichletEig (ball d) n ≤ gain d n t)
    (hcount : ∀ᶠ N : ℕ in atTop, ∀ w : ℝ, 0 ≤ w →
      countBad N r w ≤ K * scale d N * (w + 1))
    (hlower : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, N ≤ n →
      b * scale d N ≤ dirichletEig (ball d) n) :
    RankConclusion d := by
  constructor
  · let a := κ / 16
    have ha : 0 < a := by unfold a; positivity
    refine ⟨a, a*κ*(1/2), K*2, ha, by positivity, by positivity, ?_⟩
    filter_upwards [hcount, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (2*a))] with N hN hlarge
    have hp : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hlarge
    have ht : 0 < a / N := by positivity
    have ht' : a / N ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
    have hs : 0 < scale d N := by unfold scale; positivity
    refine le_trans (misses_le_countBad (N := N) (r := r) (w := 1/2) le_rfl
        (by omega) ?_) ((hN (1/2) (by norm_num)).trans ?_)
    · intro n hn hnN hr
      have hl := dirichletEig0_nonneg (ball d) (n-1)
      change 0 ≤ dirichletEig (ball d) n at hl
      have he : 8 * (a / (N:ℝ)) * n ≤ κ * r n := calc
        _ ≤ 8 * (a / (N:ℝ)) * N := by gcongr
        _ = κ * (1/2) := by unfold a; field_simp; ring
        _ ≤ _ := by gcongr
      refine le_trans ?_ (retain_gain ht.le hl (htrial n hn _ ht ht') he)
      calc
        _ = a / N * κ * (1/2) * dirichletEig (ball d) n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hr.le (mul_nonneg ht.le hk.le)) hl
    · change K * scale d N * (1/2+1) ≤ K * 2 * scale d N
      nlinarith [mul_pos hK hs]
  intro ε hε
  have hε0 := hε.1
  let δ := ε / (2*K)
  let a := κ * δ / 16
  have hδ : 0 < δ := by unfold δ; positivity
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a, a*κ*δ*b, ha, by positivity, ?_⟩
  filter_upwards [hcount, hlower, (width_large hd).eventually (eventually_ge_atTop (1/δ)),
    (scale_large hd).eventually (eventually_ge_atTop (2*a)), eventually_ge_atTop 1]
    with N hN hlow hw hL hN1
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN1
  have hs : 0 < scale d N := lt_of_lt_of_le (by positivity) hL
  have hw' : 1 ≤ δ * width d N := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hw
  have hwidth : 0 < width d N := by unfold width; positivity
  have hid := scale_mul_width d N hp
  have ht : 0 < a / scale d N := by positivity
  have ht' : a / scale d N ≤ 1/2 := (div_le_iff₀ hs).mpr (by linarith)
  refine le_trans (misses_le_countBad (N := N) (r := r) (w := δ * width d N) hN1
    le_rfl ?_) ((hN _ (by positivity)).trans ?_)
  · intro n hn hnN hr
    have hl := hlow n hn
    have hl' := (mul_pos hb hs).le.trans hl
    have he : 8 * (a / scale d N) * n ≤ κ * r n := calc
      _ ≤ 8 * (a / scale d N) * ((2*N:ℕ) : ℝ) := by gcongr
      _ = κ * (δ * width d N) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        unfold a
        field_simp
        <;> nlinarith [congrArg (fun v => κ * δ * v) hid]
      _ ≤ _ := by gcongr
    rw [neg_div, Real.rpow_neg hp.le, ← div_eq_mul_inv]
    refine le_trans ?_ (retain_gain ht.le hl' (htrial n (hN1.trans hn) _ ht ht') he)
    change a * κ * δ * b * width d N ≤ _
    calc
      _ = a / scale d N * κ * (δ * width d N) * (b * scale d N) := by field_simp
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hr.le (mul_nonneg ht.le hk.le)) hl
        (mul_pos hb hs).le (mul_nonneg (mul_nonneg ht.le hk.le)
          ((mul_pos hδ hwidth).le.trans hr.le))
  · calc
      _ ≤ K * scale d N * (δ * width d N + δ * width d N) := by gcongr
      _ = 2 * K * δ * (scale d N * width d N) := by ring
      _ = ε * N := by rw [hid]; unfold δ; field_simp

end DrumShape
