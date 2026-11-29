/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.ExactThreshold

/-!
# Prop. 5(3): the thresholds `μ* = 0.3967, 0.3198, 0.2546`

Prop. 5(3) gives the reversal thresholds `μ*` for `A₆/D = 1, 0.7, 0.5` as the roots of
`g(μ) = μ[ψ(1 - μ/2) - ψ((1-μ)/2)] = A₆/D`. This file proves that the roots round to the stated
values to four decimals.

* `halfShift_bounds`: two-sided bounds for `ψ(b + ½) - ψ(b) = Σ_k 1/(2(b+k)(b+k+½))` with an
  explicit tail. The bounds come from the telescoping comparisons
  `(c + ¼)(c + 5/4) ≥ c(c + ½) ≥ (c - ¼)(c + ¾)`.
* `gfun_bounds`: the resulting rational bounds for `g(μ)` at rational `μ`.
* `mu_star_one`, `mu_star_seven_tenths`, `mu_star_half`: the roots lie in `(0.39665, 0.39675)`,
  `(0.31975, 0.31985)` and `(0.25455, 0.25465)`. The rational inequalities are checked by kernel
  evaluation (`decide +kernel`).
-/

@[expose] public section

open Filter Topology Set Real

namespace Nanofluid.MuStar

open Nanofluid.Exact Nanofluid.Digamma

/-- Partial sums of the half-shift series, in `ℚ`. -/
def S (b : ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => S b k + 1 / (2 * ((b + k) * (b + k + 1 / 2)))

lemma S_cast {b : ℚ} (hb : 0 < b) (n : ℕ) :
    ((S b n : ℚ) : ℝ) = ∑ k ∈ Finset.range n, term (b : ℝ) k := by
  induction n with
  | zero => simp [S]
  | succ k ih =>
    rw [S, Finset.sum_range_succ, ← ih, term_eq (by exact_mod_cast hb)]
    push_cast
    ring

/-- **Tail bounds for the half shift.** For `b > 0` and `b + n > ¼`,
`Σ_{k<n} t_k + 1/(2(b+n+¼)) ≤ ψ(b+½) - ψ(b) ≤ Σ_{k<n} t_k + 1/(2(b+n-¼))`. -/
theorem halfShift_bounds {b : ℝ} (hb : 0 < b) (n : ℕ) (hn : 1 / 4 < b + n) :
    ∑ k ∈ Finset.range n, term b k + 1 / (2 * (b + n + 1 / 4)) ≤ halfShift b ∧
    halfShift b ≤ ∑ k ∈ Finset.range n, term b k + 1 / (2 * (b + n - 1 / 4)) := by
  set T : ℕ → ℝ := fun N => ∑ k ∈ Finset.range N, term b k with hT
  have hlim : Tendsto T atTop (𝓝 (halfShift b)) := tendsto_halfShift_sum hb
  -- telescoping comparisons for `c = b + k > ¼`
  have hterm : ∀ k : ℕ, n ≤ k →
      1 / 2 * (1 / (b + k + 1 / 4) - 1 / (b + k + 1 + 1 / 4)) ≤ term b k ∧
      term b k ≤ 1 / 2 * (1 / (b + k - 1 / 4) - 1 / (b + k + 1 - 1 / 4)) := by
    intro k hk
    have hk' : (n : ℝ) ≤ k := by exact_mod_cast hk
    have hc : 1 / 4 < b + k := by linarith
    rw [term_eq hb]
    set c := b + (k : ℝ) with hcdef
    have hc0 : 0 < c := by linarith
    have hcm : 0 < c - 1 / 4 := by linarith
    constructor
    · have e : 1 / (c + 1 / 4) - 1 / (c + 1 + 1 / 4) = 1 / ((c + 1 / 4) * (c + 5 / 4)) := by
        have h1 : c + 1 / 4 ≠ 0 := ne_of_gt (by linarith)
        have h2 : c + 1 + 1 / 4 ≠ 0 := ne_of_gt (by linarith)
        rw [div_sub_div _ _ h1 h2]
        congr 1 <;> ring
      rw [e, one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    · have e : 1 / (c - 1 / 4) - 1 / (c + 1 - 1 / 4) = 1 / ((c - 1 / 4) * (c + 3 / 4)) := by
        have h1 : c - 1 / 4 ≠ 0 := ne_of_gt hcm
        have h2 : c + 1 - 1 / 4 ≠ 0 := ne_of_gt (by linarith)
        rw [div_sub_div _ _ h1 h2]
        congr 1 <;> ring
      rw [e, one_div_mul_one_div]
      have hp : 0 < 2 * ((c - 1 / 4) * (c + 3 / 4)) := by
        have : 0 < c + 3 / 4 := by linarith
        positivity
      exact one_div_le_one_div_of_le hp (by nlinarith)
  -- summed comparisons
  have hsum : ∀ m : ℕ,
      T n + 1 / 2 * (1 / (b + n + 1 / 4) - 1 / (b + (n + m : ℕ) + 1 / 4)) ≤ T (n + m) ∧
      T (n + m) ≤ T n + 1 / 2 * (1 / (b + n - 1 / 4) - 1 / (b + (n + m : ℕ) - 1 / 4)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hterm (n + m) (by omega)
      simp only [hT, ← add_assoc, Finset.sum_range_succ] at ih ⊢
      push_cast at ih h ⊢
      constructor
      · have e : b + (n + m + 1) + 1 / 4 = b + (n + m) + 1 + 1 / 4 := by ring
        rw [e]; linarith [ih.1, h.1]
      · have e : b + (n + m + 1) - 1 / 4 = b + (n + m) + 1 - 1 / 4 := by ring
        rw [e]; linarith [ih.2, h.2]
  have hpos : ∀ m : ℕ, 0 < b + ((n + m : ℕ) : ℝ) - 1 / 4 := fun m => by
    have : (n : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n m
    linarith
  have hlim' : Tendsto (fun m : ℕ => T (n + m)) atTop (𝓝 (halfShift b)) :=
    hlim.comp (tendsto_atTop_atTop_of_monotone (fun a c h => by omega)
      (fun c => ⟨c, by omega⟩))
  have hinv : Tendsto (fun m : ℕ => 1 / (b + ((n + m : ℕ) : ℝ) + 1 / 4)) atTop (𝓝 0) := by
    have h : Tendsto (fun m : ℕ => b + ((n + m : ℕ) : ℝ) + 1 / 4) atTop atTop := by
      refine tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ b ?_)
      exact tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop_of_monotone (fun a c h => by omega) (fun c => ⟨c, by omega⟩))
    refine h.inv_tendsto_atTop.congr fun m => ?_
    simp [one_div]
  constructor
  · have hlow := (tendsto_const_nhds (x := T n)).add
      ((tendsto_const_nhds (x := 1 / (b + n + 1 / 4))).sub hinv |>.const_mul (1 / 2))
    rw [sub_zero] at hlow
    have := le_of_tendsto_of_tendsto' hlow hlim' fun m => (hsum m).1
    simpa [hT, one_div, mul_comm] using this
  · refine le_of_tendsto' hlim' fun m => (hsum m).2.trans ?_
    have h1 : 0 < 1 / (b + ((n + m : ℕ) : ℝ) - 1 / 4) := one_div_pos.mpr (hpos m)
    have : 1 / 2 * (1 / (b + n - 1 / 4) - 1 / (b + ((n + m : ℕ) : ℝ) - 1 / 4)) ≤
        1 / (2 * (b + n - 1 / 4)) := by
      rw [← one_div_mul_one_div]
      nlinarith
    linarith

/-- **Rational bounds for `g`.** For rational `μ ∈ (0, 1)` and `n` with `b + n > ¼`,
`b = (1-μ)/2`, the value `g(μ)` lies between the two explicit rationals. -/
theorem gfun_bounds {μ : ℚ} (h0 : 0 < μ) (h1 : μ < 1) (n : ℕ)
    (hn : (1 : ℚ) / 4 < (1 - μ) / 2 + n) :
    (((μ * (S ((1 - μ) / 2) n + 1 / (2 * ((1 - μ) / 2 + n + 1 / 4)))) : ℚ) : ℝ) ≤ gfun μ ∧
    gfun μ ≤ (((μ * (S ((1 - μ) / 2) n + 1 / (2 * ((1 - μ) / 2 + n - 1 / 4)))) : ℚ) : ℝ) := by
  have hb : (0 : ℚ) < (1 - μ) / 2 := by linarith
  have hbR : (0 : ℝ) < (1 - (μ : ℝ)) / 2 := by
    have : ((0 : ℚ) : ℝ) < (((1 - μ) / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hb
    push_cast at this; exact this
  have hnR : (1 : ℝ) / 4 < (1 - (μ : ℝ)) / 2 + (n : ℝ) := by
    have : (((1 : ℚ) / 4 : ℚ) : ℝ) < (((1 - μ) / 2 + n : ℚ) : ℝ) := Rat.cast_lt.mpr hn
    push_cast at this; exact this
  obtain ⟨hl, hu⟩ := halfShift_bounds hbR n hnR
  have hμ : (0 : ℝ) < μ := by exact_mod_cast h0
  have hc := S_cast hb n
  push_cast at hc ⊢
  rw [gfun_eq, hc]
  exact ⟨mul_le_mul_of_nonneg_left hl hμ.le, mul_le_mul_of_nonneg_left hu hμ.le⟩

/-- If `g(μ₁) < r < g(μ₂)` with `0 ≤ μ₁, μ₂ < 1`, the root of `g = r` lies in `(μ₁, μ₂)`. -/
theorem root_between {μs μ₁ μ₂ r : ℝ} (hs : μs ∈ Ioo (0 : ℝ) 1) (hg : gfun μs = r)
    (h1 : μ₁ ∈ Ico (0 : ℝ) 1) (h2 : μ₂ ∈ Ico (0 : ℝ) 1) (hlo : gfun μ₁ < r) (hhi : r < gfun μ₂) :
    μ₁ < μs ∧ μs < μ₂ := by
  have hs' : μs ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  constructor
  · by_contra h
    push Not at h
    have := gfun_strictMonoOn.monotoneOn hs' h1 h
    linarith
  · by_contra h
    push Not at h
    have := gfun_strictMonoOn.monotoneOn h2 hs' h
    linarith

lemma k1u : (7933 / 20000 : ℚ) * (S ((1 - 7933 / 20000) / 2) 100 +
    1 / (2 * ((1 - 7933 / 20000) / 2 + 100 - 1 / 4))) < 1 := by decide +kernel
lemma k1l : 1 < (7935 / 20000 : ℚ) * (S ((1 - 7935 / 20000) / 2) 100 +
    1 / (2 * ((1 - 7935 / 20000) / 2 + 100 + 1 / 4))) := by decide +kernel
lemma k2u : (6395 / 20000 : ℚ) * (S ((1 - 6395 / 20000) / 2) 100 +
    1 / (2 * ((1 - 6395 / 20000) / 2 + 100 - 1 / 4))) < 7 / 10 := by decide +kernel
lemma k2l : 7 / 10 < (6397 / 20000 : ℚ) * (S ((1 - 6397 / 20000) / 2) 100 +
    1 / (2 * ((1 - 6397 / 20000) / 2 + 100 + 1 / 4))) := by decide +kernel
lemma k3u : (5091 / 20000 : ℚ) * (S ((1 - 5091 / 20000) / 2) 100 +
    1 / (2 * ((1 - 5091 / 20000) / 2 + 100 - 1 / 4))) < 1 / 2 := by decide +kernel
lemma k3l : 1 / 2 < (5093 / 20000 : ℚ) * (S ((1 - 5093 / 20000) / 2) 100 +
    1 / (2 * ((1 - 5093 / 20000) / 2 + 100 + 1 / 4))) := by decide +kernel

/-- Generic certification of a root from two rational inequalities. -/
theorem root_cert {μ₁ μ₂ r : ℚ} (h10 : 0 < μ₁) (h21 : μ₂ < 1) (h12 : μ₁ < μ₂)
    (hlo : μ₁ * (S ((1 - μ₁) / 2) 100 + 1 / (2 * ((1 - μ₁) / 2 + 100 - 1 / 4))) < r)
    (hhi : r < μ₂ * (S ((1 - μ₂) / 2) 100 + 1 / (2 * ((1 - μ₂) / 2 + 100 + 1 / 4))))
    {μs : ℝ} (hs : μs ∈ Ioo (0 : ℝ) 1) (hg : gfun μs = r) : (μ₁ : ℝ) < μs ∧ μs < μ₂ := by
  have h11 : μ₁ < 1 := h12.trans h21
  have h20 : 0 < μ₂ := h10.trans h12
  have hn1 : (1 : ℚ) / 4 < (1 - μ₁) / 2 + (100 : ℕ) := by push_cast; linarith
  have hn2 : (1 : ℚ) / 4 < (1 - μ₂) / 2 + (100 : ℕ) := by push_cast; linarith
  have b1 := (gfun_bounds h10 h11 100 hn1).2
  have b2 := (gfun_bounds h20 h21 100 hn2).1
  have hlo' : gfun μ₁ < r := by
    refine b1.trans_lt ?_
    have := (Rat.cast_lt (K := ℝ)).mpr hlo
    push_cast at this ⊢
    exact this
  have hhi' : (r : ℝ) < gfun μ₂ := by
    refine lt_of_lt_of_le ?_ b2
    have := (Rat.cast_lt (K := ℝ)).mpr hhi
    push_cast at this ⊢
    exact this
  exact root_between hs hg ⟨by exact_mod_cast h10.le, by exact_mod_cast h11⟩
    ⟨by exact_mod_cast h20.le, by exact_mod_cast h21⟩ hlo' hhi'

/-- **`μ* = 0.3967` for `A₆/D = 1`.** -/
theorem mu_star_one {μs : ℝ} (hs : μs ∈ Ioo (0 : ℝ) 1) (hg : gfun μs = 1) :
    0.39665 < μs ∧ μs < 0.39675 := by
  have := root_cert (μ₁ := 7933 / 20000) (μ₂ := 7935 / 20000) (r := 1) (by norm_num)
    (by norm_num) (by norm_num) k1u k1l hs (by rw [hg]; norm_num)
  norm_num at this ⊢
  exact this

/-- **`μ* = 0.3198` for `A₆/D = 0.7`.** -/
theorem mu_star_seven_tenths {μs : ℝ} (hs : μs ∈ Ioo (0 : ℝ) 1) (hg : gfun μs = 0.7) :
    0.31975 < μs ∧ μs < 0.31985 := by
  have := root_cert (μ₁ := 6395 / 20000) (μ₂ := 6397 / 20000) (r := 7 / 10) (by norm_num)
    (by norm_num) (by norm_num) k2u k2l hs (by rw [hg]; norm_num)
  norm_num at this ⊢
  exact this

/-- **`μ* = 0.2546` for `A₆/D = 0.5`.** -/
theorem mu_star_half {μs : ℝ} (hs : μs ∈ Ioo (0 : ℝ) 1) (hg : gfun μs = 0.5) :
    0.25455 < μs ∧ μs < 0.25465 := by
  have := root_cert (μ₁ := 5091 / 20000) (μ₂ := 5093 / 20000) (r := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) k3u k3l hs (by rw [hg]; norm_num)
  norm_num at this ⊢
  exact this

/-- **Proposition 5(3), the numerical thresholds.** For `A₆/D = 1, 0.7, 0.5` the reversal
thresholds of `reversal_threshold` round to `0.3967`, `0.3198`, `0.2546`. -/
theorem prop5_3_values :
    (∃! μs, μs ∈ Ioo (0 : ℝ) 1 ∧ gfun μs = 1) ∧ (∃! μs, μs ∈ Ioo (0 : ℝ) 1 ∧ gfun μs = 0.7) ∧
    (∃! μs, μs ∈ Ioo (0 : ℝ) 1 ∧ gfun μs = 0.5) ∧
    (∀ μs ∈ Ioo (0 : ℝ) 1, gfun μs = 1 → 0.39665 < μs ∧ μs < 0.39675) ∧
    (∀ μs ∈ Ioo (0 : ℝ) 1, gfun μs = 0.7 → 0.31975 < μs ∧ μs < 0.31985) ∧
    (∀ μs ∈ Ioo (0 : ℝ) 1, gfun μs = 0.5 → 0.25455 < μs ∧ μs < 0.25465) :=
  ⟨exists_unique_threshold one_pos, exists_unique_threshold (by norm_num),
    exists_unique_threshold (by norm_num), fun _ hs hg => mu_star_one hs hg,
    fun _ hs hg => mu_star_seven_tenths hs hg, fun _ hs hg => mu_star_half hs hg⟩

end Nanofluid.MuStar
