/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import LeanPool.BakerLean.Counting

/-!
# An explicit lower bound for linear forms in two logarithms

`Laurent.linearForm_lower_bound_explicit`: let `α₁, α₂` be nonzero numbers in a number field of
degree
`D`, `α₁` not a root of unity, `λᵢ` logarithms of their images at an infinite place, `b₁, b₂`
coprime,
and `a₁, a₂ ≥ 1` with `log H(αᵢ) ≤ aᵢ`, `|λ₁| ≤ a₁`, `|λ₂| + 1 ≤ a₂`. If the integers `K, L` satisfy
`2 (3 + D E) ≤ L`, `64 e⁴ L a₁ a₂ ≤ K`, `K max(b₁,b₂) ≤ e^E` and `K ≤ b₁`, then
`|b₂ λ₂ - b₁ λ₁| > e^{-3KL}`.

The parameters inside the proof are `R₁ = L`, `S₁ = 1`, `R₂ = ⌈s/a₁⌉`, `S₂ = ⌈s/a₂⌉ + 1`
with `s = √(N a₁ a₂)`, `N = (K-1)L + 1`, and `X = R_a b₂ + S_a b₁`.
-/

@[expose] public section

open Finset Real NumberField Height Complex

namespace BakerLean.Laurent

lemma one_le_log_of_four_le {x : ℝ} (hx : 4 ≤ x) : 1 ≤ Real.log x := by
  have h1 : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have h22 : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
  norm_num at this
  linarith

lemma eight_mul_sqrt_le {N K L a₁ a₂ c : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (ha : 0 ≤ a₁ * a₂)
    (hN : N ≤ K * L) (hKP : 64 * c ^ 2 * (L * a₁ * a₂) ≤ K) :
    8 * c * Real.sqrt (N * a₁ * a₂) ≤ K := by
  have h1 : N * a₁ * a₂ ≤ (K / (8 * c)) ^ 2 := by
    have : N * a₁ * a₂ ≤ K * (L * a₁ * a₂) := by
      have := mul_le_mul_of_nonneg_right hN ha
      linarith
    refine this.trans ?_
    rw [div_pow, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hKP hK
    calc _ = K * (64 * c ^ 2 * (L * a₁ * a₂)) := by ring
      _ ≤ K * K := this
      _ = K ^ 2 := by ring
  have h2 : Real.sqrt (N * a₁ * a₂) ≤ K / (8 * c) :=
    (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * c)).mp h2
  linarith

lemma mul_norm_div_le {b₁ b₂ l₁ l₂ Λ a₁ a₂ Ra Sa X K c : ℝ} (hb₂ : 1 ≤ b₂) (hΛ : Λ < 1)
    (htri : b₁ * l₁ ≤ b₂ * l₂ + Λ) (hlam₁ : l₁ ≤ a₁) (hlam₂ : l₂ + 1 ≤ a₂)
    (hRa : 0 ≤ Ra) (hSa : 0 ≤ Sa) (hX : X = Ra * b₂ + Sa * b₁) (hc : 0 ≤ c)
    (hRS : 2 * c * (Ra * a₁ + Sa * a₂) ≤ K) : c * l₁ * X / b₂ ≤ K / 2 := by
  have hb : b₁ * l₁ ≤ b₂ * a₂ := by
    have := mul_le_mul_of_nonneg_left hlam₂ (by linarith : (0 : ℝ) ≤ b₂)
    linarith
  have h1 : l₁ * X ≤ b₂ * (Ra * a₁ + Sa * a₂) := by
    rw [hX]
    have := mul_le_mul_of_nonneg_left hlam₁ (mul_nonneg hRa (by linarith) : (0 : ℝ) ≤ Ra * b₂)
    have := mul_le_mul_of_nonneg_left hb hSa
    linarith
  rw [div_le_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left h1 hc
  have := mul_le_mul_of_nonneg_left hRS (by linarith : (0 : ℝ) ≤ b₂)
  linarith

lemma two_add_mul_log_lt {D E K L : ℝ} (hD0 : 0 ≤ D) (hK : 0 < K) (hL6 : 6 ≤ L)
    (hlogK : Real.log K ≤ E) (hL : 2 * (3 + D * E) ≤ L) (hDL : 2 * D ≤ L) (h64 : 64 * L ≤ K) :
    2 + D * Real.log (K * L) < K * L / 4 := by
  have hLpos : (0 : ℝ) < L := by linarith
  rw [Real.log_mul hK.ne' hLpos.ne']
  have h1 : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos hLpos
  have h2 := mul_le_mul_of_nonneg_left hlogK hD0
  have h3 := mul_le_mul_of_nonneg_left h1 hD0
  have h4 : D * (L - 1) ≤ L / 2 * (L - 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h5 : 64 * L * L ≤ K * L := mul_le_mul_of_nonneg_right h64 hLpos.le
  have h6 : 0 < L * L := mul_pos hLpos hLpos
  linarith

lemma exp_neg_three_lt_of_key {x l Sa K L B n : ℝ} (hx : x = K * L) (hx0 : 0 < x)
    (hl : l ≤ L) (hL0 : 0 ≤ L) (hK0 : 0 ≤ K) (hSaK : Sa ≤ K) (hSa : 0 ≤ Sa) (hB : 1 ≤ B)
    (hn : 0 ≤ n) (key : Real.exp (-(2 * x)) / 2 < l * Sa * n / B) :
    Real.exp (-(3 * x)) < n := by
  have hRHS : l * Sa * n / B ≤ x * n := by
    rw [div_le_iff₀ (by linarith), hx]
    have h1 : l * Sa ≤ L * K := mul_le_mul hl hSaK hSa hL0
    have := mul_le_mul_of_nonneg_right h1 hn
    have := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ K * L * n)
    linarith
  have hkey : Real.exp (-(2 * x)) < 2 * x * n := by
    have := key.trans_le hRHS
    linarith
  have hexp : Real.exp (-(3 * x)) * (2 * x) ≤ Real.exp (-(2 * x)) := by
    have hq := Real.quadratic_le_exp_of_nonneg hx0.le
    have h2x : 2 * x ≤ Real.exp x := by linarith [sq_nonneg (x - 1)]
    calc Real.exp (-(3 * x)) * (2 * x) ≤ Real.exp (-(3 * x)) * Real.exp x :=
          mul_le_mul_of_nonneg_left h2x (Real.exp_pos _).le
      _ = Real.exp (-(2 * x)) := by rw [← Real.exp_add]; ring_nf
  have := hexp.trans_lt hkey
  rw [mul_comm (2 * x)] at this
  exact lt_of_mul_lt_mul_right this (by linarith)

lemma size_estimate {Ra Sa R₂ S₂ L a₁ a₂ s P K e2 : ℝ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hs0 : 0 < s) (he2 : 3 ≤ e2) (hRa : Ra = L + R₂ - 2) (hSa : Sa = S₂ - 1) (hRa0 : 0 ≤ Ra)
    (hSa1 : 1 ≤ Sa) (hR₂hi : R₂ < s / a₁ + 1) (hS₂hi : S₂ < s / a₂ + 2) (hP1 : L * a₁ ≤ P)
    (hP2 : a₂ ≤ P) (hP0 : 0 ≤ P) (hKP : 64 * e2 ^ 2 * P ≤ K) (hsK : 8 * e2 * s ≤ K) :
    2 * e2 * (Ra * a₁ + Sa * a₂) ≤ K ∧ Ra * a₁ + Sa * a₂ ≤ K / 4 ∧ Ra + Sa ≤ K ∧ R₂ ≤ K := by
  have hRS : 2 * e2 * (Ra * a₁ + Sa * a₂) ≤ K := by
    have h1 : Ra * a₁ ≤ L * a₁ + s := by
      rw [hRa]
      have : (R₂ : ℝ) * a₁ ≤ (s / a₁ + 1) * a₁ := mul_le_mul_of_nonneg_right hR₂hi.le (by linarith)
      have h' : (s / a₁ + 1) * a₁ = s + a₁ := by
        rw [add_mul, div_mul_cancel₀ s (by linarith : a₁ ≠ 0), one_mul]
      linarith
    have h2 : Sa * a₂ ≤ s + a₂ := by
      rw [hSa]
      have : ((S₂ : ℝ) - 1) * a₂ ≤ (s / a₂ + 1) * a₂ :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h' : (s / a₂ + 1) * a₂ = s + a₂ := by
        rw [add_mul, div_mul_cancel₀ s (by linarith : a₂ ≠ 0), one_mul]
      linarith
    have h3 : 8 * e2 * P ≤ 64 * e2 ^ 2 * P := by
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ e2) hP0)
        (by linarith : (0 : ℝ) ≤ 64 * e2 - 8)
      linarith
    have h5 : Ra * a₁ + Sa * a₂ ≤ 2 * P + 2 * s := by linarith only [h1, h2, hP1, hP2]
    have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ 2 * e2)
    linarith only [h6, h3, hKP, hsK]
  have hQ0 : 0 ≤ Ra * a₁ + Sa * a₂ := by
    have := mul_nonneg hRa0 (by linarith : (0 : ℝ) ≤ a₁)
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ Sa) (by linarith : (0 : ℝ) ≤ a₂)
    linarith
  have h6Q : 6 * (Ra * a₁ + Sa * a₂) ≤ 2 * e2 * (Ra * a₁ + Sa * a₂) :=
    mul_le_mul_of_nonneg_right (by linarith) hQ0
  have hRS4 : Ra * a₁ + Sa * a₂ ≤ K / 4 := by linarith
  have hRaSa : Ra + Sa ≤ K := by
    have : Ra ≤ Ra * a₁ := le_mul_of_one_le_right hRa0 ha₁
    have : Sa ≤ Sa * a₂ := le_mul_of_one_le_right (by linarith) ha₂
    linarith
  refine ⟨hRS, hRS4, hRaSa, ?_⟩
  have : s / a₁ ≤ s := div_le_self hs0.le ha₁
  have h24 : 24 * s ≤ 8 * e2 * s := mul_le_mul_of_nonneg_right (by linarith) hs0.le
  have h9 : 9 ≤ e2 ^ 2 := by nlinarith
  have : 9 ≤ e2 ^ 2 * P := by nlinarith
  linarith

lemma x_bounds {X Ra Sa b₁ b₂ K E D L : ℝ} (hX : X = Ra * b₂ + Sa * b₁) (hRa0 : 0 ≤ Ra)
    (hSa1 : 1 ≤ Sa) (hb₁ : K ≤ b₁) (hKpos : 0 < K) (hK1 : 1 ≤ K) (hE₁ : K * b₁ ≤ Real.exp E)
    (hE₂ : K * b₂ ≤ Real.exp E) (hRaSa : Ra + Sa ≤ K) (hD0 : 0 ≤ D)
    (hL : 2 * (3 + D * E) ≤ L) (hb₂ : 0 ≤ b₂ := by positivity) :
    K ≤ X ∧ 1 ≤ X ∧ 2 * (3 + D * Real.log X) ≤ L := by
  have hXK : K ≤ X := by
    rw [hX]
    have : 0 ≤ Ra * b₂ := mul_nonneg hRa0 hb₂
    have : b₁ ≤ Sa * b₁ := le_mul_of_one_le_left (by linarith) hSa1
    linarith
  have hXE : X ≤ Real.exp E := by
    have h1 : K * X ≤ K * Real.exp E := by
      rw [hX]
      have := mul_le_mul_of_nonneg_left hE₂ hRa0
      have := mul_le_mul_of_nonneg_left hE₁ (by linarith : (0 : ℝ) ≤ Sa)
      have := mul_le_mul_of_nonneg_right hRaSa (Real.exp_pos E).le
      linarith
    exact le_of_mul_le_mul_left h1 hKpos
  refine ⟨hXK, by linarith, ?_⟩
  have : Real.log X ≤ E := (Real.log_le_iff_le_exp (by linarith)).mpr hXE
  have := mul_le_mul_of_nonneg_left this hD0
  linarith

theorem linearForm_lower_bound_explicit {𝕂 : Type*} [Field 𝕂] [NumberField 𝕂]
    (K L b₁ b₂ : ℕ) (hb₂ : 0 < b₂) (hcop : Nat.gcd b₁ b₂ = 1)
    (α₁ α₂ : 𝕂) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hroot : ∀ n : ℕ, 0 < n → α₁ ^ n ≠ 1)
    (w₀ : InfinitePlace 𝕂) (lam₁ lam₂ : ℂ) (hl₁ : exp lam₁ = w₀.embedding α₁)
    (hl₂ : exp lam₂ = w₀.embedding α₂) {a₁ a₂ E : ℝ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hH₁ : Real.log (mulHeight₁ α₁) ≤ a₁) (hH₂ : Real.log (mulHeight₁ α₂) ≤ a₂)
    (hlam₁ : ‖lam₁‖ ≤ a₁) (hlam₂ : ‖lam₂‖ + 1 ≤ a₂)
    (hL : 2 * (3 + Module.finrank ℚ 𝕂 * E) ≤ L) (hK : 64 * Real.exp 4 * L * a₁ * a₂ ≤ K)
    (hE0 : 0 ≤ E) (hE₁ : (K : ℝ) * b₁ ≤ Real.exp E) (hE₂ : (K : ℝ) * b₂ ≤ Real.exp E)
    (hKb : K ≤ b₁) :
    Real.exp (-(3 * (K * L : ℕ))) < ‖b₂ * lam₂ - b₁ * lam₁‖ := by
  classical
  set D := Module.finrank ℚ 𝕂 with hD
  clear_value D
  -- basic sizes
  have he2 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have he4 : Real.exp 4 = Real.exp 2 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [he4] at hK
  set e2 := Real.exp 2 with he2def
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hDE : 0 ≤ (D : ℝ) * E := mul_nonneg hD0 hE0
  have hL6 : (6 : ℝ) ≤ L := by linarith
  have hL1 : 1 ≤ L := by exact_mod_cast (show (1 : ℝ) ≤ L by linarith)
  set P := (L : ℝ) * a₁ * a₂ with hPdef
  have hLa₁ : (L : ℝ) ≤ L * a₁ := le_mul_of_one_le_right (by linarith) ha₁
  have hPL : (L : ℝ) ≤ P := hLa₁.trans (le_mul_of_one_le_right (by linarith) ha₂)
  have hP1 : (L : ℝ) * a₁ ≤ P := le_mul_of_one_le_right (by linarith) ha₂
  have hP2 : a₂ ≤ P := by
    have : (1 : ℝ) ≤ L * a₁ := by nlinarith
    calc a₂ = 1 * a₂ := (one_mul _).symm
      _ ≤ L * a₁ * a₂ := mul_le_mul_of_nonneg_right this (by linarith)
  have hKP : 64 * e2 ^ 2 * P ≤ K := by rw [hPdef]; linarith
  have hP0 : 0 ≤ P := by linarith
  have hKP' : 64 * P ≤ (K : ℝ) := by
    have : P ≤ e2 ^ 2 * P := le_mul_of_one_le_left hP0 (by nlinarith)
    linarith
  have hK1 : 1 ≤ K := by exact_mod_cast (show (1 : ℝ) ≤ K by nlinarith)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hK1r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hb₁ : 0 < b₁ := by omega
  have hb₁r : (K : ℝ) ≤ b₁ := by exact_mod_cast hKb
  have hb₂r : (1 : ℝ) ≤ b₂ := by exact_mod_cast hb₂
  have hlogK : Real.log K ≤ E := by
    rw [Real.log_le_iff_le_exp hKpos]
    refine le_trans ?_ hE₁
    nlinarith
  have hE1 : 1 ≤ E := by
    have : (384 : ℝ) ≤ K := by nlinarith
    linarith [one_le_log_of_four_le (show (4 : ℝ) ≤ K by linarith)]
  have hDL : 2 * (D : ℝ) ≤ L := by nlinarith
  -- the trivial case
  by_cases hΛ1 : 1 ≤ ‖(b₂ : ℂ) * lam₂ - b₁ * lam₁‖
  · refine lt_of_lt_of_le ?_ hΛ1
    rw [Real.exp_lt_one_iff]
    have : (0 : ℝ) < ((K * L : ℕ) : ℝ) := by
      have : 0 < K * L := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    linarith
  push Not at hΛ1
  -- the parameters
  set N : ℕ := (K - 1) * L + 1 with hN
  have hNKL : N ≤ K * L := by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    simp only [hN, Nat.add_sub_cancel, add_mul, one_mul]
    omega
  have hNpos : (0 : ℝ) < N := by positivity
  have hNKLr : (N : ℝ) ≤ K * L := by exact_mod_cast hNKL
  set s := Real.sqrt (N * a₁ * a₂) with hsdef
  have hNa : (0 : ℝ) < N * a₁ * a₂ := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.mpr hNa
  have hs2 : s ^ 2 = N * a₁ * a₂ := Real.sq_sqrt hNa.le
  have hsK : 8 * e2 * s ≤ K :=
    eight_mul_sqrt_le (by linarith) hKpos.le (by positivity) hNKLr hKP
  set R₂ := ⌈s / a₁⌉₊ with hR₂def
  set S₂ := ⌈s / a₂⌉₊ + 1 with hS₂def
  have hR₂lo : s / a₁ ≤ R₂ := Nat.le_ceil _
  have hsa₁ : 0 < s / a₁ := div_pos hs0 (by linarith)
  have hsa₂ : 0 < s / a₂ := div_pos hs0 (by linarith)
  have hR₂hi : (R₂ : ℝ) < s / a₁ + 1 := Nat.ceil_lt_add_one hsa₁.le
  have hS₂lo : s / a₂ + 1 ≤ S₂ := by
    simp only [hS₂def, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (s / a₂)]
  have hS₂hi : (S₂ : ℝ) < s / a₂ + 2 := by
    simp only [hS₂def, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (R := ℝ) hsa₂.le]
  have hR₂1 : 1 ≤ R₂ := Nat.one_le_iff_ne_zero.mpr (by
    intro h
    rw [h, Nat.cast_zero] at hR₂lo
    linarith)
  have hS₂2 : 2 ≤ S₂ := by
    have : 1 ≤ ⌈s / a₂⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h
      have h' := Nat.le_ceil (s / a₂)
      rw [h, Nat.cast_zero] at h'
      linarith)
    omega
  have hRa : (((L + R₂ - 2 : ℕ)) : ℝ) = L + R₂ - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hSa : (((1 + S₂ - 2 : ℕ)) : ℝ) = S₂ - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  set Ra : ℝ := (((L + R₂ - 2 : ℕ)) : ℝ) with hRadef
  set Sa : ℝ := (((1 + S₂ - 2 : ℕ)) : ℝ) with hSadef
  have hRa0 : 0 ≤ Ra := Nat.cast_nonneg _
  have hSa1 : 1 ≤ Sa := by rw [hSa]; have : (2 : ℝ) ≤ S₂ := by exact_mod_cast hS₂2
                           linarith
  clear_value Ra Sa R₂ S₂ s N P e2
  clear hR₂def hS₂def hsdef
  obtain ⟨hRS, hRS4, hRaSa, hR₂K⟩ := size_estimate ha₁ ha₂ hs0 he2 hRa hSa hRa0 hSa1 hR₂hi
    hS₂hi hP1 hP2 hP0 hKP hsK
  have hR₂b : R₂ ≤ b₁ := by
    have : R₂ ≤ K := by exact_mod_cast hR₂K
    omega
  -- `X`
  set X : ℝ := (((L + R₂ - 2) * b₂ + (1 + S₂ - 2) * b₁ : ℕ) : ℝ) with hXdef
  have hX : X = Ra * b₂ + Sa * b₁ := by rw [hXdef, hRadef, hSadef]; push_cast; ring
  obtain ⟨hXK, hX1, hi⟩ := x_bounds hX hRa0 hSa1 hb₁r hKpos hK1r hE₁ hE₂ hRaSa hD0 hL
  have hii : (((L + R₂ - 2 : ℕ)) : ℝ) * Real.log (mulHeight₁ α₁) +
      (((1 + S₂ - 2 : ℕ)) : ℝ) * Real.log (mulHeight₁ α₂) ≤ K / 4 := by
    have := mul_le_mul_of_nonneg_left hH₁ hRa0
    have := mul_le_mul_of_nonneg_left hH₂ (by linarith : (0 : ℝ) ≤ Sa)
    rw [← hRadef, ← hSadef]
    linarith
  have hiii : e2 * ‖lam₁‖ * X / b₂ ≤ K / 2 := by
    have htri : (b₁ : ℝ) * ‖lam₁‖ ≤ b₂ * ‖lam₂‖ + ‖(b₂ : ℂ) * lam₂ - b₁ * lam₁‖ := by
      have := norm_sub_le ((b₂ : ℂ) * lam₂) ((b₂ : ℂ) * lam₂ - b₁ * lam₁)
      rwa [sub_sub_cancel, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at this
    exact mul_norm_div_le hb₂r hΛ1 htri hlam₁ hlam₂ hRa0 (by linarith) hX (by linarith) hRS
  have hiv : 2 + D * Real.log (K * L) < K * L / 4 :=
    two_add_mul_log_lt hD0 hKpos hL6 hlogK hL hDL (by linarith)
  have h1 := (card_image_pow L α₁ α₂ hα₁ hroot).ge
  have h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : 𝕂)).card := by
    rw [card_image_lin R₂ S₂ b₁ b₂ hb₁ hcop hR₂b]
    have : (N : ℝ) ≤ R₂ * S₂ := by
      have hprod : s / a₁ * (s / a₂) = N := by
        rw [div_mul_div_comm, ← sq, hs2]
        field_simp
      rw [← hprod]
      exact mul_le_mul hR₂lo (by linarith) hsa₂.le (by linarith)
    have : N ≤ R₂ * S₂ := by exact_mod_cast this
    omega
  rw [hD] at hi hiv
  rw [he2def] at hiii
  have key := linearForm_lower_bound_recipe K L L R₂ 1 S₂ b₁ b₂ hK1 hL1 hb₂ α₁ α₂ hα₁ hα₂ h1 h2
    w₀ lam₁ lam₂ hl₁ hl₂ hX1 hXK le_rfl hi hii hiii hiv
  rw [← hSadef] at key
  -- conclude
  have hL' : (((L - 1 : ℕ)) : ℝ) ≤ L := by rw [Nat.cast_sub hL1]; simp
  exact exp_neg_three_lt_of_key (by push_cast; ring) (by positivity) hL' (by linarith) hKpos.le
    (by linarith) (by linarith) hb₂r (norm_nonneg _) key

/-- **Closed form.** With `L = ⌈2(3 + DE)⌉`, `K = ⌈64 e⁴ L a₁ a₂⌉`: if
`M = 65 e⁴ (7 + 2DE) a₁ a₂` satisfies `M b₁ ≤ e^E`, `M b₂ ≤ e^E` and `M ≤ b₁`, then
`|b₂ λ₂ - b₁ λ₁| > exp (-195 e⁴ (7 + 2DE)² a₁ a₂)`. -/
theorem linearForm_lower_bound_closed {𝕂 : Type*} [Field 𝕂] [NumberField 𝕂]
    (b₁ b₂ : ℕ) (hb₂ : 0 < b₂) (hcop : Nat.gcd b₁ b₂ = 1)
    (α₁ α₂ : 𝕂) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hroot : ∀ n : ℕ, 0 < n → α₁ ^ n ≠ 1)
    (w₀ : InfinitePlace 𝕂) (lam₁ lam₂ : ℂ) (hl₁ : exp lam₁ = w₀.embedding α₁)
    (hl₂ : exp lam₂ = w₀.embedding α₂) {a₁ a₂ E : ℝ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hH₁ : Real.log (mulHeight₁ α₁) ≤ a₁) (hH₂ : Real.log (mulHeight₁ α₂) ≤ a₂)
    (hlam₁ : ‖lam₁‖ ≤ a₁) (hlam₂ : ‖lam₂‖ + 1 ≤ a₂) (hE0 : 0 ≤ E)
    (hE₁ : 65 * Real.exp 4 * (7 + 2 * Module.finrank ℚ 𝕂 * E) * a₁ * a₂ * b₁ ≤ Real.exp E)
    (hE₂ : 65 * Real.exp 4 * (7 + 2 * Module.finrank ℚ 𝕂 * E) * a₁ * a₂ * b₂ ≤ Real.exp E)
    (hb₁ : 65 * Real.exp 4 * (7 + 2 * Module.finrank ℚ 𝕂 * E) * a₁ * a₂ ≤ b₁) :
    Real.exp (-(195 * Real.exp 4 * (7 + 2 * Module.finrank ℚ 𝕂 * E) ^ 2 * a₁ * a₂)) <
      ‖b₂ * lam₂ - b₁ * lam₁‖ := by
  classical
  set D := Module.finrank ℚ 𝕂 with hD
  clear_value D
  set e4 := Real.exp 4 with he4
  have he4' : 1 ≤ e4 := Real.one_le_exp (by norm_num)
  clear_value e4
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hDE : 0 ≤ (D : ℝ) * E := mul_nonneg hD0 hE0
  set L := ⌈2 * (3 + D * E)⌉₊ with hLdef
  have hL : 2 * (3 + D * E) ≤ (L : ℝ) := Nat.le_ceil _
  have hL' : (L : ℝ) < 7 + 2 * D * E := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * (3 + D * E) by positivity)
    linarith
  clear_value L
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hP : 1 ≤ e4 * L * a₁ * a₂ := by
    have h1 : 1 ≤ e4 * L := by nlinarith
    have h2 : 1 ≤ e4 * L * a₁ := by nlinarith
    nlinarith
  set K := ⌈64 * e4 * L * a₁ * a₂⌉₊ with hKdef
  have hK : 64 * e4 * L * a₁ * a₂ ≤ (K : ℝ) := Nat.le_ceil _
  have hK' : (K : ℝ) < 64 * e4 * L * a₁ * a₂ + 1 := Nat.ceil_lt_add_one (by positivity)
  clear_value K
  set M := 65 * e4 * (7 + 2 * D * E) * a₁ * a₂ with hMdef
  have hKM : (K : ℝ) ≤ M := by
    have : 65 * e4 * L * a₁ * a₂ ≤ M := by
      rw [hMdef]
      have h := mul_le_mul_of_nonneg_left hL'.le (by positivity : (0 : ℝ) ≤ 65 * e4)
      have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ a₁ * a₂)
      linarith
    linarith
  have hb₁0 : (0 : ℝ) ≤ b₁ := Nat.cast_nonneg _
  have hb₂0 : (0 : ℝ) ≤ b₂ := Nat.cast_nonneg _
  have hKb : K ≤ b₁ := by exact_mod_cast hKM.trans hb₁
  have hE₁' : (K : ℝ) * b₁ ≤ Real.exp E :=
    (mul_le_mul_of_nonneg_right hKM hb₁0).trans hE₁
  have hE₂' : (K : ℝ) * b₂ ≤ Real.exp E :=
    (mul_le_mul_of_nonneg_right hKM hb₂0).trans hE₂
  rw [he4] at hK
  rw [hD] at hL
  have main := linearForm_lower_bound_explicit K L b₁ b₂ hb₂ hcop α₁ α₂ hα₁ hα₂ hroot w₀ lam₁ lam₂
    hl₁ hl₂ ha₁ ha₂ hH₁ hH₂ hlam₁ hlam₂ hL hK hE0 hE₁' hE₂' hKb
  refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) main
  have hKL : ((K * L : ℕ) : ℝ) ≤ 65 * e4 * (7 + 2 * D * E) ^ 2 * a₁ * a₂ := by
    push_cast
    have h1 : (K : ℝ) ≤ 65 * e4 * L * a₁ * a₂ := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hL0
    have h3 : (L : ℝ) * L ≤ (7 + 2 * D * E) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 65 * e4 * a₁ * a₂)
    nlinarith
  linarith

end BakerLean.Laurent
