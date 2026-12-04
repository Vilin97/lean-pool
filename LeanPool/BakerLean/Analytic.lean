/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import LeanPool.BakerLean.DetSchwarz
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# The analytic upper bound for Laurent's interpolation determinant (disc version)

Let `λ₁, λ₂ ∈ ℂ` (logarithms of `α₁, α₂`), `b₁, b₂` positive integers and
`Λ = b₂ λ₂ - b₁ λ₁`. Laurent's interpolation matrix has rows indexed by pairs `(k, ℓ)` and columns
by pairs `(r, s)`, with entries
`(r b₂ + s b₁) ^ k · exp (ℓ (r λ₁ + s λ₂)) = (r b₂ + s b₁) ^ k · α₁ ^ (ℓ r) · α₂ ^ (ℓ s)`.

Writing `x = r b₂ + s b₁`, we have `r λ₁ + s λ₂ = (x λ₁ + s Λ) / b₂`, so the entry is
`φ_{k,ℓ}(x) · exp (ℓ s Λ / b₂)` with the entire function `φ_{k,ℓ}(w) = w ^ k exp (ℓ λ₁ w / b₂)`.
For `Λ = 0` the determinant is bounded by the Schwarz-type lemma `Laurent.norm_det_le`; for small
`Λ` we add a perturbation term (`Laurent.norm_det_mul_exp_sub_le`).

Main result: `Laurent.norm_interpolationDet_le`.
-/

@[expose] public section

open Finset Matrix Complex

namespace BakerLean.Laurent

variable {ν : ℕ}

/-- **Perturbation of a determinant by small exponential factors.** -/
theorem norm_det_mul_exp_sub_le (A E : Matrix (Fin ν) (Fin ν) ℂ) (M : Fin ν → ℝ) {δ : ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ M i) (hE : ∀ i j, ‖E i j‖ ≤ δ) (hνδ : ν * δ ≤ 1) :
    ‖det (of fun i j => A i j * exp (E i j)) - det A‖ ≤
      ν.factorial * (∏ i, M i) * (2 * (ν * δ)) := by
  have hM : ∀ i, 0 ≤ M i := fun i => (norm_nonneg _).trans (hA i i)
  rw [det_apply, det_apply, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin ν),
      ‖Equiv.Perm.sign σ • ∏ i, (of fun i j => A i j * exp (E i j)) (σ i) i -
        Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ (∏ i, M i) * (2 * (ν * δ)) := by
    intro σ
    rw [← smul_sub, Units.smul_def, zsmul_eq_mul, norm_mul]
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul]
    simp only [of_apply, prod_mul_distrib, ← Complex.exp_sum]
    rw [← mul_sub_one, norm_mul, norm_prod, ← Equiv.prod_comp σ M]
    have hsum : ‖∑ i, E (σ i) i‖ ≤ ν * δ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖E (σ i) i‖ ≤ ∑ _i : Fin ν, δ := sum_le_sum fun i _ => hE _ _
        _ = ν * δ := by simp
    exact mul_le_mul (prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hA _ _)
      ((norm_exp_sub_one_le (hsum.trans hνδ)).trans (by linarith)) (norm_nonneg _)
      (prod_nonneg fun i _ => hM _)
  refine (sum_le_sum fun σ _ => hterm σ).trans ?_
  simp [Fintype.card_perm, mul_assoc]

/-- The entire functions of Laurent's construction. -/
noncomputable def phi (lam₁ : ℂ) (b₂ : ℕ) (k ℓ : ℕ) (w : ℂ) : ℂ :=
  w ^ k * exp (ℓ * lam₁ * w / b₂)

lemma differentiable_phi (lam₁ : ℂ) (b₂ k ℓ : ℕ) : Differentiable ℂ (phi lam₁ b₂ k ℓ) := by
  unfold phi; fun_prop

lemma norm_phi_le (lam₁ : ℂ) {b₂ : ℕ} (hb₂ : 0 < b₂) (k ℓ : ℕ) {w : ℂ} {ρ : ℝ} (hw : ‖w‖ ≤ ρ) :
    ‖phi lam₁ b₂ k ℓ w‖ ≤ ρ ^ k * Real.exp (ℓ * ‖lam₁‖ * ρ / b₂) := by
  unfold phi
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hw
  rw [norm_mul, norm_pow]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw k) ?_ (norm_nonneg _) (pow_nonneg hρ k)
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  gcongr

/-- Laurent's entries split as `φ_{k,ℓ}(r b₂ + s b₁) · exp (ℓ s Λ / b₂)`. -/
lemma entry_eq {lam₁ lam₂ : ℂ} {b₁ b₂ : ℕ} (hb₂ : 0 < b₂) (k ℓ r s : ℕ) :
    ((r * b₂ + s * b₁ : ℕ) : ℂ) ^ k * exp (ℓ * (r * lam₁ + s * lam₂)) =
      phi lam₁ b₂ k ℓ ((r * b₂ + s * b₁ : ℕ) : ℂ) *
        exp (ℓ * s * (b₂ * lam₂ - b₁ * lam₁) / b₂) := by
  unfold phi
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  have : (b₂ : ℂ) ≠ 0 := by exact_mod_cast hb₂.ne'
  push_cast
  field_simp
  ring

/-- **Analytic upper bound** for Laurent's interpolation determinant (disc version).
Rows `i` carry `(k i, ℓ i)` and columns `j` carry `(r j, s j)`; `x_j = r_j b₂ + s_j b₁`.
If all `|x_j| ≤ X ≤ ρ` and `ν · (max ℓ) (max s) |Λ| / b₂ ≤ 1`, then
`|Δ| ≤ ν! ∏ M_i · ((X/ρ)^{ν(ν-1)/2} + 2 ν δ)`, where `M_i = ρ ^ k_i · exp (ℓ_i |λ₁| ρ / b₂)`. -/
theorem norm_interpolationDet_le (lam₁ lam₂ : ℂ) {b₁ b₂ : ℕ} (hb₂ : 0 < b₂)
    (k ℓ r s : Fin ν → ℕ) {X ρ : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ)
    (hx : ∀ j, ((r j * b₂ + s j * b₁ : ℕ) : ℝ) ≤ X) {Lm Sm : ℕ}
    (hℓ : ∀ i, ℓ i ≤ Lm) (hs : ∀ j, s j ≤ Sm)
    (hsmall : ν * (Lm * Sm * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂) ≤ 1) :
    ‖det (of fun i j => ((r j * b₂ + s j * b₁ : ℕ) : ℂ) ^ (k i) *
        exp (ℓ i * (r j * lam₁ + s j * lam₂)))‖ ≤
      ν.factorial * (∏ i, ρ ^ k i * Real.exp (ℓ i * ‖lam₁‖ * ρ / b₂)) *
        ((X / ρ) ^ (ν * (ν - 1) / 2) +
          2 * (ν * (Lm * Sm * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂))) := by
  set Λ := b₂ * lam₂ - b₁ * lam₁
  set δ := Lm * Sm * ‖Λ‖ / b₂
  set M : Fin ν → ℝ := fun i => ρ ^ k i * Real.exp (ℓ i * ‖lam₁‖ * ρ / b₂)
  set A : Matrix (Fin ν) (Fin ν) ℂ := of fun i j => phi lam₁ b₂ (k i) (ℓ i)
    ((r j * b₂ + s j * b₁ : ℕ) : ℂ)
  set E : Matrix (Fin ν) (Fin ν) ℂ := of fun i j => ℓ i * s j * Λ / b₂
  have hρ : 0 < ρ := hX.trans_le hXρ
  have hxn : ∀ j, ‖((r j * b₂ + s j * b₁ : ℕ) : ℂ)‖ ≤ X := fun j => by
    rw [Complex.norm_natCast]; exact hx j
  have hA : ∀ i j, ‖A i j‖ ≤ M i := fun i j =>
    norm_phi_le lam₁ hb₂ _ _ ((hxn j).trans hXρ)
  have hE : ∀ i j, ‖E i j‖ ≤ δ := fun i j => by
    simp only [E, of_apply, norm_div, norm_mul, Complex.norm_natCast, δ]
    have hb : (0 : ℝ) < b₂ := by exact_mod_cast hb₂
    gcongr
    · exact_mod_cast hℓ i
    · exact_mod_cast hs j
  have hsplit : (of fun i j => ((r j * b₂ + s j * b₁ : ℕ) : ℂ) ^ (k i) *
      exp (ℓ i * (r j * lam₁ + s j * lam₂))) = of fun i j => A i j * exp (E i j) := by
    ext i j
    simp only [of_apply, A, E, Λ]
    rw [entry_eq hb₂]
  rw [hsplit]
  have h0 : ‖det A‖ ≤ ν.factorial * (∏ i, M i) * (X / ρ) ^ (ν * (ν - 1) / 2) :=
    norm_det_le (fun i => phi lam₁ b₂ (k i) (ℓ i)) (fun i => differentiable_phi _ _ _ _) _
      hX hXρ hxn M (fun i w hw => norm_phi_le lam₁ hb₂ _ _ hw)
  have h1 := norm_det_mul_exp_sub_le A E M hA hE hsmall
  calc ‖det (of fun i j => A i j * exp (E i j))‖
      ≤ ‖det (of fun i j => A i j * exp (E i j)) - det A‖ + ‖det A‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by linarith

/-- **Analytic upper bound, general rows.** Same as `norm_interpolationDet_le` with `x ^ k` replaced
  by
entire functions `p i` bounded by `B i` on the disc `‖w‖ ≤ ρ`. -/
theorem norm_interpolationDet_le_of (lam₁ lam₂ : ℂ) {b₁ b₂ : ℕ} (hb₂ : 0 < b₂)
    (p : Fin ν → ℂ → ℂ) (hp : ∀ i, Differentiable ℂ (p i)) (B : Fin ν → ℝ)
    {ρ : ℝ} (hpB : ∀ i (w : ℂ), ‖w‖ ≤ ρ → ‖p i w‖ ≤ B i)
    (ℓ r s : Fin ν → ℕ) {X : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ)
    (hx : ∀ j, ((r j * b₂ + s j * b₁ : ℕ) : ℝ) ≤ X) {Lm Sm : ℕ}
    (hℓ : ∀ i, ℓ i ≤ Lm) (hs : ∀ j, s j ≤ Sm)
    (hsmall : ν * (Lm * Sm * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂) ≤ 1) :
    ‖det (of fun i j => p i ((r j * b₂ + s j * b₁ : ℕ) : ℂ) *
        exp (ℓ i * (r j * lam₁ + s j * lam₂)))‖ ≤
      ν.factorial * (∏ i, B i * Real.exp (ℓ i * ‖lam₁‖ * ρ / b₂)) *
        ((X / ρ) ^ (ν * (ν - 1) / 2) +
          2 * (ν * (Lm * Sm * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂))) := by
  set Λ := b₂ * lam₂ - b₁ * lam₁
  set δ := Lm * Sm * ‖Λ‖ / b₂
  set M : Fin ν → ℝ := fun i => B i * Real.exp (ℓ i * ‖lam₁‖ * ρ / b₂)
  set ψ : Fin ν → ℂ → ℂ := fun i w => p i w * exp (ℓ i * lam₁ * w / b₂)
  set A : Matrix (Fin ν) (Fin ν) ℂ := of fun i j => ψ i ((r j * b₂ + s j * b₁ : ℕ) : ℂ)
  set E : Matrix (Fin ν) (Fin ν) ℂ := of fun i j => ℓ i * s j * Λ / b₂
  have hρ : 0 < ρ := hX.trans_le hXρ
  have hb : (0 : ℝ) < b₂ := by exact_mod_cast hb₂
  have hxn : ∀ j, ‖((r j * b₂ + s j * b₁ : ℕ) : ℂ)‖ ≤ X := fun j => by
    rw [Complex.norm_natCast]; exact hx j
  have hψ : ∀ i (w : ℂ), ‖w‖ ≤ ρ → ‖ψ i w‖ ≤ M i := fun i w hw => by
    simp only [ψ, M, norm_mul]
    refine mul_le_mul (hpB i w hw) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hpB i w hw))
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    gcongr
  have hA : ∀ i j, ‖A i j‖ ≤ M i := fun i j => hψ i _ ((hxn j).trans hXρ)
  have hE : ∀ i j, ‖E i j‖ ≤ δ := fun i j => by
    simp only [E, of_apply, norm_div, norm_mul, Complex.norm_natCast, δ]
    gcongr
    · exact_mod_cast hℓ i
    · exact_mod_cast hs j
  have hsplit : (of fun i j => p i ((r j * b₂ + s j * b₁ : ℕ) : ℂ) *
      exp (ℓ i * (r j * lam₁ + s j * lam₂))) = of fun i j => A i j * exp (E i j) := by
    ext i j
    simp only [of_apply, A, E, Λ, ψ]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    have : (b₂ : ℂ) ≠ 0 := by exact_mod_cast hb₂.ne'
    push_cast
    field_simp
    ring
  rw [hsplit]
  have h0 : ‖det A‖ ≤ ν.factorial * (∏ i, M i) * (X / ρ) ^ (ν * (ν - 1) / 2) :=
    norm_det_le ψ (fun i => by simp only [ψ]; have := hp i; fun_prop) _ hX hXρ hxn M hψ
  have h1 := norm_det_mul_exp_sub_le A E M hA hE hsmall
  calc ‖det (of fun i j => A i j * exp (E i j))‖
      ≤ ‖det (of fun i j => A i j * exp (E i j)) - det A‖ + ‖det A‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by linarith

/-- The binomial polynomial `w ↦ binom(w, k) = w (w-1) ⋯ (w-k+1) / k!` as an entire function. -/
noncomputable def binomFn (k : ℕ) (w : ℂ) : ℂ :=
  (descPochhammer ℂ k).eval w / k.factorial

lemma differentiable_binomFn (k : ℕ) : Differentiable ℂ (binomFn k) := by
  unfold binomFn
  exact (Polynomial.differentiable _).div_const _

lemma binomFn_natCast (n k : ℕ) : binomFn k (n : ℂ) = (n.choose k : ℂ) := by
  unfold binomFn
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  field_simp

lemma norm_binomFn_le (k : ℕ) {w : ℂ} {ρ : ℝ} (hw : ‖w‖ ≤ ρ) :
    ‖binomFn k w‖ ≤ (ρ + k) ^ k / k.factorial := by
  unfold binomFn
  rw [norm_div, Complex.norm_natCast, descPochhammer_eval_eq_prod_range]
  gcongr
  rw [norm_prod]
  calc ∏ i ∈ range k, ‖w - i‖ ≤ ∏ _i ∈ range k, (ρ + k) := by
        refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => ?_
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_natCast]
        have : (i : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hi).le
        linarith
    _ = (ρ + k) ^ k := by simp

/-- **Analytic upper bound for Laurent's binomial interpolation determinant**: entries
`binom(r b₂ + s b₁, k) · exp(ℓ (r λ₁ + s λ₂))`. -/
theorem norm_binomialInterpolationDet_le (lam₁ lam₂ : ℂ) {b₁ b₂ : ℕ} (hb₂ : 0 < b₂)
    (k ℓ r s : Fin ν → ℕ) {X ρ : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ)
    (hx : ∀ j, ((r j * b₂ + s j * b₁ : ℕ) : ℝ) ≤ X) {Lm Sm : ℕ}
    (hℓ : ∀ i, ℓ i ≤ Lm) (hs : ∀ j, s j ≤ Sm)
    (hsmall : ν * (Lm * Sm * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂) ≤ 1) :
    ‖det (of fun i j => (((r j * b₂ + s j * b₁).choose (k i) : ℕ) : ℂ) *
        exp (ℓ i * (r j * lam₁ + s j * lam₂)))‖ ≤
      ν.factorial * (∏ i, (ρ + k i) ^ k i / (k i).factorial *
          Real.exp (ℓ i * ‖lam₁‖ * ρ / b₂)) *
        ((X / ρ) ^ (ν * (ν - 1) / 2) +
          2 * (ν * (Lm * Sm * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂))) := by
  have := norm_interpolationDet_le_of lam₁ lam₂ hb₂ (fun i => binomFn (k i))
    (fun i => differentiable_binomFn _) (fun i => (ρ + k i) ^ k i / (k i).factorial)
    (fun i w hw => norm_binomFn_le _ hw) ℓ r s hX hXρ hx hℓ hs hsmall
  simpa only [binomFn_natCast] using this

end BakerLean.Laurent
