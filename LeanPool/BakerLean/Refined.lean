/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import LeanPool.BakerLean.Main
public import LeanPool.BakerLean.DetSchwarzConst

/-!
# Laurent's lower bound with the refined perturbation argument

The crude bound `Laurent.linearForm_lower_bound` needs `|Λ| ≳ (X/ρ)^{ν(ν-1)/2}`. Treating the
perturbation `exp (ℓ s Λ / b₂)` column by column (`Laurent.norm_det_mul_exp_le_refined`) improves
this
to `|Λ| ≳ (X/ρ)^ν`, the shape of Laurent 2008, Theorem 1 (`|Λ| > ϱ^{-μ K L}`).
-/

@[expose] public section

open NumberField Height Finset Matrix Complex

namespace BakerLean.Laurent

variable {ν : ℕ}

/-- **Refined analytic upper bound** for interpolation determinants with entries
`p_i(x_j) exp(ℓ_i (r_j λ₁ + s_j λ₂))`, valid when `δ = L_m S_m |Λ| / b₂` satisfies
`δ ≤ 1` and `2 δ ≤ (X/ρ)^ν`. -/
theorem norm_interpolationDet_le_refined (lam₁ lam₂ : ℂ) {b₁ b₂ : ℕ} (hb₂ : 0 < b₂)
    (p : Fin ν → ℂ → ℂ) (hp : ∀ i, Differentiable ℂ (p i)) (B : Fin ν → ℝ)
    {ρ : ℝ} (hpB : ∀ i (w : ℂ), ‖w‖ ≤ ρ → ‖p i w‖ ≤ B i)
    (ℓ r s : Fin ν → ℕ) {X : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ)
    (hx : ∀ j, ((r j * b₂ + s j * b₁ : ℕ) : ℝ) ≤ X) {Lm Sm : ℕ}
    (hℓ : ∀ i, ℓ i ≤ Lm) (hs : ∀ j, s j ≤ Sm)
    (hδ1 : (Lm * Sm * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂ : ℝ) ≤ 1)
    (hδ : 2 * (Lm * Sm * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂ : ℝ) ≤ (X / ρ) ^ ν) :
    ‖det (of fun i j => p i ((r j * b₂ + s j * b₁ : ℕ) : ℂ) *
        exp (ℓ i * (r j * lam₁ + s j * lam₂)))‖ ≤
      2 ^ ν * (ν.factorial * (∏ i, B i * Real.exp (ℓ i * ‖lam₁‖ * ρ / b₂)) *
        (X / ρ) ^ (ν * (ν - 1) / 2)) := by
  set Λ := b₂ * lam₂ - b₁ * lam₁
  set M : Fin ν → ℝ := fun i => B i * Real.exp (ℓ i * ‖lam₁‖ * ρ / b₂)
  set ψ : Fin ν → ℂ → ℂ := fun i w => p i w * exp (ℓ i * lam₁ * w / b₂)
  set E : Matrix (Fin ν) (Fin ν) ℂ := of fun i j => ℓ i * s j * Λ / b₂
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
  have hE : ∀ i j, ‖E i j‖ ≤ Lm * Sm * ‖Λ‖ / b₂ := fun i j => by
    simp only [E, of_apply, norm_div, norm_mul, Complex.norm_natCast]
    gcongr
    · exact_mod_cast hℓ i
    · exact_mod_cast hs j
  have hsplit : (of fun i j => p i ((r j * b₂ + s j * b₁ : ℕ) : ℂ) *
      exp (ℓ i * (r j * lam₁ + s j * lam₂))) =
      of fun i j => ψ i ((r j * b₂ + s j * b₁ : ℕ) : ℂ) * exp (E i j) := by
    ext i j
    simp only [of_apply, E, Λ, ψ]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    have : (b₂ : ℂ) ≠ 0 := by exact_mod_cast hb₂.ne'
    push_cast
    field_simp
    ring
  rw [hsplit]
  exact norm_det_mul_exp_le_refined ψ (fun i => by simp only [ψ]; have := hp i; fun_prop) _ hX hXρ
    hxn M hψ E hE (by positivity) hδ1 hδ

variable {𝕂 : Type*} [Field 𝕂] [NumberField 𝕂]

/-- **Lower bound for the linear form, refined** (crude constants, Laurent 2008 Theorem 1 shape).
With `ν = KL`, `a = (X/ρ)^{ν(ν-1)/2}`, `C₀ = ν! ∏ (ρ+k)^k/k! · e^{ℓ|λ₁|ρ/b₂}`, if
`(2^ν C₀ a)^{m₀} · A^{D-m₀} · H(α₁)^{(L-1)(R-1)ν} · H(α₂)^{(L-1)(S-1)ν} < 1`, then
`(L-1)(S-1)|Λ|/b₂ > min((X/ρ)^ν / 2, 1)`. -/
theorem linearForm_lower_bound_refined [DecidableEq 𝕂] (K L R₁ R₂ S₁ S₂ b₁ b₂ : ℕ) (hb₂ : 0 < b₂)
    (α₁ α₂ : 𝕂) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (h1 : L ≤ ((range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card)
    (h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : 𝕂)).card)
    (w₀ : InfinitePlace 𝕂) (lam₁ lam₂ : ℂ) (hl₁ : exp lam₁ = w₀.embedding α₁)
    (hl₂ : exp lam₂ = w₀.embedding α₂) {X ρ : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ)
    (hXmax : (((R₁ + R₂ - 2) * b₂ + (S₁ + S₂ - 2) * b₁ : ℕ) : ℝ) ≤ X)
    (hparam : (2 ^ (K * L) * ((K * L).factorial *
          (∏ i : Fin K × Fin L, (ρ + i.1.val) ^ i.1.val / i.1.val.factorial *
            Real.exp (i.2.val * ‖lam₁‖ * ρ / b₂)) *
          (X / ρ) ^ ((K * L) * (K * L - 1) / 2))) ^ w₀.mult *
      (∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial)) ^
        (Module.finrank ℚ 𝕂 - w₀.mult) *
      (mulHeight₁ α₁ ^ ((L - 1) * (R₁ + R₂ - 2) * (K * L)) *
        mulHeight₁ α₂ ^ ((L - 1) * (S₁ + S₂ - 2) * (K * L))) < 1) :
    min ((X / ρ) ^ (K * L) / 2) 1 <
      ((L - 1 : ℕ) * (S₁ + S₂ - 2 : ℕ) * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂ : ℝ) := by
  by_contra hcon
  push Not at hcon
  have hδ1 := hcon.trans (min_le_right _ _)
  have hδ : 2 * ((L - 1 : ℕ) * (S₁ + S₂ - 2 : ℕ) * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂ : ℝ) ≤
      (X / ρ) ^ (K * L) := by have := hcon.trans (min_le_left _ _); linarith
  obtain ⟨f, -, hΔ⟩ := exists_laurent_minor_ne_zero K L R₁ R₂ S₁ S₂ b₁ b₂ hb₂ α₁ α₂ hα₁ hα₂ h1 h2
  have hr : ∀ j, (f j).1.val ≤ R₁ + R₂ - 2 := fun j ↦ by have := (f j).1.isLt; omega
  have hs : ∀ j, (f j).2.val ≤ S₁ + S₂ - 2 := fun j ↦ by have := (f j).2.isLt; omega
  have hx : ∀ j, (((f j).1.val * b₂ + (f j).2.val * b₁ : ℕ) : ℝ) ≤ X := fun j ↦ by
    refine le_trans ?_ hXmax
    gcongr
    · exact hr j
    · exact hs j
  have hlow := one_le_laurent_minor' b₁ b₂ α₁ α₂ f hΔ w₀ hX.le hx
  set e := (finProdFinEquiv : Fin K × Fin L ≃ Fin (K * L))
  have hup := norm_interpolationDet_le_refined lam₁ lam₂ hb₂
    (fun i ↦ binomFn (e.symm i).1.val) (fun i ↦ differentiable_binomFn _)
    (fun i ↦ (ρ + (e.symm i).1.val) ^ (e.symm i).1.val / (e.symm i).1.val.factorial)
    (fun i w hw ↦ norm_binomFn_le _ hw) (fun i ↦ (e.symm i).2.val)
    (fun j ↦ (f (e.symm j)).1.val) (fun j ↦ (f (e.symm j)).2.val) hX hXρ (fun j ↦ hx _)
    (Lm := L - 1) (Sm := S₁ + S₂ - 2) (fun i ↦ Nat.le_sub_one_of_lt (e.symm i).2.isLt)
    (fun j ↦ hs _) hδ1 hδ
  simp only [binomFn_natCast] at hup
  rw [← place_minor_eq b₁ b₂ α₁ α₂ f w₀ hl₁ hl₂] at hup
  rw [Equiv.prod_comp e.symm (fun i : Fin K × Fin L ↦ (ρ + i.1.val) ^ i.1.val /
    i.1.val.factorial * Real.exp (i.2.val * ‖lam₁‖ * ρ / b₂))] at hup
  have hH₁ : mulHeight₁ α₁ ^ (∑ j : Fin K × Fin L, (L - 1) * (f j).1.val) ≤
      mulHeight₁ α₁ ^ ((L - 1) * (R₁ + R₂ - 2) * (K * L)) := by
    refine pow_le_pow_right₀ (one_le_mulHeight₁ _) ?_
    calc ∑ j : Fin K × Fin L, (L - 1) * (f j).1.val
        ≤ ∑ _j : Fin K × Fin L, (L - 1) * (R₁ + R₂ - 2) :=
          sum_le_sum fun j _ ↦ by gcongr; exact hr j
      _ = _ := by simp [mul_comm]
  have hH₂ : mulHeight₁ α₂ ^ (∑ j : Fin K × Fin L, (L - 1) * (f j).2.val) ≤
      mulHeight₁ α₂ ^ ((L - 1) * (S₁ + S₂ - 2) * (K * L)) := by
    refine pow_le_pow_right₀ (one_le_mulHeight₁ _) ?_
    calc ∑ j : Fin K × Fin L, (L - 1) * (f j).2.val
        ≤ ∑ _j : Fin K × Fin L, (L - 1) * (S₁ + S₂ - 2) :=
          sum_le_sum fun j _ ↦ by gcongr; exact hs j
      _ = _ := by simp [mul_comm]
  have hA : 0 ≤ (∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial)) ^
      (Module.finrank ℚ 𝕂 - w₀.mult) :=
    pow_nonneg (Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (pow_nonneg hX.le _) (Nat.cast_nonneg _))) _
  have hΔ0 : 0 ≤ w₀ ((laurentMatrix K L (R₁ + R₂ - 1) (S₁ + S₂ - 1) b₁ b₂ α₁ α₂).submatrix id f).det
      :=
    w₀.val.nonneg _
  have := hlow.trans (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΔ0 hup _) hA)
    (mul_le_mul hH₁ hH₂ (pow_nonneg (mulHeight₁_nonneg _) _) (pow_nonneg (mulHeight₁_nonneg _) _))
    (mul_nonneg (pow_nonneg (mulHeight₁_nonneg _) _) (pow_nonneg (mulHeight₁_nonneg _) _))
    (mul_nonneg (pow_nonneg (hΔ0.trans hup) _) hA))
  linarith

end BakerLean.Laurent
