/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import LeanPool.BakerLean.Analytic
public import LeanPool.BakerLean.Arithmetic

/-!
# The main inequality of Laurent's method (two logarithms, crude version)

Combining
* the zero lemma (`Laurent.exists_laurent_minor_ne_zero`): some `KL × KL` minor `Δ` of Laurent's
  matrix is nonzero;
* the analytic upper bound (`Laurent.norm_binomialInterpolationDet_le`) for `|Δ|` at an infinite
place
  `w₀`, when `Λ = b₂ λ₂ - b₁ λ₁` is small;
* the Liouville lower bound (`Laurent.one_le_laurent_minor'`),

we get `Laurent.main_inequality`: an explicit inequality between the parameters which must hold
whenever `|Λ|` is small. Its failure for a choice of parameters yields a lower bound for `|Λ|`.
-/

@[expose] public section

open NumberField Height Finset Matrix Complex

namespace BakerLean.Laurent

variable {𝕂 : Type*} [Field 𝕂] [NumberField 𝕂]

omit [NumberField 𝕂] in
/-- The value at `w₀` of a minor of Laurent's matrix is a complex interpolation determinant. -/
lemma place_minor_eq {K L R S : ℕ} (b₁ b₂ : ℕ) (α₁ α₂ : 𝕂) (f : Fin K × Fin L → Fin R × Fin S)
    (w₀ : InfinitePlace 𝕂) {lam₁ lam₂ : ℂ} (hl₁ : exp lam₁ = w₀.embedding α₁)
    (hl₂ : exp lam₂ = w₀.embedding α₂) :
    w₀ ((laurentMatrix K L R S b₁ b₂ α₁ α₂).submatrix id f).det =
      ‖det (of fun i j : Fin (K * L) =>
        ((((f (finProdFinEquiv.symm j)).1.val * b₂ + (f (finProdFinEquiv.symm j)).2.val * b₁).choose
          (finProdFinEquiv.symm i).1.val : ℕ) : ℂ) *
        exp ((finProdFinEquiv.symm i).2.val *
          ((f (finProdFinEquiv.symm j)).1.val * lam₁ + (f (finProdFinEquiv.symm j)).2.val * lam₂)))‖
              := by
  rw [← InfinitePlace.norm_embedding_eq, RingHom.map_det,
    ← det_reindex_self finProdFinEquiv]
  congr 2
  ext i j
  simp only [reindex_apply, submatrix_apply, RingHom.mapMatrix_apply, map_apply, id, of_apply,
    laurentMatrix, map_mul, map_pow, map_natCast]
  rw [← hl₁, ← hl₂, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
    ← Complex.exp_nat_mul]

/-- **Main inequality** (crude version of Laurent 2008, Theorem 1). Assume the counting hypotheses
of the zero lemma, `exp λᵢ = αᵢ` at the infinite place `w₀`, `(R-1) b₂ + (S-1) b₁ ≤ X ≤ ρ` and the
smallness condition `KL · (L-1)(S-1)|Λ|/b₂ ≤ 1` on `Λ = b₂ λ₂ - b₁ λ₁`. Then
`1 ≤ U^{m₀} · A^{D-m₀} · H(α₁)^{(L-1)(R-1)KL} · H(α₂)^{(L-1)(S-1)KL}` where `U` is the analytic
upper bound and `A` the bound for the binomial row norms. -/
theorem main_inequality [DecidableEq 𝕂] (K L R₁ R₂ S₁ S₂ b₁ b₂ : ℕ) (hb₂ : 0 < b₂) (α₁ α₂ : 𝕂)
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (h1 : L ≤ ((range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card)
    (h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : 𝕂)).card)
    (w₀ : InfinitePlace 𝕂) (lam₁ lam₂ : ℂ) (hl₁ : exp lam₁ = w₀.embedding α₁)
    (hl₂ : exp lam₂ = w₀.embedding α₂) {X ρ : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ)
    (hXmax : (((R₁ + R₂ - 2) * b₂ + (S₁ + S₂ - 2) * b₁ : ℕ) : ℝ) ≤ X)
    (hsmall : ((K * L : ℕ) : ℝ) *
      ((L - 1 : ℕ) * (S₁ + S₂ - 2 : ℕ) * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂) ≤ 1) :
    1 ≤ ((K * L).factorial *
          (∏ i : Fin K × Fin L, (ρ + i.1.val) ^ i.1.val / i.1.val.factorial *
            Real.exp (i.2.val * ‖lam₁‖ * ρ / b₂)) *
          ((X / ρ) ^ ((K * L) * (K * L - 1) / 2) + 2 * (((K * L : ℕ) : ℝ) *
            ((L - 1 : ℕ) * (S₁ + S₂ - 2 : ℕ) * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂)))) ^ w₀.mult *
      (∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial)) ^
        (Module.finrank ℚ 𝕂 - w₀.mult) *
      (mulHeight₁ α₁ ^ ((L - 1) * (R₁ + R₂ - 2) * (K * L)) *
        mulHeight₁ α₂ ^ ((L - 1) * (S₁ + S₂ - 2) * (K * L))) := by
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
  have hup := norm_binomialInterpolationDet_le lam₁ lam₂ hb₂
    (fun i ↦ (e.symm i).1.val) (fun i ↦ (e.symm i).2.val)
    (fun j ↦ (f (e.symm j)).1.val) (fun j ↦ (f (e.symm j)).2.val) hX hXρ (fun j ↦ hx _)
    (Lm := L - 1) (Sm := S₁ + S₂ - 2) (fun i ↦ Nat.le_sub_one_of_lt (e.symm i).2.isLt)
    (fun j ↦ hs _) hsmall
  rw [← place_minor_eq b₁ b₂ α₁ α₂ f w₀ hl₁ hl₂] at hup
  rw [Equiv.prod_comp e.symm (fun i : Fin K × Fin L ↦ (ρ + i.1.val) ^ i.1.val /
    i.1.val.factorial * Real.exp (i.2.val * ‖lam₁‖ * ρ / b₂))] at hup
  refine hlow.trans ?_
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
  exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΔ0 hup _) hA)
    (mul_le_mul hH₁ hH₂ (pow_nonneg (mulHeight₁_nonneg _) _) (pow_nonneg (mulHeight₁_nonneg _) _))
    (mul_nonneg (pow_nonneg (mulHeight₁_nonneg _) _) (pow_nonneg (mulHeight₁_nonneg _) _))
    (mul_nonneg (pow_nonneg (hΔ0.trans hup) _) hA)

/-- **Lower bound for the linear form** (crude Laurent 2008, Theorem 1 shape). With
`a = (X/ρ)^{KL(KL-1)/2}`, `C₀ = (KL)! ∏ (ρ+k)^k/k! · e^{ℓ|λ₁|ρ/b₂}`, if the parameters satisfy
`(2 C₀ a)^{m₀} · A^{D-m₀} · H(α₁)^{…} · H(α₂)^{…} < 1`, then
`KL · (L-1)(S-1) |Λ| / b₂ > min(a/2, 1)`. -/
theorem linearForm_lower_bound [DecidableEq 𝕂] (K L R₁ R₂ S₁ S₂ b₁ b₂ : ℕ) (hb₂ : 0 < b₂) (α₁ α₂ :
    𝕂)
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (h1 : L ≤ ((range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card)
    (h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : 𝕂)).card)
    (w₀ : InfinitePlace 𝕂) (lam₁ lam₂ : ℂ) (hl₁ : exp lam₁ = w₀.embedding α₁)
    (hl₂ : exp lam₂ = w₀.embedding α₂) {X ρ : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ)
    (hXmax : (((R₁ + R₂ - 2) * b₂ + (S₁ + S₂ - 2) * b₁ : ℕ) : ℝ) ≤ X)
    (hparam : (2 * ((K * L).factorial *
          (∏ i : Fin K × Fin L, (ρ + i.1.val) ^ i.1.val / i.1.val.factorial *
            Real.exp (i.2.val * ‖lam₁‖ * ρ / b₂))) *
          (X / ρ) ^ ((K * L) * (K * L - 1) / 2)) ^ w₀.mult *
      (∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial)) ^
        (Module.finrank ℚ 𝕂 - w₀.mult) *
      (mulHeight₁ α₁ ^ ((L - 1) * (R₁ + R₂ - 2) * (K * L)) *
        mulHeight₁ α₂ ^ ((L - 1) * (S₁ + S₂ - 2) * (K * L))) < 1) :
    min ((X / ρ) ^ ((K * L) * (K * L - 1) / 2) / 2) 1 <
      ((K * L : ℕ) : ℝ) * ((L - 1 : ℕ) * (S₁ + S₂ - 2 : ℕ) * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂) := by
  set a := (X / ρ) ^ ((K * L) * (K * L - 1) / 2)
  set t := ((K * L : ℕ) : ℝ) * ((L - 1 : ℕ) * (S₁ + S₂ - 2 : ℕ) * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂)
  by_contra hcon
  push Not at hcon
  have ht1 : t ≤ 1 := hcon.trans (min_le_right _ _)
  have hta : 2 * t ≤ a := by have := hcon.trans (min_le_left _ _); linarith
  have hmain := main_inequality K L R₁ R₂ S₁ S₂ b₁ b₂ hb₂ α₁ α₂ hα₁ hα₂ h1 h2 w₀ lam₁ lam₂ hl₁ hl₂
    hX hXρ hXmax ht1
  set C₀ := (K * L).factorial * (∏ i : Fin K × Fin L, (ρ + i.1.val) ^ i.1.val /
    i.1.val.factorial * Real.exp (i.2.val * ‖lam₁‖ * ρ / b₂))
  set V := (∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial)) ^
        (Module.finrank ℚ 𝕂 - w₀.mult) *
      (mulHeight₁ α₁ ^ ((L - 1) * (R₁ + R₂ - 2) * (K * L)) *
        mulHeight₁ α₂ ^ ((L - 1) * (S₁ + S₂ - 2) * (K * L)))
  have hV : 0 ≤ V := by
    refine mul_nonneg (pow_nonneg (Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (pow_nonneg hX.le _) (Nat.cast_nonneg _))) _) ?_
    exact mul_nonneg (pow_nonneg (mulHeight₁_nonneg _) _) (pow_nonneg (mulHeight₁_nonneg _) _)
  have hρ : 0 < ρ := hX.trans_le hXρ
  have hC₀ : 0 ≤ C₀ := mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ ↦
    mul_nonneg (div_nonneg (pow_nonneg (by positivity) _) (Nat.cast_nonneg _)) (Real.exp_pos _).le)
  have ha : 0 ≤ a := pow_nonneg (div_nonneg hX.le hρ.le) _
  have ht0 : 0 ≤ t := by positivity
  have hU0 : 0 ≤ C₀ * (a + 2 * t) := mul_nonneg hC₀ (by linarith)
  have hle : C₀ * (a + 2 * t) ≤ 2 * C₀ * a := by nlinarith
  rw [mul_assoc] at hmain hparam
  have := calc (1 : ℝ) ≤ (C₀ * (a + 2 * t)) ^ w₀.mult * V := hmain
    _ ≤ (2 * C₀ * a) ^ w₀.mult * V := by gcongr
  linarith

end BakerLean.Laurent
