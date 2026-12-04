/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import LeanPool.BakerLean.Liouville
public import LeanPool.BakerLean.Minor
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Arithmetic lower bound for Laurent's interpolation determinant

LMN 1995 Lemme 6 (trivial-combinatorics version): a nonzero `KL × KL` minor `Δ` of
`laurentMatrix` over a number field `𝕂` of degree `D` satisfies
`1 ≤ w₀(Δ)^{m₀} · Hz^{D - m₀} · H(α₁)^{(L-1) ∑ r_j} · H(α₂)^{(L-1) ∑ s_j}`,
where `Hz = ∏_{(k,ℓ)} √(∑_j binom(r_j b₂ + s_j b₁, k)²)`.
-/

@[expose] public section

open NumberField Height

namespace BakerLean.Laurent

variable {𝕂 : Type*} [Field 𝕂] [NumberField 𝕂]

theorem one_le_laurent_minor {K L R S : ℕ} (b₁ b₂ : ℕ) (α₁ α₂ : 𝕂)
    (f : Fin K × Fin L → Fin R × Fin S)
    (hΔ : ((laurentMatrix K L R S b₁ b₂ α₁ α₂).submatrix id f).det ≠ 0) (w₀ : InfinitePlace 𝕂) :
    1 ≤ w₀ ((laurentMatrix K L R S b₁ b₂ α₁ α₂).submatrix id f).det ^ w₀.mult *
      (∏ i : Fin K × Fin L, Real.sqrt (∑ j, (((f j).1.val * b₂ + (f j).2.val * b₁).choose i.1.val :
          ℝ) ^ 2)) ^
        (Module.finrank ℚ 𝕂 - w₀.mult) *
      (mulHeight₁ α₁ ^ (∑ j : Fin K × Fin L, (L - 1) * (f j).1.val) *
        mulHeight₁ α₂ ^ (∑ j : Fin K × Fin L, (L - 1) * (f j).2.val)) := by
  have := one_le_det_liouville ((laurentMatrix K L R S b₁ b₂ α₁ α₂).submatrix id f)
    (fun i j ↦ (((f j).1.val * b₂ + (f j).2.val * b₁).choose i.1.val : ℤ)) α₁ α₂
    (fun i j ↦ i.2.val * (f j).1.val) (fun i j ↦ i.2.val * (f j).2.val)
    (fun j ↦ (L - 1) * (f j).1.val) (fun j ↦ (L - 1) * (f j).2.val)
    (fun i j ↦ by
      simp only [Matrix.submatrix_apply, id, laurentMatrix, mul_pow, ← pow_mul]
      push_cast; ring_nf)
    (fun i j ↦ Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt i.2.isLt))
    (fun i j ↦ Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt i.2.isLt)) hΔ w₀
  simpa using this

/-- Row-norm bound for binomial rows: if all `n j ≤ X`, then
`√(∑_j binom(n_j, k)²) ≤ √ν · X^k / k!` with `ν` the number of columns. -/
lemma sqrt_sum_choose_sq_le {ι : Type*} [Fintype ι] (n : ι → ℕ) (k : ℕ) {X : ℝ}
    (hX : 0 ≤ X) (hn : ∀ j, (n j : ℝ) ≤ X) :
    Real.sqrt (∑ j, ((n j).choose k : ℝ) ^ 2) ≤
      Real.sqrt (Fintype.card ι) * (X ^ k / k.factorial) := by
  have hc : ∀ j, ((n j).choose k : ℝ) ≤ X ^ k / k.factorial := fun j ↦
    (Nat.choose_le_pow_div k (n j)).trans (by gcongr; exact hn j)
  have h0 : 0 ≤ X ^ k / k.factorial := by positivity
  rw [show Real.sqrt (Fintype.card ι) * (X ^ k / k.factorial) =
      Real.sqrt (Fintype.card ι * (X ^ k / k.factorial) ^ 2) by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq h0]]
  apply Real.sqrt_le_sqrt
  calc ∑ j, ((n j).choose k : ℝ) ^ 2 ≤ ∑ _j : ι, (X ^ k / k.factorial) ^ 2 := by
        gcongr with j; exact hc j
    _ = _ := by simp

/-- `one_le_laurent_minor` with the binomial row norms bounded: if every column has
`r_j b₂ + s_j b₁ ≤ X`, then
`1 ≤ w₀(Δ)^{m₀} · (∏_{(k,ℓ)} √(KL) X^k / k!)^{D - m₀} · H(α₁)^{(L-1)∑r_j} · H(α₂)^{(L-1)∑s_j}`. -/
theorem one_le_laurent_minor' {K L R S : ℕ} (b₁ b₂ : ℕ) (α₁ α₂ : 𝕂)
    (f : Fin K × Fin L → Fin R × Fin S)
    (hΔ : ((laurentMatrix K L R S b₁ b₂ α₁ α₂).submatrix id f).det ≠ 0) (w₀ : InfinitePlace 𝕂)
    {X : ℝ} (hX : 0 ≤ X) (hx : ∀ j, (((f j).1.val * b₂ + (f j).2.val * b₁ : ℕ) : ℝ) ≤ X) :
    1 ≤ w₀ ((laurentMatrix K L R S b₁ b₂ α₁ α₂).submatrix id f).det ^ w₀.mult *
      (∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial)) ^
        (Module.finrank ℚ 𝕂 - w₀.mult) *
      (mulHeight₁ α₁ ^ (∑ j : Fin K × Fin L, (L - 1) * (f j).1.val) *
        mulHeight₁ α₂ ^ (∑ j : Fin K × Fin L, (L - 1) * (f j).2.val)) := by
  refine (one_le_laurent_minor b₁ b₂ α₁ α₂ f hΔ w₀).trans ?_
  gcongr with i
  · have := sqrt_sum_choose_sq_le (fun j : Fin K × Fin L ↦ (f j).1.val * b₂ + (f j).2.val * b₁)
      i.1.val hX hx
    simpa [Fintype.card_prod, Fintype.card_fin] using this

end BakerLean.Laurent
