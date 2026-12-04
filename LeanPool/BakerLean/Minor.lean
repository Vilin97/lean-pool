/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import LeanPool.BakerLean.ZeroLemma

/-!
# A nonzero maximal minor

If the rows of an `m × n` matrix over a field are linearly independent, some `m × m` minor
(choice of `card m` distinct columns) has nonzero determinant. This turns the rank statement of
LMN Lemme 5 (`Laurent.rows_independent`) into the nonzero interpolation determinant of the method.
-/

@[expose] public section

namespace Matrix

variable {F : Type*} [Field F] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

omit [Fintype n] in
theorem exists_det_submatrix_ne_zero [Finite n] (A : Matrix m n F) (hA : LinearIndependent F A.row)
    :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  classical
  have := Fintype.ofFinite n
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' F A.col
  have : Fintype κ := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = Fintype.card m := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
      ← rank_eq_finrank_span_cols, hA.rank_matrix]
  let e : m ≃ κ := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hB : LinearIndependent F (A.submatrix id (a ∘ e)).col := hli.comp e e.injective
  rw [linearIndependent_cols_iff_isUnit, isUnit_iff_isUnit_det] at hB
  exact hB.ne_zero

end Matrix

namespace BakerLean.Laurent

open Finset

variable {F : Type*} [Field F] [DecidableEq F]

/-- Laurent's interpolation matrix: rows `(k, ℓ)`, columns `(r, s)`,
entry `binom(r b₂ + s b₁, k) · (α₁^r α₂^s)^ℓ`. -/
def laurentMatrix (K L R S b₁ b₂ : ℕ) (α₁ α₂ : F) : Matrix (Fin K × Fin L) (Fin R × Fin S) F :=
  fun i j ↦ ((j.1.val * b₂ + j.2.val * b₁).choose i.1.val : F) * (α₁ ^ j.1.val * α₂ ^ j.2.val) ^
      i.2.val

/-- **Lemme 5** in matrix form: the rows of `laurentMatrix` are linearly independent. -/
theorem laurentMatrix_rows_independent [CharZero F] (K L R₁ R₂ S₁ S₂ b₁ b₂ : ℕ) (hb₂ : 0 < b₂)
    (α₁ α₂ : F) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (h1 : L ≤ ((range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card)
    (h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : F)).card) :
    LinearIndependent F (laurentMatrix K L (R₁ + R₂ - 1) (S₁ + S₂ - 1) b₁ b₂ α₁ α₂).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set c : ℕ → ℕ → F := fun k ℓ ↦ if h : k < K ∧ ℓ < L then g (⟨k, h.1⟩, ⟨ℓ, h.2⟩) else 0 with hcdef
  have key := rows_independent K L R₁ R₂ S₁ S₂ b₁ b₂ hb₂ α₁ α₂ hα₁ hα₂ h1 h2 c (fun r hr s hs ↦ by
    have := congrFun hg (⟨r, hr⟩, ⟨s, hs⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, laurentMatrix,
      Pi.zero_apply, Fintype.sum_prod_type] at this
    rw [Finset.sum_comm] at this
    rw [← this, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ c k ℓ * _ * _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [hcdef, k.isLt, ℓ.isLt, mul_assoc])
  rintro ⟨k, ℓ⟩
  simpa [hcdef, k.isLt, ℓ.isLt] using key k k.isLt ℓ ℓ.isLt

/-- **Non-vanishing of an interpolation determinant**: under the hypotheses of Lemme 5, some choice
  of
`K L` distinct points `(r, s)` gives a nonzero `K L × K L` minor of Laurent's matrix. -/
theorem exists_laurent_minor_ne_zero [CharZero F] (K L R₁ R₂ S₁ S₂ b₁ b₂ : ℕ) (hb₂ : 0 < b₂)
    (α₁ α₂ : F) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (h1 : L ≤ ((range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card)
    (h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : F)).card) :
    ∃ f : Fin K × Fin L → Fin (R₁ + R₂ - 1) × Fin (S₁ + S₂ - 1), Function.Injective f ∧
      ((laurentMatrix K L (R₁ + R₂ - 1) (S₁ + S₂ - 1) b₁ b₂ α₁ α₂).submatrix id f).det ≠ 0 :=
  Matrix.exists_det_submatrix_ne_zero _
    (laurentMatrix_rows_independent K L R₁ R₂ S₁ S₂ b₁ b₂ hb₂ α₁ α₂ hα₁ hα₂ h1 h2)

end BakerLean.Laurent
