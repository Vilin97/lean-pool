/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hadamard's inequality for determinants

* `Matrix.norm_det_le_prod_norm_rows`: `‖det A‖ ≤ ∏ i, ‖A i‖₂` (Euclidean norm of the rows), over
any
  `RCLike` field.
* `Matrix.norm_det_le_of_entries`: if every entry has norm `≤ M`, then
  `‖det A‖ ≤ (√ν · M) ^ ν` with `ν = card ι`; this is the form `ν^{ν/2} M^ν` used in transcendence
  proofs.
-/

@[expose] public section

open Module

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι]

namespace OrthonormalBasis

theorem norm_det_eq' (b c : OrthonormalBasis ι 𝕜 E) (v : ι → E) :
    ‖b.toBasis.det v‖ = ‖c.toBasis.det v‖ := by
  rw [b.toBasis.det.eq_smul_basis_det c.toBasis, AlternatingMap.smul_apply, smul_eq_mul,
    norm_mul, c.coe_toBasis, b.det_to_matrix_orthonormalBasis c, one_mul]

private theorem norm_det_le_prod_norm_fin' {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E)
    (v : Fin n → E) : ‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := by
  have : FiniteDimensional 𝕜 E := Module.Finite.of_basis b.toBasis
  have h : finrank 𝕜 E = Fintype.card (Fin n) := finrank_eq_card_basis b.toBasis
  set e := InnerProductSpace.gramSchmidtOrthonormalBasis h v
  rw [b.norm_det_eq' e, InnerProductSpace.gramSchmidtOrthonormalBasis_det, norm_prod]
  gcongr with i
  simpa [e.norm_eq_one i] using norm_inner_le_norm (𝕜 := 𝕜) (e i) (v i)

/-- **Hadamard's inequality** for a coordinate determinant in an orthonormal basis. -/
theorem norm_det_le_prod_norm' (b : OrthonormalBasis ι 𝕜 E) (v : ι → E) :
    ‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := by
  set σ := Fintype.equivFin ι
  have := norm_det_le_prod_norm_fin' (b.reindex σ) (v ∘ σ.symm)
  rw [reindex_toBasis, Module.Basis.det_reindex] at this
  simpa [Function.comp_assoc, Equiv.prod_comp σ.symm fun i ↦ ‖v i‖] using this

end OrthonormalBasis

namespace Matrix

/-- **Hadamard's inequality.** -/
theorem norm_det_le_prod_norm_rows (A : Matrix ι ι 𝕜) :
    ‖A.det‖ ≤ ∏ i, ‖(WithLp.toLp 2 (A i) : EuclideanSpace 𝕜 ι)‖ := by
  have h := (EuclideanSpace.basisFun ι 𝕜).norm_det_le_prod_norm'
    (fun i => (WithLp.toLp 2 (A i) : EuclideanSpace 𝕜 ι))
  convert h using 2
  rw [Module.Basis.det_apply, ← det_transpose]
  congr 1

/-- Hadamard's inequality with a uniform bound on the entries: `‖det A‖ ≤ (√ν · M)^ν`. -/
theorem norm_det_le_of_entries (A : Matrix ι ι 𝕜) {M : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A.det‖ ≤ (Real.sqrt (Fintype.card ι) * M) ^ Fintype.card ι := by
  refine (norm_det_le_prod_norm_rows A).trans ?_
  calc ∏ i, ‖(WithLp.toLp 2 (A i) : EuclideanSpace 𝕜 ι)‖
      ≤ ∏ _i : ι, Real.sqrt (Fintype.card ι) * M := by
        gcongr with i
        have hM : 0 ≤ M := (norm_nonneg _).trans (hA i i)
        rw [EuclideanSpace.norm_eq, show Real.sqrt (Fintype.card ι) * M =
          Real.sqrt (Fintype.card ι * M ^ 2) by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM]]
        apply Real.sqrt_le_sqrt
        calc ∑ j, ‖(WithLp.toLp 2 (A i) : EuclideanSpace 𝕜 ι) j‖ ^ 2 ≤ ∑ _j : ι, M ^ 2 := by
              gcongr with j; exact hA i j
          _ = Fintype.card ι * M ^ 2 := by simp
    _ = (Real.sqrt (Fintype.card ι) * M) ^ Fintype.card ι := by simp

end Matrix

namespace Matrix

/-- Hadamard's inequality with column weights: if `‖A i j‖ ≤ a i j * c j` with `c j > 0`, then
`‖det A‖ ≤ (∏ i, √(∑ j, (a i j)²)) * ∏ j, c j`. -/
theorem norm_det_le_of_le_mul (A : Matrix ι ι 𝕜) (a : ι → ι → ℝ) (c : ι → ℝ)
    (hc : ∀ j, 0 < c j) (hA : ∀ i j, ‖A i j‖ ≤ a i j * c j) :
    ‖A.det‖ ≤ (∏ i, Real.sqrt (∑ j, a i j ^ 2)) * ∏ j, c j := by
  set B : Matrix ι ι 𝕜 := A * diagonal fun j ↦ ((c j : ℝ) : 𝕜)⁻¹ with hB
  have hdet : A.det = B.det * ∏ j, ((c j : ℝ) : 𝕜) := by
    have hne : ∀ j, ((c j : ℝ) : 𝕜) ≠ 0 := fun j ↦ RCLike.ofReal_ne_zero.mpr (hc j).ne'
    rw [hB, det_mul, det_diagonal, mul_assoc, ← Finset.prod_mul_distrib]
    simp only [inv_mul_cancel₀ (hne _), Finset.prod_const_one, mul_one]
  have hBe : ∀ i j, ‖B i j‖ ≤ a i j := fun i j ↦ by
    rw [hB, mul_diagonal, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hc j),
      ← div_eq_mul_inv, div_le_iff₀ (hc j)]
    exact hA i j
  rw [hdet, norm_mul, norm_prod]
  simp only [RCLike.norm_ofReal, abs_of_pos (hc _)]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ ↦ (hc j).le)
  refine (norm_det_le_prod_norm_rows B).trans ?_
  gcongr with i
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  gcongr with j
  exact hBe i j

end Matrix
