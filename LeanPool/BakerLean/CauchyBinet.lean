/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The Cauchy–Binet formula

For `A : Matrix (Fin k) n R` and `B : Matrix n (Fin k) R` over a commutative ring, with `n` a finite
linear order,
`det (A * B) = ∑ s, det (A.submatrix id e_s) * det (B.submatrix e_s id)`,
where `s` runs over the `k`-element subsets of `n` and `e_s : Fin k ↪o n` enumerates `s`
increasingly.

The proof is the direct one: expand by multilinearity over all functions `Fin k → n`
(`Matrix.det_mul_eq_sum_fun`), discard the non-injective ones, and group the injective ones by
image.
-/

@[expose] public section

open Finset Equiv

namespace Matrix

variable {R : Type*} [CommRing R]

section general
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Expansion of `det (A * B)` as a sum over all functions `m → n`. -/
theorem det_mul_eq_sum_fun (A : Matrix m n R) (B : Matrix n m R) :
    det (A * B) = ∑ f : m → n, det (A.submatrix id f) * ∏ i, B (f i) i := by
  have hprod : ∀ σ : Perm m, ∏ i, (A * B) (σ i) i =
      ∑ f : m → n, (∏ i, A (σ i) (f i)) * ∏ i, B (f i) i := fun σ => by
    simp only [mul_apply]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib
  rw [det_apply]
  simp_rw [hprod, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [det_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id, smul_mul_assoc]

omit [Fintype n] [DecidableEq n] in
/-- Columns repeat when `f` is not injective. -/
theorem det_submatrix_id_eq_zero_of_not_injective (A : Matrix m n R) {f : m → n}
    (hf : ¬ Function.Injective f) : det (A.submatrix id f) = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    simp only [Function.Injective, not_forall] at hf
    obtain ⟨i, j, h, h'⟩ := hf
    exact ⟨i, j, h, h'⟩
  exact det_zero_of_column_eq hne fun k => by simp [hij]

end general

variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n] {k : ℕ}

/-- The increasing enumeration of a `k`-element subset. -/
abbrev subsetEmb (s : {s : Finset n // s.card = k}) : Fin k ↪o n := s.1.orderEmbOfFin s.2

/-- `(s, σ) ↦ e_s ∘ σ` is a bijection onto the injective functions `Fin k → n`. -/
noncomputable def injOfSigma :
    (Σ _ : {s : Finset n // s.card = k}, Perm (Fin k)) → {f : Fin k → n // Function.Injective f} :=
  fun p => ⟨subsetEmb p.1 ∘ p.2, (subsetEmb p.1).injective.comp p.2.injective⟩

omit [Fintype n] [DecidableEq n] in
theorem injOfSigma_bijective : Function.Bijective (injOfSigma (n := n) (k := k)) := by
  classical
  constructor
  · rintro ⟨s, σ⟩ ⟨t, τ⟩ h
    have hf : subsetEmb s ∘ σ = subsetEmb t ∘ τ := congrArg Subtype.val h
    have hst : s = t := by
      apply Subtype.ext
      have h1 : Set.range (subsetEmb s ∘ σ) = Set.range (subsetEmb t ∘ τ) := by rw [hf]
      rw [Set.range_comp, Set.range_comp, σ.range_eq_univ, τ.range_eq_univ, Set.image_univ,
        Set.image_univ, range_orderEmbOfFin, range_orderEmbOfFin] at h1
      exact_mod_cast h1
    subst hst
    have : σ = τ := by
      ext i
      have := congrFun hf i
      simp only [Function.comp] at this
      exact congrArg Fin.val ((subsetEmb s).injective this)
    subst this
    rfl
  · rintro ⟨f, hf⟩
    set s : Finset n := univ.image f
    have hs : s.card = k := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    have hmem : ∀ i, f i ∈ s := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
    let g : Fin k → Fin k := fun i => (s.orderIsoOfFin hs).symm ⟨f i, hmem i⟩
    have hg : Function.Injective g := by
      intro i j hij
      have := congrArg (fun x => ((s.orderIsoOfFin hs x : s) : n)) hij
      simp only [g, OrderIso.apply_symm_apply] at this
      exact hf this
    let σ : Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
    refine ⟨⟨⟨s, hs⟩, σ⟩, Subtype.ext ?_⟩
    funext i
    change (s.orderEmbOfFin hs) (g i) = f i
    rw [← coe_orderIsoOfFin_apply]
    simp [g]

omit [DecidableEq n] in
/-- **Cauchy–Binet formula.** -/
theorem det_mul_eq_sum_subsets (A : Matrix (Fin k) n R) (B : Matrix n (Fin k) R) :
    det (A * B) = ∑ s : {s : Finset n // s.card = k},
      det (A.submatrix id (subsetEmb s)) * det (B.submatrix (subsetEmb s) id) := by
  classical
  classical
  rw [det_mul_eq_sum_fun]
  -- drop the non-injective functions
  rw [← Finset.sum_filter_of_ne (p := Function.Injective) (fun f _ hf => by
    by_contra h; exact hf (by rw [det_submatrix_id_eq_zero_of_not_injective A h, zero_mul]))]
  rw [Finset.sum_subtype (p := Function.Injective) _ (fun f => by simp)]
  -- reindex by (s, σ)
  rw [← (Fintype.sum_bijective _ injOfSigma_bijective _ _ (fun _ => rfl) :
      ∑ p, (fun f : {f : Fin k → n // Function.Injective f} =>
        det (A.submatrix id f.1) * ∏ i, B (f.1 i) i) (injOfSigma p) = _)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [injOfSigma]
  have hA : ∀ σ : Perm (Fin k), det (A.submatrix id (subsetEmb s ∘ σ)) =
      Perm.sign σ * det (A.submatrix id (subsetEmb s)) := fun σ => by
    rw [← det_permute' σ]; rfl
  simp_rw [hA]
  rw [det_apply (B.submatrix _ id), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id, Function.comp, Units.smul_def, zsmul_eq_mul]
  ring

end Matrix
