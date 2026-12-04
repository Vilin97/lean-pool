/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.NumberTheory.Height.MvPolynomial
public import Mathlib.Algebra.FiniteSupport.Basic
public import LeanPool.BakerLean.Hadamard

/-!
# Liouville's inequality for interpolation determinants

The arithmetic ("Liouville") side of the interpolation-determinant method
(Laurent–Mignotte–Nesterenko 1995, Lemme 6, trivial-combinatorics version).

* `Laurent.one_le_of_place_bounds`: the product formula turned into a lower bound. If `β ≠ 0` and
  `v β ≤ G_v` at every finite place, `w β ≤ C · G_w` at every infinite place `w ≠ w₀`, where
  `G_v = max(v γ₁, 1)^a · max(v γ₂, 1)^b`, then `1 ≤ w₀(β)^{m₀} · C^{D - m₀} · H(γ₁)^a · H(γ₂)^b`.
* `Matrix.norm_det_le_of_le_mul`: Hadamard with column weights.
* `Laurent.place_det_le_of_isNonarchimedean`: ultrametric determinant bound.
* `Laurent.one_le_det_liouville`: for `A i j = z i j · γ₁^{e₁ i j} · γ₂^{e₂ i j}` with `z i j ∈ ℤ`,
  `e₁ i j ≤ E₁ j`, `e₂ i j ≤ E₂ j` and `det A ≠ 0`,
  `1 ≤ w₀(det A)^{m₀} · Hz^{D - m₀} · H(γ₁)^{∑ E₁} · H(γ₂)^{∑ E₂}`, where `Hz = ∏ᵢ (∑ⱼ zᵢⱼ²)^{1/2}`.

Here `H = Height.mulHeight₁` is the (non-normalised) multiplicative height relative to `K`, so
`log H(γ) = D · h(γ)` with `h` the absolute logarithmic Weil height and `D = [K : ℚ]`.
-/

@[expose] public section

open NumberField Height Finset

namespace BakerLean.Laurent

variable {K : Type*} [Field K] [NumberField K]

/-- `v ↦ max (v x) 1` has finite multiplicative support on the finite places. -/
lemma hasFiniteMulSupport_max_finitePlace (x : K) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v x) 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun v hv ↦ ?_
  simp only [Function.mem_mulSupport] at hv ⊢
  intro h
  exact hv (by rw [h, max_self])

omit [Field K] [NumberField K] in
/-- The "gauge" `max(v γ₁, 1)^a · max(v γ₂, 1)^b`. -/
noncomputable def gauge {F : Type*} [FunLike F K ℝ] (v : F) (γ₁ γ₂ : K) (a b : ℕ) : ℝ :=
  max (v γ₁) 1 ^ a * max (v γ₂) 1 ^ b

omit [Field K] [NumberField K] in
lemma one_le_gauge {F : Type*} [FunLike F K ℝ] (v : F) (γ₁ γ₂ : K) (a b : ℕ) :
    1 ≤ gauge v γ₁ γ₂ a b :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_right _ _))
    (one_le_pow₀ (le_max_right _ _))

/-- The product of all gauges is a product of powers of heights. -/
lemma prod_gauge_eq (γ₁ γ₂ : K) (a b : ℕ) :
    (∏ w : InfinitePlace K, gauge w γ₁ γ₂ a b ^ w.mult) * ∏ᶠ v : FinitePlace K, gauge v γ₁ γ₂ a b =
      mulHeight₁ γ₁ ^ a * mulHeight₁ γ₂ ^ b := by
  have h1 := hasFiniteMulSupport_max_finitePlace γ₁
  have h2 := hasFiniteMulSupport_max_finitePlace γ₂
  simp only [gauge, NumberField.mulHeight₁_eq, mul_pow, Finset.prod_mul_distrib,
    finprod_pow h1, finprod_pow h2, ← pow_mul]
  have h1' : Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v γ₁) 1 ^ a :=
      Function.HasFiniteMulSupport.pow h1 a
  have h2' : Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v γ₂) 1 ^ b :=
      Function.HasFiniteMulSupport.pow h2 b
  rw [finprod_mul_distrib h1' h2']
  simp only [pow_mul', Finset.prod_pow]
  ring

/-- **Product formula ⇒ Liouville.** -/
theorem one_le_of_place_bounds {β : K} (hβ : β ≠ 0) (w₀ : InfinitePlace K) {C : ℝ} (hC : 0 ≤ C)
    (γ₁ γ₂ : K) (a b : ℕ)
    (hfin : ∀ v : FinitePlace K, v β ≤ gauge v γ₁ γ₂ a b)
    (harch : ∀ w : InfinitePlace K, w ≠ w₀ → w β ≤ C * gauge w γ₁ γ₂ a b) :
    1 ≤ w₀ β ^ w₀.mult * C ^ (Module.finrank ℚ K - w₀.mult) *
      (mulHeight₁ γ₁ ^ a * mulHeight₁ γ₂ ^ b) := by
  classical
  have hpf := prod_abs_eq_one hβ
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀)] at hpf
  have hD : ∑ w ∈ univ.erase w₀, w.mult = Module.finrank ℚ K - w₀.mult := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ w₀),
      Nat.add_sub_cancel_left]
  -- bound the finite part
  have hF : ∏ᶠ v : FinitePlace K, v β ≤ ∏ᶠ v : FinitePlace K, gauge v γ₁ γ₂ a b :=
    finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hβ) (fun v ↦ by positivity)
      ((Function.HasFiniteMulSupport.pow (hasFiniteMulSupport_max_finitePlace γ₁) a).mul
        (Function.HasFiniteMulSupport.pow (hasFiniteMulSupport_max_finitePlace γ₂) b)) hfin
  -- bound the infinite part
  have hA : ∏ w ∈ univ.erase w₀, w β ^ w.mult ≤
      C ^ (Module.finrank ℚ K - w₀.mult) * ∏ w ∈ univ.erase w₀, gauge w γ₁ γ₂ a b ^ w.mult := by
    rw [← hD, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    gcongr with w hw
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (harch w (Finset.ne_of_mem_erase hw)) _
  have hG : ∏ w ∈ univ.erase w₀, gauge w γ₁ γ₂ a b ^ w.mult ≤
      ∏ w : InfinitePlace K, gauge w γ₁ γ₂ a b ^ w.mult := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀)]
    exact le_mul_of_one_le_left
      (Finset.prod_nonneg fun w _ ↦ pow_nonneg (zero_le_one.trans (one_le_gauge ..)) _)
      (one_le_pow₀ (one_le_gauge ..))
  have hFnn : 0 ≤ ∏ᶠ v : FinitePlace K, v β := finprod_nonneg fun v ↦ by positivity
  calc (1 : ℝ) = w₀ β ^ w₀.mult * ((∏ w ∈ univ.erase w₀, w β ^ w.mult) *
        ∏ᶠ v : FinitePlace K, v β) := by rw [← hpf]; ring
    _ ≤ w₀ β ^ w₀.mult * ((C ^ (Module.finrank ℚ K - w₀.mult) *
        ∏ w : InfinitePlace K, gauge w γ₁ γ₂ a b ^ w.mult) *
        ∏ᶠ v : FinitePlace K, gauge v γ₁ γ₂ a b) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul (hA.trans (by gcongr)) hF hFnn ?_) (by
          positivity)
      exact mul_nonneg (by positivity)
        (Finset.prod_nonneg fun w _ ↦ pow_nonneg (zero_le_one.trans (one_le_gauge ..)) _)
    _ = _ := by rw [← prod_gauge_eq γ₁ γ₂ a b]; ring

end BakerLean.Laurent

namespace BakerLean.Laurent

variable {K : Type*} [Field K] [NumberField K]

/-- Ultrametric determinant bound: if `v (A i j) ≤ c j` for all `i, j`,
then `v (det A) ≤ ∏ j, c j`. -/
theorem abv_det_le_of_isNonarchimedean {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (A : Matrix ι ι F) (c : ι → ℝ)
    (hA : ∀ i j, v (A i j) ≤ c j) : v A.det ≤ ∏ j, c j := by
  have hc : ∀ j, 0 ≤ c j := fun j ↦ (v.nonneg _).trans (hA j j)
  rw [Matrix.det_apply']
  refine (hv.apply_sum_univ_le).trans (ciSup_le fun σ ↦ ?_)
  rw [map_mul, map_prod]
  calc v (((Equiv.Perm.sign σ : ℤ) : F)) * ∏ i, v (A (σ i) i) ≤ 1 * ∏ j, c j := by
        refine mul_le_mul (IsNonarchimedean.apply_intCast_le_one (by simp) (by simp) (fun _ ↦ by
            simp) hv) ?_ (Finset.prod_nonneg fun i _ ↦ v.nonneg _)
          zero_le_one
        exact Finset.prod_le_prod₀ (fun i _ ↦ v.nonneg _) fun i _ ↦ hA (σ i) i
    _ = ∏ j, c j := one_mul _

omit [Field K] [NumberField K] in
lemma pow_le_max_pow {F : Type*} [FunLike F K ℝ] (v : F) (hv : ∀ x, 0 ≤ v x) (x : K) {e E : ℕ}
    (h : e ≤ E) : v x ^ e ≤ max (v x) 1 ^ E :=
  (pow_le_pow_left₀ (hv x) (le_max_left _ _) e).trans (pow_le_pow_right₀ (le_max_right _ _) h)

omit [Field K] [NumberField K] in
lemma prod_gauge {F : Type*} [FunLike F K ℝ] {ι : Type*} [Fintype ι] (v : F) (γ₁ γ₂ : K)
    (E₁ E₂ : ι → ℕ) : ∏ j, gauge v γ₁ γ₂ (E₁ j) (E₂ j) = gauge v γ₁ γ₂ (∑ j, E₁ j) (∑ j, E₂ j) := by
  simp [gauge, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- **Liouville's inequality for a determinant** whose entries are integers times monomials in
`γ₁, γ₂`: `1 ≤ w₀(det A)^{m₀} · Hz^{D - m₀} · H(γ₁)^{∑ E₁} · H(γ₂)^{∑ E₂}` where
`Hz = ∏ᵢ √(∑ⱼ zᵢⱼ²)` and `D = [K : ℚ]`. -/
theorem one_le_det_liouville {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K)
    (z : ι → ι → ℤ) (γ₁ γ₂ : K) (e₁ e₂ : ι → ι → ℕ) (E₁ E₂ : ι → ℕ)
    (hA : ∀ i j, A i j = (z i j : K) * γ₁ ^ e₁ i j * γ₂ ^ e₂ i j)
    (he₁ : ∀ i j, e₁ i j ≤ E₁ j) (he₂ : ∀ i j, e₂ i j ≤ E₂ j) (hdet : A.det ≠ 0)
    (w₀ : InfinitePlace K) :
    1 ≤ w₀ A.det ^ w₀.mult *
      (∏ i, Real.sqrt (∑ j, ((z i j : ℝ)) ^ 2)) ^ (Module.finrank ℚ K - w₀.mult) *
      (mulHeight₁ γ₁ ^ (∑ j, E₁ j) * mulHeight₁ γ₂ ^ (∑ j, E₂ j)) := by
  refine one_le_of_place_bounds hdet w₀ (Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg _) γ₁ γ₂ _ _
    (fun v ↦ ?_) (fun w _ ↦ ?_)
  · rw [← prod_gauge]
    have hv : IsNonarchimedean v.val := fun x y ↦ FinitePlace.add_le v x y
    refine abv_det_le_of_isNonarchimedean v.val hv A _ fun i j ↦ ?_
    rw [hA, map_mul, map_mul, map_pow, map_pow]
    calc v.val (z i j) * v.val γ₁ ^ e₁ i j * v.val γ₂ ^ e₂ i j
        ≤ 1 * max (v γ₁) 1 ^ E₁ j * max (v γ₂) 1 ^ E₂ j := by
          gcongr
          · exact IsNonarchimedean.apply_intCast_le_one (by simp) (by simp) (fun _ ↦ by simp) hv
          · exact pow_le_max_pow v (fun x ↦ (v.val.nonneg x)) γ₁ (he₁ i j)
          · exact pow_le_max_pow v (fun x ↦ (v.val.nonneg x)) γ₂ (he₂ i j)
      _ = gauge v γ₁ γ₂ (E₁ j) (E₂ j) := by simp [gauge]
  · rw [← prod_gauge, ← InfinitePlace.norm_embedding_eq, RingHom.map_det]
    refine (Matrix.norm_det_le_of_le_mul (𝕜 := ℂ) _ (fun i j ↦ |(z i j : ℝ)|)
      (fun j ↦ gauge w γ₁ γ₂ (E₁ j) (E₂ j))
      (fun j ↦ zero_lt_one.trans_le (one_le_gauge w γ₁ γ₂ _ _)) fun i j ↦ ?_).trans_eq ?_
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, hA, map_mul, map_pow, map_intCast,
        norm_mul, norm_pow, Complex.norm_intCast, InfinitePlace.norm_embedding_eq, gauge, mul_assoc]
      gcongr
      · exact pow_le_max_pow w (fun x ↦ w.val.nonneg x) γ₁ (he₁ i j)
      · exact pow_le_max_pow w (fun x ↦ w.val.nonneg x) γ₂ (he₂ i j)
    all_goals simp [sq_abs]

end BakerLean.Laurent
