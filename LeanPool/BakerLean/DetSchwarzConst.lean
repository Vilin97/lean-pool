/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import LeanPool.BakerLean.DetSchwarz

/-!
# Schwarz lemma for interpolation determinants with some constant columns

If the columns `j ∉ T` of a `ν × ν` matrix are `φ_i (z ζ_j)` and the columns `j ∈ T` are constant,
the determinant still vanishes at `z = 0` to order `m (m - 1) / 2`, `m = #Tᶜ`
(`Laurent.analyticOrderAt_det_const_ge`). This is the key to Laurent's treatment of the small
perturbation `exp (ℓ s Λ / b₂)`: perturbed columns lose their vanishing, but only them.
-/

@[expose] public section

open Finset Matrix Filter Topology Metric

namespace BakerLean.Laurent

variable {ν : ℕ}

/-- Polynomial part with constant columns. -/
lemma order_det_poly_const (N : ℕ) (c : Fin ν → Fin N → ℂ) (ζ : Fin ν → ℂ) (T : Finset (Fin ν))
    (B : Fin ν → Fin ν → ℂ) :
    ((Tᶜ.card * (Tᶜ.card - 1) / 2 : ℕ) : ℕ∞) ≤ analyticOrderAt
      (fun z : ℂ => det (of fun i j =>
        if j ∈ T then B i j else ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ))) 0 := by
  classical
  set C := Tᶜ.card * (Tᶜ.card - 1) / 2
  let g : Fin N ⊕ Fin ν → ℕ := Sum.elim (fun k => (k : ℕ)) (fun _ => 0)
  let U : ℂ → Matrix (Fin ν) (Fin N ⊕ Fin ν) ℂ := fun z =>
    of fun i κ => Sum.elim (fun k => c i k * z ^ (k : ℕ)) (fun j' => B i j') κ
  let W : Matrix (Fin N ⊕ Fin ν) (Fin ν) ℂ := of fun κ j =>
    Sum.elim (fun k : Fin N => if j ∈ T then (0 : ℂ) else ζ j ^ (k : ℕ))
      (fun j' => if j' = j ∧ j ∈ T then 1 else 0) κ
  have hfac : ∀ z : ℂ, (of fun i j =>
      if j ∈ T then B i j else ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ)) = U z * W := by
    intro z; ext i j
    simp only [of_apply, mul_apply, Fintype.sum_sum_type, U, W, Sum.elim_inl, Sum.elim_inr]
    by_cases hj : j ∈ T
    · simp [hj]
    · simp only [hj, ite_false, and_false, mul_zero, sum_const_zero, add_zero]
      exact sum_congr rfl fun k _ => by rw [mul_pow]; ring
  have hU : ∀ z (f : Fin ν → Fin N ⊕ Fin ν),
      (U z).submatrix id f = of fun i j => z ^ g (f j) * (U 1).submatrix id f i j := by
    intro z f; ext i j
    simp only [submatrix_apply, id, of_apply, U, g]
    cases f j <;> simp [mul_comm]
  have hkey : ∀ f : Fin ν → Fin N ⊕ Fin ν,
      det ((U 1).submatrix id f) * ∏ j, W (f j) j ≠ 0 → C ≤ ∑ j, g (f j) := by
    intro f hf
    have hinj : Function.Injective f := by
      by_contra h
      exact hf (by rw [det_submatrix_id_eq_zero_of_not_injective _ h, zero_mul])
    have hW : ∀ j, W (f j) j ≠ 0 := fun j h =>
      hf (by rw [prod_eq_zero (f := fun j => W (f j) j) (mem_univ j) h, mul_zero])
    have hl : ∀ j ∉ T, ∃ k, f j = Sum.inl k := by
      intro j hj
      rcases hfj : f j with k | j'
      · exact ⟨k, rfl⟩
      · exfalso; have := hW j; rw [hfj] at this; simp [W, hj] at this
    have hginj : Set.InjOn (fun j => g (f j)) (Tᶜ : Finset (Fin ν)) := by
      intro j₁ h₁ j₂ h₂ h
      obtain ⟨k₁, hk₁⟩ := hl j₁ (by simpa using h₁)
      obtain ⟨k₂, hk₂⟩ := hl j₂ (by simpa using h₂)
      simp only [hk₁, hk₂, g, Sum.elim_inl] at h
      exact hinj (by rw [hk₁, hk₂, Fin.ext h])
    have := card_mul_pred_le_two_mul_sum (Tᶜ.image fun j => g (f j))
    rw [card_image_of_injOn hginj, sum_image hginj] at this
    have hle : ∑ j ∈ Tᶜ, g (f j) ≤ ∑ j, g (f j) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    omega
  have hexp : ∀ z : ℂ, det (of fun i j =>
      if j ∈ T then B i j else ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ)) =
      ∑ f : Fin ν → Fin N ⊕ Fin ν, z ^ (∑ j, g (f j)) *
        (det ((U 1).submatrix id f) * ∏ j, W (f j) j) := by
    intro z
    rw [hfac, det_mul_eq_sum_fun]
    refine sum_congr rfl fun f _ => ?_
    rw [hU, det_mul_row, prod_pow_eq_pow_sum, mul_assoc]
  rw [show (fun z : ℂ => det (of fun i j =>
      if j ∈ T then B i j else ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ))) = _ from funext hexp]
  refine order_sum_ge _ _ (fun f => by fun_prop) fun f _ => ?_
  by_cases hf : det ((U 1).submatrix id f) * ∏ j, W (f j) j = 0
  · simp only [hf, mul_zero]
    rw [analyticOrderAt_eq_top.mpr (Eventually.of_forall fun _ => rfl)]; exact le_top
  · have hC := hkey f hf
    rw [natCast_le_analyticOrderAt (by fun_prop)]
    exact ⟨fun z => z ^ (∑ j, g (f j) - C) * (det ((U 1).submatrix id f) * ∏ j, W (f j) j),
      by fun_prop, Eventually.of_forall fun z => by
        simp only [sub_zero, smul_eq_mul]
        conv_rhs => rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hC]⟩

/-- **Order of vanishing with constant columns.** -/
theorem analyticOrderAt_det_const_ge (φ : Fin ν → ℂ → ℂ) (hφ : ∀ i, Differentiable ℂ (φ i))
    (ζ : Fin ν → ℂ) (T : Finset (Fin ν)) (B : Fin ν → Fin ν → ℂ) :
    ((Tᶜ.card * (Tᶜ.card - 1) / 2 : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z : ℂ => det (of fun i j => if j ∈ T then B i j else φ i (z * ζ j))) 0 :=
          by
  classical
  set N := Tᶜ.card * (Tᶜ.card - 1) / 2
  have hφa : ∀ i w, AnalyticAt ℂ (φ i) w := fun i w => (hφ i).analyticAt w
  choose F hF hFeq using fun i => (hφa i 0).exists_eq_sum_add_pow_mul N
  set c : Fin ν → Fin N → ℂ := fun i k => iteratedDeriv k (φ i) 0 / (k : ℕ).factorial
  set P : Fin ν → Fin ν → ℂ → ℂ := fun i j z =>
    if j ∈ T then B i j else ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ)
  set E : Fin ν → Fin ν → ℂ → ℂ := fun i j z =>
    if j ∈ T then 0 else (z * ζ j) ^ N * F i (z * ζ j)
  have hsplit : ∀ i j z, (if j ∈ T then B i j else φ i (z * ζ j)) = P i j z + E i j z := by
    intro i j z
    by_cases hj : j ∈ T
    · simp [P, E, hj]
    simp only [P, E, hj, ite_false]
    rw [hFeq i (z * ζ j)]
    simp only [c, smul_eq_mul]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun k => (z * ζ j) ^ k / (k.factorial : ℂ) *
      iteratedDeriv k (φ i) 0) N]
    exact sum_congr rfl fun k _ => by ring
  have hPa : ∀ i j, AnalyticAt ℂ (P i j) 0 := fun i j => by
    simp only [P]
    split_ifs
    · exact analyticAt_const
    · exact Finset.analyticAt_fun_sum _ fun k _ => by fun_prop
  have hFa : ∀ i j, AnalyticAt ℂ (fun z => F i (z * ζ j)) 0 := fun i j => by
    exact AnalyticAt.comp_of_eq (hF i) (by fun_prop) (by simp)
  have hEa : ∀ i j, AnalyticAt ℂ (E i j) 0 := fun i j => by
    simp only [E]
    split_ifs
    · exact analyticAt_const
    · exact (by fun_prop : AnalyticAt ℂ (fun z => (z * ζ j) ^ N) 0).mul (hFa i j)
  have hEo : ∀ i j, (N : ℕ∞) ≤ analyticOrderAt (E i j) 0 := fun i j => by
    by_cases hj : j ∈ T
    · have : E i j = fun _ => 0 := funext fun z => by simp [E, hj]
      rw [this, analyticOrderAt_eq_top.mpr (Eventually.of_forall fun _ => rfl)]; exact le_top
    rw [natCast_le_analyticOrderAt (hEa i j)]
    refine ⟨fun z => ζ j ^ N * F i (z * ζ j), analyticAt_const.mul (hFa i j),
      Eventually.of_forall fun z => ?_⟩
    simp only [E, hj, ite_false, sub_zero, smul_eq_mul, mul_pow]; ring
  have hΔ : (fun z : ℂ => det (of fun i j => if j ∈ T then B i j else φ i (z * ζ j))) =
      (fun z => det (of fun i j => P i j z)) +
      (fun z => ∑ σ : Equiv.Perm (Fin ν), (Equiv.Perm.sign σ : ℂ) *
        (∏ i, (P (σ i) i z + E (σ i) i z) - ∏ i, P (σ i) i z)) := by
    funext z
    simp only [Pi.add_apply, det_apply, of_apply, hsplit, Units.smul_def, zsmul_eq_mul]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun σ _ => by ring
  rw [hΔ]
  refine le_trans (le_min ?_ ?_) le_analyticOrderAt_add
  · exact order_det_poly_const N c ζ T B
  · refine order_sum_ge _ _ (fun σ => ?_) fun σ _ => ?_
    · exact analyticAt_const.mul
        ((Finset.analyticAt_fun_prod _ fun i _ => (hPa _ _).add (hEa _ _)).sub
          (Finset.analyticAt_fun_prod _ fun i _ => hPa _ _))
    · have h := order_prod_add_sub univ (fun i => P (σ i) i) (fun i => E (σ i) i)
        (fun i => hPa _ _) (fun i => hEa _ _) (fun i => hEo _ _)
      exact h.trans (order_le_const_mul _
        ((Finset.analyticAt_fun_prod _ fun i _ => (hPa _ _).add (hEa _ _)).sub
          (Finset.analyticAt_fun_prod _ fun i _ => hPa _ _)))

/-- `|det A| ≤ ν! ∏ M_i ∏ w_j` when `|A i j| ≤ M_i w_j`. -/
theorem norm_det_le_factorial_mul_prod_mul (A : Matrix (Fin ν) (Fin ν) ℂ) (M w : Fin ν → ℝ)
    (hA : ∀ i j, ‖A i j‖ ≤ M i * w j) :
    ‖det A‖ ≤ ν.factorial * ((∏ i, M i) * ∏ j, w j) := by
  rw [det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin ν),
      ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ (∏ i, M i) * ∏ j, w j := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod]
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul, ← Equiv.prod_comp σ M, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hA (σ i) i
  refine (sum_le_sum fun σ _ => hterm σ).trans ?_
  simp [Fintype.card_perm]

/-- **Schwarz bound with constant columns.** Columns `j ∉ T` are `φ_i (ζ_j)` with `|ζ_j| ≤ r` and
`|φ_i| ≤ M_i` on `|w| ≤ R`; columns `j ∈ T` are constants with `|B i j| ≤ M_i c_j`. Then
`|det| ≤ ν! ∏ M_i ∏_{j ∈ T} c_j (r/R)^{m(m-1)/2}`, `m = #Tᶜ`. -/
theorem norm_det_const_le (φ : Fin ν → ℂ → ℂ) (hφ : ∀ i, Differentiable ℂ (φ i)) (ζ : Fin ν → ℂ)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hζ : ∀ j, ‖ζ j‖ ≤ r) (M : Fin ν → ℝ)
    (hM : ∀ i (w : ℂ), ‖w‖ ≤ R → ‖φ i w‖ ≤ M i) (T : Finset (Fin ν)) (B : Fin ν → Fin ν → ℂ)
    (c : Fin ν → ℝ) (hB : ∀ i, ∀ j ∈ T, ‖B i j‖ ≤ M i * c j) :
    ‖det (of fun i j => if j ∈ T then B i j else φ i (ζ j))‖ ≤
      ν.factorial * ((∏ i, M i) * ∏ j ∈ T, c j) * (r / R) ^ (Tᶜ.card * (Tᶜ.card - 1) / 2) := by
  classical
  have hR : 0 < R := hr.trans_le hrR
  have hρ : 0 < R / r := div_pos hR hr
  have hΔ : Differentiable ℂ
      (fun z : ℂ => det (of fun i j => if j ∈ T then B i j else φ i (z * ζ j))) := by
    intro z
    have hfun : (fun z : ℂ => det (of fun i j => if j ∈ T then B i j else φ i (z * ζ j))) =
        fun z => ∑ σ : Equiv.Perm (Fin ν), Equiv.Perm.sign σ •
          ∏ i, (if i ∈ T then B (σ i) i else φ (σ i) (z * ζ i)) :=
      funext fun z => by rw [det_apply]; rfl
    rw [hfun]
    refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.const_smul ?_ _
    refine DifferentiableAt.fun_finsetProd fun i _ => ?_
    split_ifs
    · exact differentiableAt_const _
    · exact (hφ (σ i)).differentiableAt.comp z (by fun_prop)
  set w : Fin ν → ℝ := fun j => if j ∈ T then c j else 1
  have hM0 : ∀ i, 0 ≤ M i := fun i => (norm_nonneg _).trans (hM i 0 (by simpa using hR.le))
  have hbound : ∀ z : ℂ, ‖z‖ = R / r →
      ‖det (of fun i j => if j ∈ T then B i j else φ i (z * ζ j))‖ ≤
        ν.factorial * ((∏ i, M i) * ∏ j ∈ T, c j) := by
    intro z hz
    have hprod : ∏ j, w j = ∏ j ∈ T, c j := by
      simp only [w]; rw [prod_ite, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]
    rw [← hprod]
    refine norm_det_le_factorial_mul_prod_mul _ M w fun i j => ?_
    simp only [of_apply, w]
    split_ifs with hj
    · exact hB i j hj
    · rw [mul_one]
      refine hM i _ ?_
      rw [norm_mul, hz]
      calc R / r * ‖ζ j‖ ≤ R / r * r := mul_le_mul_of_nonneg_left (hζ j) hρ.le
        _ = R := div_mul_cancel₀ R hr.ne'
  have h1 : ‖(1 : ℂ)‖ ≤ R / r := by
    rw [norm_one, le_div_iff₀ hr, one_mul]; exact hrR
  have := norm_le_of_le_analyticOrderAt hΔ (analyticOrderAt_det_const_ge φ hφ ζ T B) hρ hbound h1
  simp only [one_mul, norm_one] at this
  calc _ ≤ _ := this
    _ = _ := by rw [one_div_div]; ring

/-- Column-wise multilinear expansion: 
`det (A + B) = ∑_T det (columns in T from B, others from A)`. -/
lemma det_add_eq_sum_cols (A B : Matrix (Fin ν) (Fin ν) ℂ) :
    det (A + B) = ∑ T : Finset (Fin ν), det (of fun i j => if j ∈ T then B i j else A i j) := by
  classical
  simp only [det_apply, Matrix.add_apply, of_apply]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← smul_sum]
  congr 1
  rw [show (∏ j, ((A (σ j) j + B (σ j) j : ℂ))) = ∏ j, (B (σ j) j + A (σ j) j) from
    prod_congr rfl fun j _ => add_comm _ _, prod_add, ← powerset_univ]
  refine sum_congr rfl fun T _ => ?_
  rw [prod_ite, filter_mem_eq_inter, univ_inter]
  congr 1
  refine prod_congr ?_ fun _ _ => rfl
  ext j; simp

/-- Exponent bookkeeping: `C(n+m, 2) ≤ m (n+m) + C(n, 2)`. -/
lemma choose_two_le (n m : ℕ) : (n + m) * (n + m - 1) / 2 ≤ m * (n + m) + n * (n - 1) / 2 := by
  have h : (n + m) * (n + m - 1) ≤ 2 * (m * (n + m)) + n * (n - 1) := by
    rcases n with _ | k
    · rcases m with _ | m
      · simp
      · simp only [zero_add, Nat.add_sub_cancel]; nlinarith
    · simp only [Nat.add_sub_cancel]
      rw [show k + 1 + m - 1 = k + m by omega]
      nlinarith
  calc (n + m) * (n + m - 1) / 2 ≤ (2 * (m * (n + m)) + n * (n - 1)) / 2 := Nat.div_le_div_right h
    _ = m * (n + m) + n * (n - 1) / 2 := by rw [Nat.mul_add_div (by norm_num)]

/-- **Refined perturbation bound** (Laurent's treatment of a small `Λ`). If `|E i j| ≤ δ ≤ 1/2` and
`2 δ ≤ (r/R)^ν`, then `|det (φ_i(ζ_j) e^{E_ij})| ≤ 2^ν ν! ∏ M_i (r/R)^{ν(ν-1)/2}`. -/
theorem norm_det_mul_exp_le_refined (φ : Fin ν → ℂ → ℂ) (hφ : ∀ i, Differentiable ℂ (φ i))
    (ζ : Fin ν → ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hζ : ∀ j, ‖ζ j‖ ≤ r) (M : Fin ν → ℝ)
    (hM : ∀ i (w : ℂ), ‖w‖ ≤ R → ‖φ i w‖ ≤ M i) (E : Matrix (Fin ν) (Fin ν) ℂ) {δ : ℝ}
    (hE : ∀ i j, ‖E i j‖ ≤ δ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ : 2 * δ ≤ (r / R) ^ ν) :
    ‖det (of fun i j => φ i (ζ j) * Complex.exp (E i j))‖ ≤
      2 ^ ν * (ν.factorial * (∏ i, M i) * (r / R) ^ (ν * (ν - 1) / 2)) := by
  classical
  have hR : 0 < R := hr.trans_le hrR
  have hq0 : 0 ≤ r / R := (div_pos hr hR).le
  have hq1 : r / R ≤ 1 := (div_le_one hR).mpr hrR
  have hM0 : ∀ i, 0 ≤ M i := fun i => (norm_nonneg _).trans (hM i 0 (by simpa using hR.le))
  set A : Matrix (Fin ν) (Fin ν) ℂ := of fun i j => φ i (ζ j)
  set B : Matrix (Fin ν) (Fin ν) ℂ := of fun i j => φ i (ζ j) * (Complex.exp (E i j) - 1)
  have hsum : (of fun i j => φ i (ζ j) * Complex.exp (E i j)) = A + B := by
    ext i j; simp [A, B]; ring
  rw [hsum, det_add_eq_sum_cols]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ T : Finset (Fin ν),
      ‖det (of fun i j => if j ∈ T then B i j else A i j)‖ ≤
        ν.factorial * (∏ i, M i) * (r / R) ^ (ν * (ν - 1) / 2) := by
    intro T
    have hB : ∀ i, ∀ j ∈ T, ‖B i j‖ ≤ M i * (2 * δ) := fun i j _ => by
      simp only [B, of_apply, norm_mul]
      refine mul_le_mul (hM i _ ((hζ j).trans hrR)) ?_ (norm_nonneg _) (hM0 i)
      exact (Complex.norm_exp_sub_one_le ((hE i j).trans hδ1)).trans (by linarith [hE i j])
    have h := norm_det_const_le φ hφ ζ hr hrR hζ M hM T B (fun _ => 2 * δ) hB
    simp only [prod_const] at h
    refine h.trans ?_
    rw [mul_assoc, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hM0 i)
    have hcard : Tᶜ.card + T.card = ν := by rw [add_comm, card_add_card_compl, Fintype.card_fin]
    calc (2 * δ) ^ T.card * (r / R) ^ (Tᶜ.card * (Tᶜ.card - 1) / 2)
        ≤ ((r / R) ^ ν) ^ T.card * (r / R) ^ (Tᶜ.card * (Tᶜ.card - 1) / 2) := by
          gcongr
      _ = (r / R) ^ (T.card * ν + Tᶜ.card * (Tᶜ.card - 1) / 2) := by rw [← pow_mul, ← pow_add,
          mul_comm]
      _ ≤ (r / R) ^ (ν * (ν - 1) / 2) := by
          refine pow_le_pow_of_le_one hq0 hq1 ?_
          have := choose_two_le Tᶜ.card T.card
          rw [hcard] at this
          exact this
  refine (sum_le_sum fun T _ => hterm T).trans ?_
  simp [Finset.card_univ]

end BakerLean.Laurent
