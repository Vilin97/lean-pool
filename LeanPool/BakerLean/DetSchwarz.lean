/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import LeanPool.BakerLean.CauchyBinet

/-!
# Schwarz lemma for interpolation determinants (disc version)

For entire functions `φ₁, …, φ_ν` with `|φ_i| ≤ M_i` on the closed disc of radius `R`, and points
`ζ_j` with `|ζ_j| ≤ r`,
`|det (φ_i (ζ_j))| ≤ ν! · ∏ M_i · (r / R) ^ (ν (ν - 1) / 2)`.

This is the classical lemma of the interpolation-determinant method (Laurent; see Waldschmidt,
*Diophantine approximation on linear algebraic groups*, Lemma 6.1-type). The key fact is that
`Δ(z) = det (φ_i (z ζ_j))` vanishes to order `ν (ν - 1) / 2` at `0`
(`Laurent.analyticOrderAt_det_ge`), proved by splitting each `φ_i` into a Taylor polynomial and a
remainder of high order; the polynomial part is handled by the expansion of `det (A * B)` over
functions (`Matrix.det_mul_eq_sum_fun`) and the fact that distinct natural numbers
`k₁, …, k_ν` have sum `≥ ν (ν - 1) / 2`.
-/

@[expose] public section

open Finset Matrix Filter Topology Metric

namespace BakerLean.Laurent

/-! ### Distinct natural numbers -/

lemma card_mul_pred_le_two_mul_sum (s : Finset ℕ) : s.card * (s.card - 1) ≤ 2 * ∑ x ∈ s, x := by
  refine Finset.induction_on_max s (by simp) ?_
  intro a s ha ih
  have has : a ∉ s := fun h => lt_irrefl a (ha a h)
  have hcard : s.card ≤ a := by
    have : s ⊆ range a := fun x hx => mem_range.mpr (ha x hx)
    simpa using card_le_card this
  rw [card_insert_of_notMem has, sum_insert has]
  rcases Nat.eq_zero_or_pos s.card with h | h
  · simp [h]
  · have : (s.card + 1) * (s.card + 1 - 1) = s.card * (s.card - 1) + 2 * s.card := by
      cases hc : s.card with
      | zero => omega
      | succ c => simp; ring
    omega

lemma two_mul_sum_ge_of_injective {ν N : ℕ} {f : Fin ν → Fin N} (hf : Function.Injective f) :
    ν * (ν - 1) ≤ 2 * ∑ i, (f i : ℕ) := by
  have hinj : Function.Injective (fun i => (f i : ℕ)) := fun i j h => hf (Fin.ext h)
  have := card_mul_pred_le_two_mul_sum (univ.image fun i => (f i : ℕ))
  rwa [card_image_of_injective _ hinj, card_univ, Fintype.card_fin,
    sum_image (fun i _ j _ h => hinj h)] at this

/-! ### Orders of products -/

lemma order_prod_add_sub {ι : Type*} (s : Finset ι) (P E : ι → ℂ → ℂ)
    (hP : ∀ i, AnalyticAt ℂ (P i) 0) (hE : ∀ i, AnalyticAt ℂ (E i) 0) {N : ℕ}
    (hN : ∀ i, (N : ℕ∞) ≤ analyticOrderAt (E i) 0) :
    (N : ℕ∞) ≤ analyticOrderAt (fun z => ∏ i ∈ s, (P i z + E i z) - ∏ i ∈ s, P i z) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, sub_self]; rw [analyticOrderAt_eq_top.mpr (Eventually.of_forall
      fun _ => rfl)]; exact le_top
  | insert a s has ih =>
    have hfun : (fun z => ∏ i ∈ insert a s, (P i z + E i z) - ∏ i ∈ insert a s, P i z) =
        (fun z => (P a z + E a z) * (∏ i ∈ s, (P i z + E i z) - ∏ i ∈ s, P i z)) +
          (fun z => E a z * ∏ i ∈ s, P i z) := by
      funext z; simp only [prod_insert has, Pi.add_apply]; ring
    rw [hfun]
    have hA1 : AnalyticAt ℂ (fun z => P a z + E a z) 0 := (hP a).add (hE a)
    have hA2 : AnalyticAt ℂ (fun z => ∏ i ∈ s, (P i z + E i z) - ∏ i ∈ s, P i z) 0 :=
      (Finset.analyticAt_fun_prod _ fun i _ => (hP i).add (hE i)).sub
        (Finset.analyticAt_fun_prod _ fun i _ => hP i)
    have hA3 : AnalyticAt ℂ (fun z => ∏ i ∈ s, P i z) 0 :=
      Finset.analyticAt_fun_prod _ fun i _ => hP i
    refine le_trans ?_ le_analyticOrderAt_add
    refine le_min ?_ ?_
    · rw [show (fun z => (P a z + E a z) * (∏ i ∈ s, (P i z + E i z) - ∏ i ∈ s, P i z)) =
        (fun z => P a z + E a z) * (fun z => ∏ i ∈ s, (P i z + E i z) - ∏ i ∈ s, P i z) from rfl,
        analyticOrderAt_mul hA1 hA2]
      exact le_add_left ih
    · rw [show (fun z => E a z * ∏ i ∈ s, P i z) = E a * (fun z => ∏ i ∈ s, P i z) from rfl,
        analyticOrderAt_mul (hE a) hA3]
      exact le_add_right (hN a)

lemma order_sum_ge {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (_hF : ∀ i, AnalyticAt ℂ (F i) 0)
    {N : ℕ∞} (hN : ∀ i ∈ s, N ≤ analyticOrderAt (F i) 0) :
    N ≤ analyticOrderAt (fun z => ∑ i ∈ s, F i z) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; rw [analyticOrderAt_eq_top.mpr (Eventually.of_forall fun _ =>
      rfl)]; exact le_top
  | insert a s has ih =>
    have : (fun z => ∑ i ∈ insert a s, F i z) = F a + fun z => ∑ i ∈ s, F i z := by
      funext z; simp [sum_insert has]
    rw [this]
    exact le_trans (le_min (hN a (mem_insert_self a s))
      (ih fun i hi => hN i (mem_insert_of_mem hi))) le_analyticOrderAt_add

lemma order_le_const_mul (a : ℂ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    analyticOrderAt g 0 ≤ analyticOrderAt (fun z => a * g z) 0 :=
  calc analyticOrderAt g 0 ≤ analyticOrderAt (fun _ => a) 0 + analyticOrderAt g 0 := le_add_self
    _ = analyticOrderAt ((fun _ => a) * g) 0 := (analyticOrderAt_mul analyticAt_const hg).symm
    _ = _ := rfl

/-! ### The order of vanishing of an interpolation determinant -/

variable {ν : ℕ}

/-- The polynomial part: `det (∑_{k<N} c i k (z ζ_j)^k)` is `z ^ C` times a polynomial in `z`. -/
lemma order_det_poly (N : ℕ) (c : Fin ν → Fin N → ℂ) (ζ : Fin ν → ℂ) :
    ((ν * (ν - 1) / 2 : ℕ) : ℕ∞) ≤ analyticOrderAt
      (fun z : ℂ => det (of fun i j => ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ))) 0 := by
  set C := ν * (ν - 1) / 2
  -- factor the matrix as `A z * V`
  have hfac : ∀ z : ℂ, (of fun i j => ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ)) =
      (of fun i (k : Fin N) => c i k * z ^ (k : ℕ)) * (of fun (k : Fin N) j => ζ j ^ (k : ℕ)) := by
    intro z; ext i j
    simp only [of_apply, mul_apply, mul_pow]
    exact sum_congr rfl fun k _ => by ring
  have hexp : ∀ z : ℂ, det (of fun i j => ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ)) =
      ∑ f : Fin ν → Fin N, if Function.Injective f then
        z ^ C * (z ^ (∑ i, (f i : ℕ) - C) *
          (det (of fun i i' => c i (f i')) * ∏ i, ζ i ^ (f i : ℕ))) else 0 := by
    intro z
    rw [hfac, det_mul_eq_sum_fun]
    refine sum_congr rfl fun f _ => ?_
    split_ifs with hf
    · have hsub : (of fun i (k : Fin N) => c i k * z ^ (k : ℕ)).submatrix id f =
          of fun i i' => z ^ (f i' : ℕ) * c i (f i') := by
        ext i i'; simp [mul_comm]
      have hrow := det_mul_row (fun i' => z ^ (f i' : ℕ)) (of fun i i' => c i (f i'))
      simp only [of_apply] at hrow
      rw [hsub, hrow, prod_pow_eq_pow_sum]
      have hC : C ≤ ∑ i, (f i : ℕ) := by
        have := two_mul_sum_ge_of_injective hf; omega
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hC]
      simp only [of_apply]
      ring
    · rw [det_submatrix_id_eq_zero_of_not_injective _ hf, zero_mul]
  rw [show (fun z : ℂ => det (of fun i j => ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ))) = _ from
    funext hexp]
  refine order_sum_ge _ _ (fun f => by split_ifs <;> fun_prop) fun f _ => ?_
  split_ifs with hf
  · rw [natCast_le_analyticOrderAt (by fun_prop)]
    exact ⟨fun z => z ^ (∑ i, (f i : ℕ) - C) *
      (det (of fun i i' => c i (f i')) * ∏ i, ζ i ^ (f i : ℕ)), by fun_prop,
      Eventually.of_forall fun z => by rw [sub_zero, smul_eq_mul]⟩
  · rw [analyticOrderAt_eq_top.mpr (Eventually.of_forall fun _ => rfl)]; exact le_top

/-- **The interpolation determinant vanishes to order `ν (ν - 1) / 2`.** -/
theorem analyticOrderAt_det_ge (φ : Fin ν → ℂ → ℂ) (hφ : ∀ i, Differentiable ℂ (φ i))
    (ζ : Fin ν → ℂ) :
    ((ν * (ν - 1) / 2 : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z : ℂ => det (of fun i j => φ i (z * ζ j))) 0 := by
  set N := ν * (ν - 1) / 2
  have hφa : ∀ i w, AnalyticAt ℂ (φ i) w := fun i w => (hφ i).analyticAt w
  choose F hF hFeq using fun i => (hφa i 0).exists_eq_sum_add_pow_mul N
  set c : Fin ν → Fin N → ℂ := fun i k => iteratedDeriv k (φ i) 0 / (k : ℕ).factorial
  set P : Fin ν → Fin ν → ℂ → ℂ := fun i j z => ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ)
  set E : Fin ν → Fin ν → ℂ → ℂ := fun i j z => (z * ζ j) ^ N * F i (z * ζ j)
  have hsplit : ∀ i j z, φ i (z * ζ j) = P i j z + E i j z := by
    intro i j z
    rw [hFeq i (z * ζ j)]
    simp only [P, E, c, smul_eq_mul]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun k => (z * ζ j) ^ k / (k.factorial : ℂ) *
      iteratedDeriv k (φ i) 0) N]
    exact sum_congr rfl fun k _ => by ring
  have hPa : ∀ i j, AnalyticAt ℂ (P i j) 0 := fun i j =>
    Finset.analyticAt_fun_sum _ fun k _ => by fun_prop
  have hFa : ∀ i j, AnalyticAt ℂ (fun z => F i (z * ζ j)) 0 := fun i j => by
    exact AnalyticAt.comp_of_eq (hF i) (by fun_prop) (by simp)
  have hEa : ∀ i j, AnalyticAt ℂ (E i j) 0 := fun i j => by
    simp only [E]; exact (by fun_prop : AnalyticAt ℂ (fun z => (z * ζ j) ^ N) 0).mul (hFa i j)
  have hEo : ∀ i j, (N : ℕ∞) ≤ analyticOrderAt (E i j) 0 := fun i j => by
    rw [natCast_le_analyticOrderAt (hEa i j)]
    refine ⟨fun z => ζ j ^ N * F i (z * ζ j), analyticAt_const.mul (hFa i j),
      Eventually.of_forall fun z => ?_⟩
    simp only [E, sub_zero, smul_eq_mul, mul_pow]; ring
  -- split `Δ = det P + (Δ - det P)`
  have hΔ : (fun z : ℂ => det (of fun i j => φ i (z * ζ j))) =
      (fun z => det (of fun i j => P i j z)) +
      (fun z => ∑ σ : Equiv.Perm (Fin ν), (Equiv.Perm.sign σ : ℂ) *
        (∏ i, (P (σ i) i z + E (σ i) i z) - ∏ i, P (σ i) i z)) := by
    funext z
    simp only [Pi.add_apply, det_apply, of_apply, hsplit, Units.smul_def, zsmul_eq_mul]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun σ _ => by ring
  rw [hΔ]
  refine le_trans (le_min ?_ ?_) le_analyticOrderAt_add
  · exact order_det_poly N c ζ
  · refine order_sum_ge _ _ (fun σ => ?_) fun σ _ => ?_
    · exact analyticAt_const.mul
        ((Finset.analyticAt_fun_prod _ fun i _ => (hPa _ _).add (hEa _ _)).sub
          (Finset.analyticAt_fun_prod _ fun i _ => hPa _ _))
    · have h := order_prod_add_sub univ (fun i => P (σ i) i) (fun i => E (σ i) i)
        (fun i => hPa _ _) (fun i => hEa _ _) (fun i => hEo _ _)
      exact h.trans (order_le_const_mul _
        ((Finset.analyticAt_fun_prod _ fun i _ => (hPa _ _).add (hEa _ _)).sub
          (Finset.analyticAt_fun_prod _ fun i _ => hPa _ _)))

/-! ### Schwarz lemma and the final bound -/

/-- **Schwarz lemma** for an entire function vanishing to order `C` at `0`. -/
theorem norm_le_of_le_analyticOrderAt {Δ : ℂ → ℂ} (hΔ : Differentiable ℂ Δ) {C : ℕ}
    (hC : (C : ℕ∞) ≤ analyticOrderAt Δ 0) {ρ B : ℝ} (hρ : 0 < ρ)
    (hB : ∀ z : ℂ, ‖z‖ = ρ → ‖Δ z‖ ≤ B) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ‖Δ z‖ ≤ (‖z‖ / ρ) ^ C * B := by
  obtain ⟨g, hg, hev⟩ := (natCast_le_analyticOrderAt (hΔ.analyticAt 0)).mp hC
  classical
  set G : ℂ → ℂ := fun w => if w = 0 then g 0 else Δ w / w ^ C
  have hGg : G =ᶠ[𝓝 0] g := by
    filter_upwards [hev] with w hw
    by_cases h0 : w = 0
    · simp [G, h0]
    · simp only [G, ite_eq_right h0, hw, sub_zero, smul_eq_mul]
      field_simp
  have hG : Differentiable ℂ G := by
    intro w
    by_cases h0 : w = 0
    · subst h0; exact (hg.differentiableAt).congr_of_eventuallyEq hGg
    · have : G =ᶠ[𝓝 w] fun v => Δ v / v ^ C := by
        filter_upwards [isOpen_ne.mem_nhds h0] with v hv
        simp [G, hv]
      exact ((hΔ w).div (differentiableAt_pow C) (pow_ne_zero _ h0)).congr_of_eventuallyEq this
  have hΔG : ∀ w, Δ w = w ^ C * G w := by
    intro w
    by_cases h0 : w = 0
    · subst h0
      have := hev.self_of_nhds
      simpa [G] using this
    · simp only [G, ite_eq_right h0]; field_simp
  have hGb : ‖G z‖ ≤ B / ρ ^ C := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG.diffContOnCl
      (fun w hw => ?_) (by rw [closure_ball 0 hρ.ne']; simpa using hz)
    rw [frontier_ball 0 hρ.ne', mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
    have := hB w hw
    rw [hΔG w, norm_mul, norm_pow, hw] at this
    rw [le_div_iff₀ (pow_pos hρ C)]
    linarith [mul_comm (ρ ^ C) ‖G w‖]
  rw [hΔG z, norm_mul, norm_pow, div_pow]
  have hz0 : 0 ≤ ‖z‖ ^ C := by positivity
  calc ‖z‖ ^ C * ‖G z‖ ≤ ‖z‖ ^ C * (B / ρ ^ C) := mul_le_mul_of_nonneg_left hGb hz0
    _ = ‖z‖ ^ C / ρ ^ C * B := by ring

/-- `|det A| ≤ ν! ∏ M_i` when the `i`-th row is bounded by `M_i`. -/
theorem norm_det_le_factorial_mul_prod (A : Matrix (Fin ν) (Fin ν) ℂ) (M : Fin ν → ℝ)
    (hA : ∀ i j, ‖A i j‖ ≤ M i) : ‖det A‖ ≤ ν.factorial * ∏ i, M i := by
  have hM : ∀ i, 0 ≤ M i := fun i => (norm_nonneg _).trans (hA i i)
  rw [det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin ν), ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ ∏ i, M i := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod]
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul, ← Equiv.prod_comp σ M]
    exact prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hA (σ i) i
  refine (sum_le_sum fun σ _ => hterm σ).trans ?_
  simp [Fintype.card_perm]

/-- **Interpolation-determinant lemma (disc version).** For entire `φ_i` bounded by `M_i` on the
closed disc of radius `R` and points `|ζ_j| ≤ r`,
`|det (φ_i (ζ_j))| ≤ ν! · ∏ M_i · (r / R) ^ (ν (ν - 1) / 2)`. -/
theorem norm_det_le (φ : Fin ν → ℂ → ℂ) (hφ : ∀ i, Differentiable ℂ (φ i)) (ζ : Fin ν → ℂ)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hζ : ∀ j, ‖ζ j‖ ≤ r) (M : Fin ν → ℝ)
    (hM : ∀ i (w : ℂ), ‖w‖ ≤ R → ‖φ i w‖ ≤ M i) :
    ‖det (of fun i j => φ i (ζ j))‖ ≤ ν.factorial * (∏ i, M i) * (r / R) ^ (ν * (ν - 1) / 2) := by
  have hR : 0 < R := hr.trans_le hrR
  have hρ : 0 < R / r := div_pos hR hr
  have hΔ : Differentiable ℂ (fun z : ℂ => det (of fun i j => φ i (z * ζ j))) := by
    intro z
    have hfun : (fun z : ℂ => det (of fun i j => φ i (z * ζ j))) = fun z =>
        ∑ σ : Equiv.Perm (Fin ν), Equiv.Perm.sign σ • ∏ i, φ (σ i) (z * ζ i) :=
      funext fun z => by rw [det_apply]; rfl
    rw [hfun]
    refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.const_smul ?_ _
    exact DifferentiableAt.fun_finsetProd fun i _ =>
      (hφ (σ i)).differentiableAt.comp z (by fun_prop)
  have hbound : ∀ z : ℂ, ‖z‖ = R / r →
      ‖det (of fun i j => φ i (z * ζ j))‖ ≤ ν.factorial * ∏ i, M i := by
    intro z hz
    refine norm_det_le_factorial_mul_prod _ M fun i j => hM i _ ?_
    rw [norm_mul, hz]
    calc R / r * ‖ζ j‖ ≤ R / r * r := mul_le_mul_of_nonneg_left (hζ j) hρ.le
      _ = R := div_mul_cancel₀ R hr.ne'
  have h1 : ‖(1 : ℂ)‖ ≤ R / r := by
    rw [norm_one, le_div_iff₀ hr, one_mul]; exact hrR
  have := norm_le_of_le_analyticOrderAt hΔ (analyticOrderAt_det_ge φ hφ ζ) hρ hbound h1
  simp only [one_mul, norm_one] at this
  calc _ ≤ _ := this
    _ = _ := by rw [one_div_div]; ring

end BakerLean.Laurent
