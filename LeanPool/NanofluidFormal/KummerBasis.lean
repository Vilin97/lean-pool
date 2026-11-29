/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.HermiteAll
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
The Kummer-function basis of Proposition 2(a) for `F = ξ`.

Kummer's function `M(a, b, z) = Σ (a)_n / ((b)_n n!) z^n` (`kummer`) is defined as a power series
for `b > 0`; it is entire, differentiable term by term (`hasDerivAt_kummer`), and solves Kummer's
equation `z M'' + (b - z) M' - a M = 0` (`kummer_ode`). With `X = εξ²/2`:
* `E(ξ) = M(μ/2, 1/2, -X)` and `O(ξ) = ξ M((μ+1)/2, 3/2, -X)` solve `H'' + εξH' + εμH = 0`, with
  `E(0) = 1, E'(0) = 0, O(0) = 0, O'(0) = 1`; so they form a basis (`kummer_basis`);
* for `μ ≥ 0`, the slow component of `E` vanishes iff `μ ∈ {1, 3, 5, …}`, and that of `O` iff
  `μ ∈ {2, 4, 6, …}` (`kummer_slow`), as stated in the paper. The proof uses the explicit fast
  solution `e^{-εξ²/2} H_{μ-1}(√(ε/2) ξ)` and `H_ν(0) = 2^ν √π/Γ((1-ν)/2)` (`HermiteAll`).
-/

@[expose] public section

open Filter Topology Set Asymptotics Real

namespace Nanofluid.Kummer

open Nanofluid.SlowMode Nanofluid.SelectedGeneral Nanofluid.HermiteAll

/-! ### Entire power series -/

/-- `Σ c n r^n` converges absolutely for every `r ≥ 0`. -/
def Entire (c : ℕ → ℝ) : Prop := ∀ r : ℝ, 0 ≤ r → Summable fun n => |c n| * r ^ n

/-- The coefficients of the derivative. -/
def dcoef (c : ℕ → ℝ) (n : ℕ) : ℝ := (n + 1) * c (n + 1)

lemma Entire.dcoef {c : ℕ → ℝ} (hc : Entire c) : Entire (dcoef c) := by
  intro r hr
  have hs := (summable_nat_add_iff 1).mpr (hc (2 * (r + 1)) (by positivity))
  refine hs.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  simp only [Nanofluid.Kummer.dcoef, abs_mul]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
  have h1 : (n + 1 : ℝ) ≤ 2 ^ n := by
    have := Nat.lt_two_pow_self (n := n)
    have h : ((n + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h; exact h
  have h2 : r ^ n ≤ (r + 1) ^ n := pow_le_pow_left₀ hr (by linarith) n
  have h3 : (1 : ℝ) ≤ 2 * (r + 1) := by linarith
  calc (n + 1 : ℝ) * |c (n + 1)| * r ^ n ≤ 2 ^ n * |c (n + 1)| * (r + 1) ^ n := by
        gcongr
    _ = |c (n + 1)| * (2 * (r + 1)) ^ n := by rw [mul_pow]; ring
    _ ≤ |c (n + 1)| * (2 * (r + 1)) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 (Nat.le_succ n)) (abs_nonneg _)

lemma Entire.summable {c : ℕ → ℝ} (hc : Entire c) (z : ℝ) : Summable fun n => c n * z ^ n := by
  refine Summable.of_norm_bounded (hc |z| (abs_nonneg z)) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]

/-- The sum of a power series. -/
noncomputable def psum (c : ℕ → ℝ) (z : ℝ) : ℝ := ∑' n, c n * z ^ n

/-- Termwise differentiation of an entire series. -/
theorem hasDerivAt_psum {c : ℕ → ℝ} (hc : Entire c) (z₀ : ℝ) :
    HasDerivAt (psum c) (psum (dcoef c) z₀) z₀ := by
  set R := |z₀| + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  set u : ℕ → ℝ := fun n => |c n| * (n * R ^ (n - 1)) with hu
  have hus : Summable u := by
    refine (summable_nat_add_iff 1).mp ?_
    refine (hc.dcoef R hR0).congr fun n => ?_
    simp only [hu, Nanofluid.Kummer.dcoef, abs_mul, Nat.add_sub_cancel]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
    push_cast; ring
  have hd : ∀ n y, y ∈ Metric.ball (0 : ℝ) R →
      HasDerivAt (fun z => c n * z ^ n) (c n * (n * y ^ (n - 1))) y :=
    fun n y _ => (hasDerivAt_pow n y).const_mul (c n)
  have hb : ∀ n y, y ∈ Metric.ball (0 : ℝ) R → ‖c n * (n * y ^ (n - 1))‖ ≤ u n := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hy.le _) (Nat.cast_nonneg _)) (abs_nonneg _)
  have hz₀ : z₀ ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
  have h := hasDerivAt_tsum_of_isPreconnected hus Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hd hb (Metric.mem_ball_self (by rw [hR]; positivity))
    (hc.summable 0) hz₀
  refine h.congr_deriv ?_
  have hs : Summable fun n => c n * (n * z₀ ^ (n - 1)) := by
    refine (summable_nat_add_iff 1).mp ?_
    refine ((hc.dcoef).summable z₀).congr fun n => ?_
    simp only [Nanofluid.Kummer.dcoef, Nat.add_sub_cancel]; push_cast; ring
  rw [hs.tsum_eq_zero_add]
  simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_add, psum,
    Nanofluid.Kummer.dcoef, Nat.add_sub_cancel]
  congr 1; funext n; push_cast; ring

/-! ### Kummer's function -/

/-- The Kummer coefficients `(a)_n / ((b)_n n!)`. -/
noncomputable def kc (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => kc a b n * (a + n) / ((b + n) * (n + 1))

lemma kc_succ (a b : ℝ) (n : ℕ) : kc a b (n + 1) = kc a b n * (a + n) / ((b + n) * (n + 1)) :=
  rfl

/-- The recurrence `(n+1)(n+b) c_{n+1} = (n+a) c_n` (`b > 0`). -/
lemma kc_rec {a b : ℝ} (hb : 0 < b) (n : ℕ) :
    (n + 1) * (b + n) * kc a b (n + 1) = (a + n) * kc a b n := by
  rw [kc_succ]
  have : (b + n) * (n + 1) ≠ 0 := by positivity
  field_simp

lemma kc_entire {a b : ℝ} (hb : 0 < b) : Entire (kc a b) := by
  intro r hr
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * r * (|a| + 1) + 1)
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 ≤ 2 * r * (|a| + 1) := by positivity
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, abs_abs,
    abs_of_nonneg (pow_nonneg hr _), abs_of_nonneg (pow_nonneg hr _), kc_succ, abs_div, abs_mul,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < b + n),
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), pow_succ]
  have hden : 0 < (b + n) * (n + 1) := by positivity
  have hnum : |a + n| ≤ |a| + n := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self a]
  have hkey : r * (|a| + n) ≤ 1 / 2 * ((b + n) * (n + 1)) := by
    have h2r : 2 * r * (|a| + 1) ≤ n := by linarith
    have s1 : r * (|a| + n) ≤ r * ((|a| + 1) * n) :=
      mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg a]) hr
    have s2 : 2 * (r * ((|a| + 1) * n)) ≤ n * n := by
      have := mul_le_mul_of_nonneg_right h2r (by linarith : (0 : ℝ) ≤ n)
      linarith
    have s3 : (n : ℝ) * n ≤ (b + n) * (n + 1) := by nlinarith
    linarith
  rw [mul_div_assoc]
  set K := |kc a b n| with hK
  have hK0 : 0 ≤ K := abs_nonneg _
  have hfrac : r * (|a + n| / ((b + n) * (n + 1))) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hden]
    nlinarith [mul_le_mul_of_nonneg_left hnum hr]
  calc K * (|a + n| / ((b + n) * (n + 1))) * (r ^ n * r)
      = (r * (|a + n| / ((b + n) * (n + 1)))) * (K * r ^ n) := by ring
    _ ≤ 1 / 2 * (K * r ^ n) := mul_le_mul_of_nonneg_right hfrac (by positivity)

/-- **Kummer's function** `M(a, b, z) = Σ_n (a)_n/((b)_n n!) zⁿ` (`b > 0`). -/
noncomputable def kummer (a b z : ℝ) : ℝ := psum (kc a b) z

/-- `M'` as a power series. -/
noncomputable def kummer' (a b z : ℝ) : ℝ := psum (dcoef (kc a b)) z
/-- `M''` as a power series. -/
noncomputable def kummer'' (a b z : ℝ) : ℝ := psum (dcoef (dcoef (kc a b))) z

lemma hasDerivAt_kummer {a b : ℝ} (hb : 0 < b) (z : ℝ) :
    HasDerivAt (kummer a b) (kummer' a b z) z :=
  hasDerivAt_psum (kc_entire hb) z

lemma hasDerivAt_kummer' {a b : ℝ} (hb : 0 < b) (z : ℝ) :
    HasDerivAt (kummer' a b) (kummer'' a b z) z :=
  hasDerivAt_psum (kc_entire hb).dcoef z

lemma kummer_zero (a b : ℝ) : kummer a b 0 = 1 := by
  simp only [kummer, psum]
  rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
  simp [kc]

/-- **Kummer's equation** `z M'' + (b - z) M' - a M = 0`. -/
theorem kummer_ode {a b : ℝ} (hb : 0 < b) (z : ℝ) :
    z * kummer'' a b z + (b - z) * kummer' a b z - a * kummer a b z = 0 := by
  have h0 := (kc_entire (a := a) hb).summable z
  have h1 := (kc_entire (a := a) hb).dcoef.summable z
  have h2 := (kc_entire (a := a) hb).dcoef.dcoef.summable z
  have hA := h2.hasSum.mul_left z
  have hB := h1.hasSum.mul_left z
  have hB1 := ((hasSum_nat_add_iff' 1).mpr h1.hasSum).mul_left b
  have hC1 := ((hasSum_nat_add_iff' 1).mpr h0.hasSum).mul_left a
  have hsum := ((hA.add hB1).sub hB).sub hC1
  -- the coefficient of `z^{n+1}` is `(n+2)(n+1+b) c_{n+2} - (n+1+a) c_{n+1} = 0`
  have hzero : ∀ n : ℕ, z * (dcoef (dcoef (kc a b)) n * z ^ n) +
      b * (dcoef (kc a b) (n + 1) * z ^ (n + 1)) - z * (dcoef (kc a b) n * z ^ n) -
      a * (kc a b (n + 1) * z ^ (n + 1)) = 0 := fun n => by
    have hr := kc_rec (a := a) hb (n + 1)
    simp only [Nanofluid.Kummer.dcoef]
    push_cast at hr ⊢
    linear_combination z ^ (n + 1) * hr
  have hval := hsum.unique (by
    convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0) using 1
    funext n
    exact hzero n)
  simp only [Finset.sum_range_one, pow_zero, mul_one, Nanofluid.Kummer.dcoef, Nat.cast_zero,
    zero_add, one_mul] at hval
  have hr := kc_rec (a := a) hb 0
  simp only [Nat.cast_zero, zero_add, add_zero, one_mul] at hr
  have hk0 : kc a b 0 = 1 := rfl
  simp only [kummer, kummer', kummer'', psum, Nanofluid.Kummer.dcoef]
  rw [hk0] at hr hval
  linear_combination hval + hr

/-! ### The basis `E`, `O` for `F = ξ` -/

section Basis

variable {ε μ : ℝ}

/-- `X = εξ²/2`; the argument of the Kummer functions is `-X`. -/
noncomputable def zX (ε ξ : ℝ) : ℝ := -(ε / 2 * ξ ^ 2)

lemma hasDerivAt_zX (ε ξ : ℝ) : HasDerivAt (zX ε) (-(ε * ξ)) ξ := by
  have := ((hasDerivAt_pow 2 ξ).const_mul (ε / 2)).fun_neg
  refine this.congr_deriv ?_
  simp; ring

/-- `E = M(μ/2, 1/2, -X)` and its derivative. -/
noncomputable def kE (ε μ ξ : ℝ) : ℝ := kummer (μ / 2) (1 / 2) (zX ε ξ)
/-- The derivative `E'` of `E = M(μ/2, 1/2, -X)`, `X = εξ²/2`. -/
noncomputable def kE' (ε μ ξ : ℝ) : ℝ := kummer' (μ / 2) (1 / 2) (zX ε ξ) * (-(ε * ξ))

/-- `O = ξ M((μ+1)/2, 3/2, -X)` and its derivative. -/
noncomputable def kO (ε μ ξ : ℝ) : ℝ := ξ * kummer ((μ + 1) / 2) (3 / 2) (zX ε ξ)
/-- The derivative `O'` of `O = ξ M((μ+1)/2, 3/2, -X)`. -/
noncomputable def kO' (ε μ ξ : ℝ) : ℝ :=
  kummer ((μ + 1) / 2) (3 / 2) (zX ε ξ) + ξ * (kummer' ((μ + 1) / 2) (3 / 2) (zX ε ξ) * (-(ε * ξ)))

theorem isSol_kE : IsSol (fun ξ => ξ + 0) ε μ (kE ε μ) (kE' ε μ) := by
  intro t _
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 := (hasDerivAt_kummer (a := μ / 2) hb (zX ε t)).comp t (hasDerivAt_zX ε t)
  have h2 := ((hasDerivAt_kummer' (a := μ / 2) hb (zX ε t)).comp t
    (hasDerivAt_zX ε t)).fun_mul ((hasDerivAt_id' t).const_mul ε).fun_neg
  refine ⟨h1.hasDerivWithinAt, (h2.congr_deriv ?_).hasDerivWithinAt⟩
  have hode := kummer_ode (a := μ / 2) hb (zX ε t)
  simp only [kE, kE', zX, Function.comp_apply] at hode ⊢
  linear_combination (-2 * ε) * hode

theorem isSol_kO : IsSol (fun ξ => ξ + 0) ε μ (kO ε μ) (kO' ε μ) := by
  intro t _
  have hb : (0 : ℝ) < 3 / 2 := by norm_num
  have hK := (hasDerivAt_kummer (a := (μ + 1) / 2) hb (zX ε t)).comp t (hasDerivAt_zX ε t)
  have hK' := (hasDerivAt_kummer' (a := (μ + 1) / 2) hb (zX ε t)).comp t (hasDerivAt_zX ε t)
  have h1 := (hasDerivAt_id' t).fun_mul hK
  have h2 := hK.fun_add ((hasDerivAt_id' t).fun_mul
    (hK'.fun_mul ((hasDerivAt_id' t).const_mul ε).fun_neg))
  refine ⟨(h1.congr_deriv ?_).hasDerivWithinAt, (h2.congr_deriv ?_).hasDerivWithinAt⟩
  · simp only [kO', Function.comp_apply]; ring
  · have hode := kummer_ode (a := (μ + 1) / 2) hb (zX ε t)
    simp only [kO, kO', zX, Function.comp_apply] at hode ⊢
    linear_combination (-2 * ε * t) * hode

lemma kE_zero : kE ε μ 0 = 1 := by simp [kE, zX, kummer_zero]
lemma kE'_zero : kE' ε μ 0 = 0 := by simp [kE']
lemma kO_zero : kO ε μ 0 = 0 := by simp [kO]
lemma kO'_zero : kO' ε μ 0 = 1 := by simp [kO', zX, kummer_zero]

/-- **Proposition 2(a), Kummer basis.** `E` and `O` solve the flat equation with `F = ξ`, with
`E(0) = 1, E'(0) = 0, O(0) = 0, O'(0) = 1`; every solution is `H(0) E + H'(0) O`. -/
theorem kummer_basis :
    IsSol (fun ξ => ξ + 0) ε μ (kE ε μ) (kE' ε μ) ∧ IsSol (fun ξ => ξ + 0) ε μ (kO ε μ) (kO' ε μ) ∧
    kE ε μ 0 = 1 ∧ kE' ε μ 0 = 0 ∧ kO ε μ 0 = 0 ∧ kO' ε μ 0 = 1 ∧
    ∀ H H' : ℝ → ℝ, IsSol (fun ξ => ξ + 0) ε μ H H' → ∀ t ∈ Ici (0 : ℝ),
      H t = H 0 * kE ε μ t + H' 0 * kO ε μ t ∧ H' t = H 0 * kE' ε μ t + H' 0 * kO' ε μ t := by
  refine ⟨isSol_kE, isSol_kO, kE_zero, kE'_zero, kO_zero, kO'_zero, fun H H' hH => ?_⟩
  exact hH.unique (Nanofluid.Shifted.drift_linear 0).cont (isSol_kE.lincomb isSol_kO _ _)
    (by rw [kE_zero, kO_zero]; ring) (by rw [kE'_zero, kO'_zero]; ring)

/-- The explicit fast solution for `F = ξ`, `μ ≥ 0`: its values at the wall are
`H_{μ-1}(0)` and `-√(ε/2) H_μ(0)`. -/
lemma fast_explicit (hε : 0 < ε) (hμ : 0 ≤ μ) :
    ∃ Hf Hf' : ℝ → ℝ, IsSol (fun ξ => ξ + 0) ε μ Hf Hf' ∧ (Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0) ∧
      (Hf =o[atTop] fun ξ => (ξ + 0) ^ (-μ)) ∧ Hf 0 = hermite (μ - 1) 0 ∧
      Hf' 0 = -√(ε / 2) * hermite μ 0 := by
  obtain ⟨μ₀, n, h0, h1, rfl⟩ : ∃ μ₀ : ℝ, ∃ n : ℕ, 0 ≤ μ₀ ∧ μ₀ < 1 ∧ μ = μ₀ + n :=
    ⟨μ - ⌊μ⌋₊, ⌊μ⌋₊, sub_nonneg.mpr (Nat.floor_le hμ), by linarith [Nat.lt_floor_add_one μ],
      by ring⟩
  have hσ : 0 < √(ε / 2) := sqrt_pos.mpr (by positivity)
  obtain ⟨hn, hlim⟩ := fast_E (S := 0) hε h0 h1 n
  have hE0 : ∀ k, E ε 0 μ₀ k 0 = hseq μ₀ 0 k := fun k => by simp [E]
  refine ⟨_, _, isSol_E (S := 0) hε h1 n, ?_, isLittleO_iff_tendsto.mpr hlim, ?_, ?_⟩
  · rcases hn with h | h
    · exact Or.inl h
    · exact Or.inr (mul_ne_zero (neg_ne_zero.mpr hσ.ne') h)
  · rw [hE0, ← hermite_eq_hseq h0 h1]; push_cast; ring_nf
  · show -√(ε / 2) * E ε 0 μ₀ (n + 2) 0 = _
    rw [hE0, ← hermite_eq_hseq h0 h1]; push_cast; ring_nf

/-- **Proposition 2(a), slow components of the Kummer basis.** For `F = ξ` and `μ ≥ 0`, the slow
component of `E` vanishes (`(ξ)^μ E → 0`) iff `μ ∈ {1, 3, 5, …}`, and that of `O` iff
`μ ∈ {2, 4, 6, …}`. -/
theorem kummer_slow (hε : 0 < ε) (hμ : 0 ≤ μ) :
    (Tendsto (fun ξ => (ξ + 0) ^ μ * kE ε μ ξ) atTop (𝓝 0) ↔ ∃ k : ℕ, μ = 2 * k + 1) ∧
    (Tendsto (fun ξ => (ξ + 0) ^ μ * kO ε μ ξ) atTop (𝓝 0) ↔ ∃ k : ℕ, μ = 2 * (k + 1)) := by
  have hF := Nanofluid.Shifted.drift_linear 0
  obtain ⟨Hf, Hf', hf, hfn, hfo, hf0, hf1⟩ := fast_explicit hε hμ
  have hσ : 0 < √(ε / 2) := sqrt_pos.mpr (by positivity)
  have hpi : 0 < √π := sqrt_pos.mpr pi_pos
  have hlimf := isLittleO_iff_tendsto.mp hfo
  -- a solution `G` is fast iff its data at `0` are proportional to those of `Hf`
  have key : ∀ G G' : ℝ → ℝ, IsSol (fun ξ => ξ + 0) ε μ G G' →
      (Tendsto (fun ξ => (ξ + 0) ^ μ * G ξ) atTop (𝓝 0) ↔
        G 0 * Hf' 0 - G' 0 * Hf 0 = 0) := by
    intro G G' hG
    constructor
    · intro hGo
      obtain ⟨c, hc⟩ := (fast_mode hF hε μ).2 Hf Hf' hf hfn hfo G G' hG
        (isLittleO_iff_tendsto.mpr hGo)
      obtain ⟨e0, e1⟩ := hc 0 (mem_Ici.mpr le_rfl)
      rw [e0, e1]; ring
    · intro hW
      obtain ⟨c, hc0, hc1⟩ : ∃ c, G 0 = c * Hf 0 ∧ G' 0 = c * Hf' 0 := by
        rcases eq_or_ne (Hf 0) 0 with h | h
        · have h' : Hf' 0 ≠ 0 := hfn.resolve_left (not_not.mpr h)
          refine ⟨G' 0 / Hf' 0, ?_, (div_mul_cancel₀ _ h').symm⟩
          rw [h, mul_zero]
          rw [h, mul_zero, sub_zero] at hW
          exact (mul_eq_zero.mp hW).resolve_right h'
        · refine ⟨G 0 / Hf 0, (div_mul_cancel₀ _ h).symm, ?_⟩
          rw [div_mul_eq_mul_div, eq_div_iff h]
          linarith
      have hu := hG.unique hF.cont (hf.smul c) hc0 hc1
      have h := hlimf.const_mul c
      rw [mul_zero] at h
      refine h.congr' (eventually_atTop.mpr ⟨0, fun t ht => ?_⟩)
      change c * ((t + 0) ^ μ * Hf t) = (t + 0) ^ μ * G t
      rw [show G t = c * Hf t from (hu t (mem_Ici.mpr ht)).1]
      ring
  have hz : ∀ ν : ℝ, hermite ν 0 = 0 ↔ ∃ m : ℕ, (1 - ν) / 2 = -m := by
    intro ν
    have hne : (2 : ℝ) ^ ν * √π ≠ 0 := (mul_pos (rpow_pos_of_pos two_pos _) hpi).ne'
    rw [hermite_zero, div_eq_zero_iff, Real.Gamma_eq_zero_iff, or_iff_right hne]
  constructor
  · rw [key _ _ isSol_kE, kE_zero, kE'_zero, hf1, one_mul, zero_mul, sub_zero, mul_eq_zero,
      or_iff_right (neg_ne_zero.mpr hσ.ne'), hz]
    constructor
    · rintro ⟨m, hm⟩; exact ⟨m, by linarith⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩
  · rw [key _ _ isSol_kO, kO_zero, kO'_zero, hf0, zero_mul, zero_sub, one_mul, neg_eq_zero, hz]
    constructor
    · rintro ⟨m, hm⟩; exact ⟨m, by linarith⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩

end Basis

end Nanofluid.Kummer
