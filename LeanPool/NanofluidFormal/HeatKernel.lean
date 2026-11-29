/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The heat kernel and the Dirichlet problem on the half-line

The Gauss–Weierstrass kernel `K(τ, z) = (4πτ)^{-1/2} e^{-z²/(4τ)}` and, by the method of images,
the Dirichlet heat kernel of the half-line `D(τ, x, y) = K(τ, x - y) - K(τ, x + y)`.

* `hasDerivAt_K_comp`: along any curve `s ↦ (τ(s), z(s))` with `τ > 0`, the kernel is
  differentiable with derivative `K_zz τ' + K_z z'`; in particular `K_τ = K_zz`.
* `kernel_bound`: Gaussian bounds for `K`, `K_z`, `K_zz`, uniform for `τ` in a compact subset of
  `(0, ∞)` and shifts in a bounded set; these dominate all differentiations under the integral sign.
* `D_nonneg`, `D_le`: `0 ≤ D(τ, x, y) ≤ (4πτ)^{-1/2} xy/τ` for `x, y ≥ 0`.
* `heatDir g τ x = ∫_{y > 0} D(τ, x, y) g(y) dy`, the solution of the heat equation on the
  half-line with Dirichlet condition at `0` and initial value `g`.
  - `tendsto_heatDir_trace`: `heatDir g τ x → g(x₀)` as `τ → 0⁺`, `x → x₀ > 0`;
  - `abs_heatDir_le`: `|heatDir g τ x| ≤ (4πτ)^{-1/2} (x/τ) ∫ |y g(y)|`;
  - `tendsto_heatDir_asymp`: `(τ^{3/2}/x) heatDir g τ x → e^{-c²/4} (4π)^{-1/2} ∫ y g(y)` as
    `τ → ∞` with `x/√τ → c`.
-/

@[expose] public section

open Filter Topology Set Real MeasureTheory

namespace Nanofluid.Heat

/-! ### The kernel and its derivatives -/

/-- The normalisation `A(τ) = (4πτ)^{-1/2}`. -/
noncomputable def A (τ : ℝ) : ℝ := (√(4 * π * τ))⁻¹

/-- The heat kernel `K(τ, z) = (4πτ)^{-1/2} e^{-z²/(4τ)}`. -/
noncomputable def K (τ z : ℝ) : ℝ := A τ * exp (-z ^ 2 / (4 * τ))

/-- `∂_z K`. -/
noncomputable def Kz (τ z : ℝ) : ℝ := -(z / (2 * τ)) * K τ z

/-- `∂_z² K = ∂_τ K`. -/
noncomputable def Kzz (τ z : ℝ) : ℝ := (z ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) * K τ z

lemma A_pos {τ : ℝ} (hτ : 0 < τ) : 0 < A τ := inv_pos.mpr (sqrt_pos.mpr (by positivity))

lemma K_pos {τ : ℝ} (hτ : 0 < τ) (z : ℝ) : 0 < K τ z := mul_pos (A_pos hτ) (exp_pos _)

lemma K_neg (τ z : ℝ) : K τ (-z) = K τ z := by simp [K]

lemma continuous_K (τ : ℝ) : Continuous (K τ) := by
  unfold K; fun_prop

lemma continuous_Kz (τ : ℝ) : Continuous (Kz τ) := by
  unfold Kz; exact ((continuous_id.div_const _).neg).mul (continuous_K τ)

lemma continuous_Kzz (τ : ℝ) : Continuous (Kzz τ) := by
  unfold Kzz; exact (((continuous_pow 2).div_const _).sub continuous_const).mul (continuous_K τ)

lemma hasDerivAt_A {τ : ℝ} (hτ : 0 < τ) : HasDerivAt A (-(A τ) / (2 * τ)) τ := by
  have hpos : 0 < 4 * π * τ := by positivity
  have h1 : HasDerivAt (fun s => 4 * π * s) (4 * π) τ := by
    simpa using (hasDerivAt_id τ).const_mul (4 * π)
  have h2 := (h1.sqrt hpos.ne').inv (sqrt_pos.mpr hpos).ne'
  refine h2.congr_deriv ?_
  have hs := sq_sqrt hpos.le
  have hs0 := (sqrt_pos.mpr hpos).ne'
  simp only [A]
  rw [hs]
  field_simp

/-- **Chain rule for the heat kernel.** Along a curve `s ↦ (τ(s), z(s))` with `τ(t) > 0`,
`d/ds K(τ, z) = K_zz(τ, z) τ' + K_z(τ, z) z'`. In particular `K_τ = K_zz`. -/
lemma hasDerivAt_K_comp {τf zf : ℝ → ℝ} {t τ' z' : ℝ} (hτ : HasDerivAt τf τ' t)
    (hz : HasDerivAt zf z' t) (hpos : 0 < τf t) :
    HasDerivAt (fun s => K (τf s) (zf s)) (Kzz (τf t) (zf t) * τ' + Kz (τf t) (zf t) * z') t := by
  have hA := (hasDerivAt_A hpos).comp t hτ
  have h4 : (4 * τf t) ≠ 0 := by positivity
  have hq := ((hz.pow 2).neg).div (hτ.const_mul 4) h4
  have h : HasDerivAt (fun s => K (τf s) (zf s)) _ t := hA.mul hq.exp
  refine h.congr_deriv ?_
  have h0 := hpos.ne'
  simp only [Kzz, Kz, K, Function.comp_apply, Pi.div_apply, Pi.neg_apply, Pi.pow_apply,
    Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp
  ring

/-- The `z`-derivative of `K_z` is `K_zz`. -/
lemma hasDerivAt_Kz_comp {τ : ℝ} (hτ : 0 < τ) {zf : ℝ → ℝ} {t z' : ℝ}
    (hz : HasDerivAt zf z' t) : HasDerivAt (fun s => Kz τ (zf s)) (Kzz τ (zf t) * z') t := by
  have hK := hasDerivAt_K_comp (hasDerivAt_const t τ) hz hτ
  have h : HasDerivAt (fun s => Kz τ (zf s)) _ t := ((hz.div_const (2 * τ)).neg).mul hK
  refine h.congr_deriv ?_
  have h0 := hτ.ne'
  simp only [Kzz, Kz, Pi.neg_apply]
  field_simp
  ring

/-! ### Gaussian bounds -/

/-- The constant of the Gaussian bounds, for `τ ≥ a`. -/
noncomputable def cK (a : ℝ) : ℝ := A a * (1 + 1 / (2 * a) + 1 / (4 * a ^ 2))

lemma A_anti {a τ : ℝ} (ha : 0 < a) (h : a ≤ τ) : A τ ≤ A a :=
  inv_anti₀ (sqrt_pos.mpr (by positivity)) (sqrt_le_sqrt (by nlinarith [pi_pos]))

lemma abs_le_one_add_sq (z : ℝ) : |z| ≤ 1 + z ^ 2 := by
  nlinarith [sq_abs z, sq_nonneg (|z| - 1), abs_nonneg z]

/-- Gaussian bounds for `K`, `K_z`, `K_zz`, uniform in `τ ∈ [a, b]`. -/
lemma kernel_bound_z {a b τ : ℝ} (ha : 0 < a) (hτa : a ≤ τ) (hτb : τ ≤ b) (z : ℝ) :
    |K τ z| ≤ cK a * (1 + z ^ 2) * exp (-z ^ 2 / (4 * b)) ∧
    |Kz τ z| ≤ cK a * (1 + z ^ 2) * exp (-z ^ 2 / (4 * b)) ∧
    |Kzz τ z| ≤ cK a * (1 + z ^ 2) * exp (-z ^ 2 / (4 * b)) := by
  have hτ : 0 < τ := ha.trans_le hτa
  have hb : 0 < b := hτ.trans_le hτb
  set E := exp (-z ^ 2 / (4 * b)) with hE
  have hE0 : 0 < E := exp_pos _
  have hE' : exp (-z ^ 2 / (4 * τ)) ≤ E := by
    rw [hE]
    refine exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg z) (by positivity) (by linarith)
  have hAτ := A_anti ha hτa
  have hA0 := A_pos hτ
  have hKle : K τ z ≤ A a * E :=
    mul_le_mul hAτ hE' (exp_pos _).le (A_pos ha).le
  have hK0 := K_pos hτ z
  have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
  have hAa := A_pos ha
  have h1 : 0 ≤ 1 / (2 * a) := by positivity
  have h2 : 0 ≤ 1 / (4 * a ^ 2) := by positivity
  have hinv1 : 1 / (2 * τ) ≤ 1 / (2 * a) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hinv2 : 1 / (4 * τ ^ 2) ≤ 1 / (4 * a ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hcK : cK a * (1 + z ^ 2) * E = (A a * E) * ((1 + 1 / (2 * a) + 1 / (4 * a ^ 2)) *
      (1 + z ^ 2)) := by rw [cK]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_pos hK0, hcK]
    calc K τ z ≤ A a * E * 1 := by rw [mul_one]; exact hKle
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  · rw [Kz, abs_mul, abs_neg, abs_of_pos hK0, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * τ),
      hcK]
    have hzz := abs_le_one_add_sq z
    calc |z| / (2 * τ) * K τ z = (|z| * (1 / (2 * τ))) * K τ z := by ring
      _ ≤ ((1 + z ^ 2) * (1 / (2 * a))) * (A a * E) := by
        refine mul_le_mul (mul_le_mul hzz hinv1 (by positivity) (by positivity)) hKle hK0.le
          (by positivity)
      _ ≤ _ := by
        rw [mul_comm _ (A a * E)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith
  · rw [Kzz, abs_mul, abs_of_pos hK0, hcK]
    have hc : |z ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)| ≤ z ^ 2 / (4 * a ^ 2) + 1 / (2 * a) := by
      have e1 : z ^ 2 / (4 * τ ^ 2) = z ^ 2 * (1 / (4 * τ ^ 2)) := by ring
      have e2 : z ^ 2 / (4 * a ^ 2) = z ^ 2 * (1 / (4 * a ^ 2)) := by ring
      have hp1 : 0 ≤ z ^ 2 * (1 / (4 * τ ^ 2)) := by positivity
      have hp2 : 0 ≤ 1 / (2 * τ) := by positivity
      rw [e1, e2, abs_le]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hinv2 hz2]
      · nlinarith [mul_le_mul_of_nonneg_left hinv2 hz2]
    calc |z ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)| * K τ z
        ≤ (z ^ 2 / (4 * a ^ 2) + 1 / (2 * a)) * (A a * E) :=
          mul_le_mul hc hKle hK0.le (by positivity)
      _ ≤ _ := by
        rw [mul_comm _ (A a * E)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have e2 : z ^ 2 / (4 * a ^ 2) = z ^ 2 * (1 / (4 * a ^ 2)) := by ring
        rw [e2]
        nlinarith [mul_nonneg hz2 h1, mul_nonneg hz2 h2]

/-- Shifting a Gaussian weight by a bounded amount. -/
lemma shift_bound {b R x : ℝ} (hb : 0 < b) (hx : |x| ≤ R) (y : ℝ) :
    (1 + (x + y) ^ 2) * exp (-(x + y) ^ 2 / (4 * b)) ≤
      (2 * (1 + R ^ 2) * exp (R ^ 2 / (4 * b))) * ((1 + y ^ 2) * exp (-y ^ 2 / (8 * b))) := by
  have hx2 : x ^ 2 ≤ R ^ 2 := by
    have := abs_nonneg x
    nlinarith [sq_abs x]
  have hp : 1 + (x + y) ^ 2 ≤ 2 * (1 + R ^ 2) * (1 + y ^ 2) := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (R * y), sq_nonneg x]
  have he : exp (-(x + y) ^ 2 / (4 * b)) ≤ exp (R ^ 2 / (4 * b)) * exp (-y ^ 2 / (8 * b)) := by
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have hq : y ^ 2 / 2 - R ^ 2 ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x + y + x)]
    have h1 : -(x + y) ^ 2 / (4 * b) ≤ (R ^ 2 - y ^ 2 / 2) / (4 * b) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : (R ^ 2 - y ^ 2 / 2) / (4 * b) = R ^ 2 / (4 * b) + -y ^ 2 / (8 * b) := by
      field_simp; ring
    linarith
  calc (1 + (x + y) ^ 2) * exp (-(x + y) ^ 2 / (4 * b))
      ≤ (2 * (1 + R ^ 2) * (1 + y ^ 2)) * (exp (R ^ 2 / (4 * b)) * exp (-y ^ 2 / (8 * b))) :=
        mul_le_mul hp he (exp_pos _).le (by positivity)
    _ = _ := by ring

/-- The dominating function `B(y) = C (1 + y²) e^{-y²/(8b)}`. -/
noncomputable def Bnd (a b R : ℝ) (y : ℝ) : ℝ :=
  2 * cK a * (2 * (1 + R ^ 2) * exp (R ^ 2 / (4 * b))) * ((1 + y ^ 2) * exp (-y ^ 2 / (8 * b)))

lemma integrable_poly_gauss {c : ℝ} (hc : 0 < c) :
    Integrable fun y : ℝ => (1 + y ^ 2) * exp (-y ^ 2 / c) := by
  have h1 := integrable_exp_neg_mul_sq (b := 1 / c) (by positivity)
  have h2 := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / c) (s := 2) (by positivity)
    (by norm_num)
  refine (h1.add h2).congr (Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply, rpow_two]
  ring_nf

lemma integrable_Bnd {a b R : ℝ} (hb : 0 < b) : Integrable (Bnd a b R) :=
  (integrable_poly_gauss (by positivity : (0 : ℝ) < 8 * b)).const_mul _

lemma Bnd_nonneg {a b R : ℝ} (ha : 0 < a) (y : ℝ) : 0 ≤ Bnd a b R y := by
  have := A_pos ha
  unfold Bnd cK; positivity

/-- **Uniform Gaussian bounds.** For `τ ∈ [a, b]` and `|x| ≤ R`, each of `K`, `K_z`, `K_zz` at
`x - y` and `x + y` together is bounded by `Bnd a b R y`. -/
lemma kernel_bound {a b R τ x : ℝ} (ha : 0 < a) (hτa : a ≤ τ) (hτb : τ ≤ b) (hx : |x| ≤ R)
    (y : ℝ) :
    |K τ (x - y)| + |K τ (x + y)| ≤ Bnd a b R y ∧
    |Kz τ (x - y)| + |Kz τ (x + y)| ≤ Bnd a b R y ∧
    |Kzz τ (x - y)| + |Kzz τ (x + y)| ≤ Bnd a b R y := by
  have hb : 0 < b := (ha.trans_le hτa).trans_le hτb
  have hc : 0 ≤ cK a := by have := A_pos ha; unfold cK; positivity
  have s1 := shift_bound hb hx y
  have s2 := shift_bound hb hx (-y)
  rw [neg_sq] at s2
  have b1 := kernel_bound_z ha hτa hτb (x - y)
  have b2 := kernel_bound_z ha hτa hτb (x + y)
  have e : x - y = x + -y := by ring
  rw [e] at b1 ⊢
  have t1 := mul_le_mul_of_nonneg_left s1 hc
  have t2 := mul_le_mul_of_nonneg_left s2 hc
  have hB : Bnd a b R y = cK a * ((2 * (1 + R ^ 2) * exp (R ^ 2 / (4 * b))) *
      ((1 + y ^ 2) * exp (-y ^ 2 / (8 * b)))) + cK a * ((2 * (1 + R ^ 2) *
      exp (R ^ 2 / (4 * b))) * ((1 + y ^ 2) * exp (-y ^ 2 / (8 * b)))) := by unfold Bnd; ring
  rw [hB]
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine add_le_add ?_ ?_
    · first
        | exact (b1.1).trans (by rw [mul_assoc]; exact t2)
        | exact (b1.2.1).trans (by rw [mul_assoc]; exact t2)
        | exact (b1.2.2).trans (by rw [mul_assoc]; exact t2)
    · first
        | exact (b2.1).trans (by rw [mul_assoc]; exact t1)
        | exact (b2.2.1).trans (by rw [mul_assoc]; exact t1)
        | exact (b2.2.2).trans (by rw [mul_assoc]; exact t1)


/-! ### Differentiation under the integral sign -/

/-- Differentiation under `∫_{y > 0}`: a kernel family `k p` with derivative `k' p`, dominated by an
integrable `B` uniformly for `p` near `p₀`, against a continuous `g` bounded on `[0, ∞)`. -/
theorem hasDerivAt_integral_Ioi {k k' : ℝ → ℝ → ℝ} {g B : ℝ → ℝ} {p₀ M : ℝ} {s : Set ℝ}
    (hs : s ∈ 𝓝 p₀) (hB : Integrable B) (hkc : ∀ p, Continuous (k p))
    (hk'c : Continuous (k' p₀)) (hbd0 : ∀ y, |k p₀ y| ≤ B y)
    (hbd : ∀ p ∈ s, ∀ y, |k' p y| ≤ B y)
    (hd : ∀ p ∈ s, ∀ y, HasDerivAt (fun p => k p y) (k' p y) p)
    (hg : Continuous g) (hM : ∀ y, 0 ≤ y → |g y| ≤ M) :
    HasDerivAt (fun p => ∫ y in Ioi 0, k p y * g y) (∫ y in Ioi 0, k' p₀ y * g y) p₀ := by
  have hBM : Integrable (fun y => B y * M) (volume.restrict (Ioi 0)) :=
    (hB.mul_const M).integrableOn
  have hle : ∀ {f : ℝ → ℝ} {y : ℝ}, 0 < y → |f y| ≤ B y → ‖f y * g y‖ ≤ B y * M :=
    fun {f y} hy hf => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hf (hM y (le_of_lt hy)) (abs_nonneg _) ((abs_nonneg _).trans hf)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun p y => k p y * g y) (F' := fun p y => k' p y * g y) (bound := fun y => B y * M) hs
    (Eventually.of_forall fun p => ((hkc p).mul hg).aestronglyMeasurable)
    (hBM.mono' ((hkc p₀).mul hg).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => hle hy (hbd0 y)))
    ((hk'c.mul hg).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy p hp => hle hy (hbd p hp y)) hBM
    (Eventually.of_forall fun y p hp => (hd p hp y).mul_const (g y))).2

/-! ### The Dirichlet heat kernel of the half-line -/

/-- The Dirichlet heat kernel of `(0, ∞)`, by the method of images. -/
noncomputable def D (τ x y : ℝ) : ℝ := K τ (x - y) - K τ (x + y)

/-- `∂_x D`. -/
noncomputable def Dx (τ x y : ℝ) : ℝ := Kz τ (x - y) - Kz τ (x + y)

/-- `∂_x² D = ∂_τ D`. -/
noncomputable def Dxx (τ x y : ℝ) : ℝ := Kzz τ (x - y) - Kzz τ (x + y)

lemma D_zero (τ y : ℝ) : D τ 0 y = 0 := by
  rw [D, zero_sub, zero_add, K_neg, sub_self]

lemma D_eq {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    D τ x y = A τ * exp (-(x - y) ^ 2 / (4 * τ)) * (1 - exp (-(x * y / τ))) := by
  have e : -(x + y) ^ 2 / (4 * τ) = -(x - y) ^ 2 / (4 * τ) + -(x * y / τ) := by
    field_simp; ring
  rw [D, K, K, e, exp_add]
  ring

lemma D_nonneg {τ x y : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ D τ x y := by
  rw [D_eq hτ]
  have : exp (-(x * y / τ)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have := A_pos hτ
  have := exp_pos (-(x - y) ^ 2 / (4 * τ))
  have h : 0 ≤ 1 - exp (-(x * y / τ)) := by linarith
  positivity

lemma D_le {τ x y : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) (hy : 0 ≤ y) : D τ x y ≤ A τ * (x * y / τ) := by
  rw [D_eq hτ]
  have h1 : exp (-(x - y) ^ 2 / (4 * τ)) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have h2 : 1 - exp (-(x * y / τ)) ≤ x * y / τ := by linarith [add_one_le_exp (-(x * y / τ))]
  have h3 : 0 ≤ 1 - exp (-(x * y / τ)) := by
    linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ x * y / τ))]
  have hA := A_pos hτ
  calc A τ * exp (-(x - y) ^ 2 / (4 * τ)) * (1 - exp (-(x * y / τ)))
      ≤ A τ * 1 * (x * y / τ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hA.le) h2 h3 (by positivity)
    _ = A τ * (x * y / τ) := by ring

lemma sqrt_mul_A {τ : ℝ} (hτ : 0 < τ) : √τ * A τ = A 1 := by
  have h4 : √(4 * π * τ) = √(4 * π * 1) * √τ := by rw [mul_one, sqrt_mul (by positivity)]
  have hs : 0 < √τ := sqrt_pos.mpr hτ
  have : 0 < √(4 * π * 1) := sqrt_pos.mpr (by positivity)
  simp only [A, h4]
  field_simp

/-- **Solution of the Dirichlet problem on the half-line.**
`heatDir g τ x = ∫_{y > 0} D(τ, x, y) g(y) dy`. -/
noncomputable def heatDir (g : ℝ → ℝ) (τ x : ℝ) : ℝ := ∫ y in Ioi 0, D τ x y * g y

/-- The Dirichlet condition holds at `x = 0`. -/
lemma heatDir_zero (g : ℝ → ℝ) (τ : ℝ) : heatDir g τ 0 = 0 := by
  simp [heatDir, D_zero]

/-- **Decay bound.** `|heatDir g τ x| ≤ (4πτ)^{-1/2} (x/τ) ∫_{y>0} |y g(y)|` for `x ≥ 0`. -/
theorem abs_heatDir_le {g : ℝ → ℝ} (hg1 : IntegrableOn (fun y => y * g y) (Ioi 0)) {τ x : ℝ}
    (hτ : 0 < τ) (hx : 0 ≤ x) :
    |heatDir g τ x| ≤ A τ * (x / τ) * ∫ y in Ioi 0, |y * g y| := by
  rw [heatDir, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg1.abs.const_mul _) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
  have hy' : (0 : ℝ) < y := hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (D_nonneg hτ hx hy'.le), abs_mul,
    abs_of_pos hy']
  calc D τ x y * |g y| ≤ A τ * (x * y / τ) * |g y| :=
        mul_le_mul_of_nonneg_right (D_le hτ hx hy'.le) (abs_nonneg _)
    _ = A τ * (x / τ) * (y * |g y|) := by ring

/-! ### The initial trace -/

lemma integral_K_one : ∫ u, K 1 u = 1 := by
  have e : (fun u : ℝ => K 1 u) = fun u => A 1 * exp (-(1 / 4) * u ^ 2) := by
    funext u; rw [K]; congr 2; ring
  rw [e, integral_const_mul, integral_gaussian, A, show π / (1 / 4) = 4 * π * 1 by ring]
  exact inv_mul_cancel₀ (sqrt_pos.mpr (by positivity)).ne'

lemma integrable_K (τ : ℝ) (hτ : 0 < τ) (c : ℝ) : Integrable fun y => K τ (c - y) := by
  have h := ((integrable_exp_neg_mul_sq (b := 1 / (4 * τ)) (by positivity)).comp_sub_left c
    ).const_mul (A τ)
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only [K]
  congr 2
  field_simp

lemma K_scale {τ : ℝ} (hτ : 0 < τ) (u : ℝ) : √τ * K τ (√τ * u) = K 1 u := by
  have hs : √τ ^ 2 = τ := sq_sqrt hτ.le
  have hexp : -(√τ * u) ^ 2 / (4 * τ) = -u ^ 2 / (4 * 1) := by
    rw [mul_pow, hs]; field_simp
  rw [K, K, hexp, ← mul_assoc, sqrt_mul_A hτ]

/-- Rescaling the heat kernel: `∫ K(τ, x - y) h(y) dy = ∫ K(1, u) h(x - √τ u) du`. -/
lemma integral_K_mul {τ : ℝ} (hτ : 0 < τ) (x : ℝ) (h : ℝ → ℝ) :
    ∫ y, K τ (x - y) * h y = ∫ u, K 1 u * h (x - √τ * u) := by
  have hsp : 0 < √τ := sqrt_pos.mpr hτ
  have e1 : ∫ y, K τ (x - y) * h y = ∫ w, K τ w * h (x - w) := by
    have := integral_sub_left_eq_self (fun y => K τ (x - y) * h y) volume x
    simp only [sub_sub_cancel] at this
    exact this.symm
  have e2 := Measure.integral_comp_mul_left (fun w => K τ w * h (x - w)) (√τ)
  rw [abs_of_pos (inv_pos.mpr hsp), smul_eq_mul] at e2
  rw [e1]
  calc ∫ w, K τ w * h (x - w) = √τ * ∫ u, K τ (√τ * u) * h (x - √τ * u) := by
        rw [e2]; field_simp
    _ = ∫ u, K 1 u * h (x - √τ * u) := by
        rw [← integral_const_mul]
        congr 1
        funext u
        rw [← K_scale hτ u]
        ring

/-- **Initial trace.** If `g` is continuous and bounded on `[0, ∞)`, then
`heatDir g τ x → g(x₀)` as `τ → 0⁺` and `x → x₀`, for every `x₀ > 0`. -/
theorem tendsto_heatDir_trace {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ y, 0 ≤ y → |g y| ≤ M) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {τf xf : ι → ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀) (hτ : Tendsto τf l (𝓝[>] 0))
    (hx : Tendsto xf l (𝓝 x₀)) :
    Tendsto (fun i => heatDir g (τf i) (xf i)) l (𝓝 (g x₀)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl)
  set gh := (Ioi (0 : ℝ)).indicator g with hgh
  have hghm : Measurable gh := hg.measurable.indicator measurableSet_Ioi
  have hghb : ∀ y, |gh y| ≤ M := fun y => by
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · rw [hgh, indicator_of_mem hy]; exact hM y (le_of_lt hy)
    · rw [hgh, indicator_of_notMem hy, abs_zero]; exact hM0
  have hint : ∀ τ, 0 < τ → ∀ c, Integrable fun y => K τ (c - y) * gh y := fun τ hτ c =>
    ((integrable_K τ hτ c).mul_const M).mono'
      (((continuous_K τ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hghm.aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (K_pos hτ _)]
        exact mul_le_mul_of_nonneg_left (hghb y) (K_pos hτ _).le)
  have hrep : ∀ τ, 0 < τ → ∀ x, heatDir g τ x =
      (∫ u, K 1 u * gh (x - √τ * u)) - ∫ u, K 1 u * gh (-x - √τ * u) := by
    intro τ hτ x
    rw [heatDir, ← integral_indicator measurableSet_Ioi]
    have e : (Ioi (0 : ℝ)).indicator (fun y => D τ x y * g y) =
        fun y => K τ (x - y) * gh y - K τ (-x - y) * gh y := by
      funext y
      have hk : K τ (-x - y) = K τ (x + y) := by rw [← K_neg, neg_sub, sub_neg_eq_add, add_comm]
      by_cases hy : y ∈ Ioi (0 : ℝ)
      · simp only [hgh, indicator_of_mem hy, D, hk]; ring
      · simp only [hgh, indicator_of_notMem hy, mul_zero, sub_zero]
    rw [e, integral_sub (hint τ hτ x) (hint τ hτ (-x)), integral_K_mul hτ, integral_K_mul hτ]
  have hK1 : Integrable fun u => K 1 u * M := by
    have := integrable_K 1 one_pos 0
    simp only [zero_sub, K_neg] at this
    exact this.mul_const M
  have hsq : Tendsto (fun i => √(τf i)) l (𝓝 0) := by
    have := (continuous_sqrt.tendsto 0).comp (hτ.mono_right nhdsWithin_le_nhds)
    rwa [sqrt_zero] at this
  have hmeas : ∀ (a : ℝ) (b : ℝ), AEStronglyMeasurable (fun u => K 1 u * gh (a - b * u)) volume :=
    fun a b => (continuous_K 1).aestronglyMeasurable.mul
      (hghm.comp (measurable_const.sub (measurable_const.mul measurable_id))).aestronglyMeasurable
  have hbd : ∀ (a b : ℝ), ∀ᵐ u ∂volume, ‖K 1 u * gh (a - b * u)‖ ≤ K 1 u * M := fun a b =>
    Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (K_pos one_pos _)]
      exact mul_le_mul_of_nonneg_left (hghb _) (K_pos one_pos _).le
  have T1 : Tendsto (fun i => ∫ u, K 1 u * gh (xf i - √(τf i) * u)) l
      (𝓝 (∫ u, K 1 u * g x₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun i => hmeas _ _) (Eventually.of_forall fun i => hbd _ _) hK1
      (Eventually.of_forall fun u => ?_)
    have harg : Tendsto (fun i => xf i - √(τf i) * u) l (𝓝 x₀) := by
      simpa using hx.sub (hsq.mul_const u)
    have hc : Tendsto gh (𝓝 x₀) (𝓝 (g x₀)) := by
      refine (hg.tendsto x₀).congr' ?_
      filter_upwards [Ioi_mem_nhds hx₀] with y hy
      exact (indicator_of_mem hy g).symm
    exact (hc.comp harg).const_mul (K 1 u)
  have T2 : Tendsto (fun i => ∫ u, K 1 u * gh (-xf i - √(τf i) * u)) l
      (𝓝 (∫ u, K 1 u * 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun i => hmeas _ _) (Eventually.of_forall fun i => hbd _ _) hK1
      (Eventually.of_forall fun u => ?_)
    have harg : Tendsto (fun i => -xf i - √(τf i) * u) l (𝓝 (-x₀)) := by
      simpa using hx.neg.sub (hsq.mul_const u)
    have hc : Tendsto gh (𝓝 (-x₀)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Iio_mem_nhds (neg_neg_of_pos hx₀)] with y hy
      exact (indicator_of_notMem (fun h : y ∈ Ioi 0 => lt_asymm (mem_Iio.mp hy) h) g).symm
    exact (hc.comp harg).const_mul (K 1 u)
  rw [integral_mul_const, integral_K_one, one_mul] at T1
  rw [show (fun u : ℝ => K 1 u * 0) = fun _ => 0 by funext; ring, integral_zero] at T2
  have hlim := T1.sub T2
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hτ self_mem_nhdsWithin] with i hi
  exact (hrep (τf i) hi (xf i)).symm

/-! ### Large-time asymptotics -/

lemma tendsto_one_sub_exp_div :
    Tendsto (fun s : ℝ => s⁻¹ * (1 - exp (-s))) (𝓝[>] 0) (𝓝 1) := by
  have h : HasDerivAt (fun s : ℝ => -1 * exp (-s)) 1 0 := by
    convert ((hasDerivAt_neg (0 : ℝ)).exp).const_mul (-1) using 1; simp
  have h2 := h.tendsto_slope_zero_right
  simp only [smul_eq_mul, zero_add, neg_zero, exp_zero] at h2
  refine h2.congr fun t => ?_
  ring

/-- **Large-time asymptotics.** If `∫_{y>0} |y g(y)| < ∞`, then
`(τ^{3/2}/x) heatDir g τ x → e^{-c²/4} (4π)^{-1/2} ∫_{y>0} y g(y)` as `τ → ∞` with
`x / √τ → c` and `x > 0`. -/
theorem tendsto_heatDir_asymp {g : ℝ → ℝ} (hg : Continuous g)
    (hg1 : IntegrableOn (fun y => y * g y) (Ioi 0)) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {τf xf : ι → ℝ} {c : ℝ} (hτ : Tendsto τf l atTop)
    (hxpos : ∀ᶠ i in l, 0 < xf i) (hx : Tendsto (fun i => xf i / √(τf i)) l (𝓝 c)) :
    Tendsto (fun i => τf i * √(τf i) / xf i * heatDir g (τf i) (xf i)) l
      (𝓝 (exp (-c ^ 2 / 4) * (A 1 * ∫ y in Ioi 0, y * g y))) := by
  have hτpos : ∀ᶠ i in l, 0 < τf i := hτ.eventually_gt_atTop 0
  have hsqrt : Tendsto (fun i => √(τf i)) l atTop := tendsto_sqrt_atTop.comp hτ
  simp only [heatDir, ← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => A 1 * |y * g y|)
    (Eventually.of_forall fun i => ?_) ?_ (hg1.abs.const_mul _) ?_
  · exact (continuous_const.mul
      ((((continuous_K _).comp (continuous_const.sub continuous_id)).sub
        ((continuous_K _).comp (continuous_const.add continuous_id))).mul hg)).aestronglyMeasurable
  · filter_upwards [hτpos, hxpos] with i hi hxi
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
    have hy' : (0 : ℝ) < y := hy
    have hD0 := D_nonneg hi hxi.le hy'.le
    have hDle := D_le hi hxi.le hy'.le
    have hs := sqrt_mul_A hi
    have hsp := sqrt_pos.mpr hi
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ τf i * √(τf i) /
      xf i), abs_of_nonneg hD0, abs_mul, abs_of_pos hy']
    calc τf i * √(τf i) / xf i * (D (τf i) (xf i) y * |g y|)
        ≤ τf i * √(τf i) / xf i * (A (τf i) * (xf i * y / τf i) * |g y|) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDle (abs_nonneg _))
            (by positivity)
      _ = (√(τf i) * A (τf i)) * (y * |g y|) := by field_simp
      _ = A 1 * (y * |g y|) := by rw [hs]
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
    have hy' : (0 : ℝ) < y := hy
    have hyq : Tendsto (fun i => y / √(τf i)) l (𝓝 0) := tendsto_const_nhds.div_atTop hsqrt
    -- the exponent `(x - y)²/(4τ) → c²/4`
    have hq : Tendsto (fun i => -(xf i - y) ^ 2 / (4 * τf i)) l (𝓝 (-c ^ 2 / 4)) := by
      have h := ((hx.sub hyq).pow 2).neg.div_const 4
      rw [sub_zero] at h
      refine h.congr' ?_
      filter_upwards [hτpos] with i hi
      have hs := sq_sqrt hi.le
      have hsp := (sqrt_pos.mpr hi).ne'
      rw [div_sub_div_same, div_pow, hs]
      field_simp
    -- `s = xy/τ → 0⁺`
    have hsl : Tendsto (fun i => xf i * y / τf i) l (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h := hx.mul hyq
        rw [mul_zero] at h
        refine h.congr' ?_
        filter_upwards [hτpos] with i hi
        have hs := sq_sqrt hi.le
        have hsp := (sqrt_pos.mpr hi).ne'
        field_simp
        rw [hs]
      · filter_upwards [hτpos, hxpos] with i hi hxi
        exact mem_Ioi.mpr (by positivity)
    have hslope := (tendsto_one_sub_exp_div.comp hsl).const_mul y
    rw [mul_one] at hslope
    have hlim := ((continuous_exp.tendsto _).comp hq).mul (hslope.mul_const (A 1 * g y))
    have hval : exp (-c ^ 2 / 4) * (A 1 * (y * g y)) = exp (-c ^ 2 / 4) * (y * (A 1 * g y)) := by
      ring
    rw [hval]
    refine hlim.congr' ?_
    filter_upwards [hτpos, hxpos] with i hi hxi
    have hs := sqrt_mul_A hi
    have hsp := (sqrt_pos.mpr hi).ne'
    have hx0 := hxi.ne'
    have hy0 := hy'.ne'
    have hi0 := hi.ne'
    simp only [Function.comp_apply]
    rw [D_eq hi, ← hs]
    field_simp

/-! ### Derivatives of the Dirichlet kernel; bounds -/

lemma hasDerivAt_D_comp {τf xf : ℝ → ℝ} {s τ' x' : ℝ} (hτ : HasDerivAt τf τ' s)
    (hx : HasDerivAt xf x' s) (hpos : 0 < τf s) (y : ℝ) :
    HasDerivAt (fun r => D (τf r) (xf r) y)
      (Dxx (τf s) (xf s) y * τ' + Dx (τf s) (xf s) y * x') s :=
  ((hasDerivAt_K_comp hτ (hx.sub_const y) hpos).sub
    (hasDerivAt_K_comp hτ (hx.add_const y) hpos)).congr_deriv (by simp only [Dx, Dxx]; ring)

lemma hasDerivAt_D_x {τ : ℝ} (hτ : 0 < τ) {xf : ℝ → ℝ} {s x' : ℝ} (hx : HasDerivAt xf x' s)
    (y : ℝ) : HasDerivAt (fun r => D τ (xf r) y) (Dx τ (xf s) y * x') s :=
  (hasDerivAt_D_comp (hasDerivAt_const s τ) hx hτ y).congr_deriv (by ring)

lemma hasDerivAt_Dx_x {τ : ℝ} (hτ : 0 < τ) {xf : ℝ → ℝ} {s x' : ℝ} (hx : HasDerivAt xf x' s)
    (y : ℝ) : HasDerivAt (fun r => Dx τ (xf r) y) (Dxx τ (xf s) y * x') s :=
  ((hasDerivAt_Kz_comp hτ (hx.sub_const y)).sub
    (hasDerivAt_Kz_comp hτ (hx.add_const y))).congr_deriv (by simp only [Dxx]; ring)

lemma continuous_D (τ x : ℝ) : Continuous (D τ x) :=
  ((continuous_K τ).comp (continuous_const.sub continuous_id)).sub
    ((continuous_K τ).comp (continuous_const.add continuous_id))

lemma continuous_Dx (τ x : ℝ) : Continuous (Dx τ x) :=
  ((continuous_Kz τ).comp (continuous_const.sub continuous_id)).sub
    ((continuous_Kz τ).comp (continuous_const.add continuous_id))

lemma continuous_Dxx (τ x : ℝ) : Continuous (Dxx τ x) :=
  ((continuous_Kzz τ).comp (continuous_const.sub continuous_id)).sub
    ((continuous_Kzz τ).comp (continuous_const.add continuous_id))

lemma D_bound {a b R τ x : ℝ} (ha : 0 < a) (hτa : a ≤ τ) (hτb : τ ≤ b) (hx : |x| ≤ R)
    (y : ℝ) :
    |D τ x y| ≤ Bnd a b R y ∧ |Dx τ x y| ≤ Bnd a b R y ∧ |Dxx τ x y| ≤ Bnd a b R y := by
  obtain ⟨h1, h2, h3⟩ := kernel_bound ha hτa hτb hx y
  exact ⟨(abs_sub _ _).trans h1, (abs_sub _ _).trans h2, (abs_sub _ _).trans h3⟩

/-- A kernel dominated by an integrable function, against a continuous `g` bounded on
`[0, ∞)`, is integrable on `(0, ∞)`. -/
lemma integrableOn_kernel_mul {k g B : ℝ → ℝ} {M : ℝ} (hk : Continuous k) (hB : Integrable B)
    (hkB : ∀ y, |k y| ≤ B y) (hg : Continuous g) (hM : ∀ y, 0 ≤ y → |g y| ≤ M) :
    IntegrableOn (fun y => k y * g y) (Ioi 0) :=
  ((hB.mul_const M).integrableOn).mono' (hk.mul hg).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hkB y) (hM y (le_of_lt hy)) (abs_nonneg _) ((abs_nonneg _).trans (hkB y)))

/-- **Maximum principle bound.** `|heatDir g τ x| ≤ M` for `x ≥ 0` if `|g| ≤ M` on `[0, ∞)`. -/
theorem abs_heatDir_le_sup {g : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y, 0 ≤ y → |g y| ≤ M) {τ x : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) :
    |heatDir g τ x| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl)
  have hKi := integrable_K τ hτ x
  have hKone : ∫ y, K τ (x - y) = 1 := by
    have := integral_K_mul hτ x (fun _ => 1)
    simp only [mul_one] at this
    rw [this, integral_K_one]
  rw [heatDir, ← Real.norm_eq_abs]
  calc ‖∫ y in Ioi 0, D τ x y * g y‖ ≤ ∫ y in Ioi 0, M * K τ (x - y) := by
        refine norm_integral_le_of_norm_le (hKi.const_mul M).integrableOn ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
        have hy' : (0 : ℝ) < y := hy
        have hD0 := D_nonneg hτ hx hy'.le
        have hDK : D τ x y ≤ K τ (x - y) := by
          have := K_pos hτ (x + y); rw [D]; linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hD0, mul_comm M]
        exact mul_le_mul hDK (hM y hy'.le) (abs_nonneg _) (K_pos hτ _).le
    _ ≤ ∫ y, M * K τ (x - y) :=
        setIntegral_le_integral (hKi.const_mul M)
          (Eventually.of_forall fun y => mul_nonneg hM0 (K_pos hτ _).le)
    _ = M := by rw [integral_const_mul, hKone, mul_one]


/-- **Gradient bound.** `|∂_x D(τ, x, y)| ≤ (4πτ)^{-1/2} y/τ` for `y ≥ 0`. This follows from the
mean value theorem for `h(s) = s e^{-s²/(4τ)}`, whose derivative `(1 - s²/(2τ)) e^{-s²/(4τ)}` is
bounded by `1`. -/
lemma abs_Dx_le {τ : ℝ} (hτ : 0 < τ) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    |Dx τ x y| ≤ A τ * (y / τ) := by
  set h : ℝ → ℝ := fun s => s * exp (-s ^ 2 / (4 * τ)) with hh
  set h' : ℝ → ℝ := fun s => (1 - s ^ 2 / (2 * τ)) * exp (-s ^ 2 / (4 * τ)) with hh'
  have hτ0 := hτ.ne'
  have hd : ∀ s, HasDerivAt h (h' s) s := fun s => by
    have := (hasDerivAt_id s).mul ((((hasDerivAt_id s).pow 2).neg.div_const (4 * τ)).exp)
    refine this.congr_deriv ?_
    simp only [hh', id, Pi.neg_apply, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp
    ring
  have hb : ∀ s, ‖h' s‖ ≤ 1 := fun s => by
    set u := s ^ 2 / (4 * τ) with hu
    have hu0 : 0 ≤ u := by positivity
    have e1 : s ^ 2 / (2 * τ) = 2 * u := by rw [hu]; field_simp; ring
    have e2 : -s ^ 2 / (4 * τ) = -u := by rw [hu]; ring
    simp only [hh']
    rw [Real.norm_eq_abs, e1, e2, abs_mul, abs_of_pos (exp_pos _), exp_neg,
      ← div_eq_mul_inv, div_le_one (exp_pos u), abs_le]
    have hq := quadratic_le_exp_of_nonneg hu0
    constructor <;> nlinarith [sq_nonneg (u - 1)]
  have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h) (f' := h')
    (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => hb s) (mem_univ (x - y)) (mem_univ (x + y))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show x + y - (x - y) = 2 * y by ring,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * y), one_mul] at hmv
  have hDx : Dx τ x y = A τ / (2 * τ) * (h (x + y) - h (x - y)) := by
    simp only [Dx, Kz, K, hh]; ring
  have hA := A_pos hτ
  rw [hDx, abs_mul, abs_of_pos (by positivity : 0 < A τ / (2 * τ))]
  calc A τ / (2 * τ) * |h (x + y) - h (x - y)| ≤ A τ / (2 * τ) * (2 * y) :=
        mul_le_mul_of_nonneg_left hmv (by positivity)
    _ = A τ * (y / τ) := by field_simp

/-- The gradient of the Dirichlet solution: `|∫_{y>0} ∂_x D(τ, x, y) g(y) dy| ≤ (4πτ)^{-1/2}
τ⁻¹ ∫ |y g(y)|`, uniformly in `x`. -/
theorem abs_integral_Dx_le {g : ℝ → ℝ} (hg1 : IntegrableOn (fun y => y * g y) (Ioi 0))
    {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    |∫ y in Ioi 0, Dx τ x y * g y| ≤ A τ * (1 / τ) * ∫ y in Ioi 0, |y * g y| := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg1.abs.const_mul _) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
  have hy' : (0 : ℝ) < y := hy
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hy']
  calc |Dx τ x y| * |g y| ≤ A τ * (y / τ) * |g y| :=
        mul_le_mul_of_nonneg_right (abs_Dx_le hτ x hy'.le) (abs_nonneg _)
    _ = A τ * (1 / τ) * (y * |g y|) := by ring

/-! ### Gaussian decay -/

lemma D_le_gauss {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    D τ x y ≤ A τ * exp (-(x - y) ^ 2 / (4 * τ)) * (x * y / τ) := by
  rw [D_eq hτ]
  have h2 : 1 - exp (-(x * y / τ)) ≤ x * y / τ := by linarith [add_one_le_exp (-(x * y / τ))]
  exact mul_le_mul_of_nonneg_left h2 (by have := A_pos hτ; positivity)

/-- Completing the square: `a x²/(1 + 4aτ) ≤ (x - y)²/(4τ) + a y²`. -/
lemma gauss_combine {τ a x y : ℝ} (hτ : 0 < τ) (ha : 0 ≤ a) :
    a * x ^ 2 / (1 + 4 * a * τ) ≤ (x - y) ^ 2 / (4 * τ) + a * y ^ 2 := by
  rw [div_le_iff₀ (by positivity)]
  have key : ((x - y) ^ 2 / (4 * τ) + a * y ^ 2) * (1 + 4 * a * τ) - a * x ^ 2 =
      (x - (1 + 4 * a * τ) * y) ^ 2 / (4 * τ) := by
    field_simp; ring
  have : 0 ≤ (x - (1 + 4 * a * τ) * y) ^ 2 / (4 * τ) := by positivity
  linarith

/-- **Gaussian decay of the Dirichlet solution.** If `|g(y)| ≤ B e^{-ay²}` on `[0, ∞)` and
`0 ≤ θ < 1`, then `|heatDir g τ x| ≤ (4πτ)^{-1/2}(x/τ) B c e^{-θ a x²/(1 + 4aτ)}` for `x ≥ 0`, with
`c = ∫_{y>0} y e^{-(1-θ)ay²} dy`. -/
theorem abs_heatDir_le_gauss {g : ℝ → ℝ} {a B θ : ℝ} (ha : 0 < a) (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hB : ∀ y, 0 ≤ y → |g y| ≤ B * exp (-(a * y ^ 2))) {τ x : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) :
    |heatDir g τ x| ≤ A τ * (x / τ) * B * (∫ y in Ioi 0, y * exp (-((1 - θ) * a) * y ^ 2)) *
      exp (-(θ * (a * x ^ 2 / (1 + 4 * a * τ)))) := by
  have hc : 0 < (1 - θ) * a := mul_pos (by linarith) ha
  have hint : IntegrableOn (fun y : ℝ => y * exp (-((1 - θ) * a) * y ^ 2)) (Ioi 0) :=
    (integrable_mul_exp_neg_mul_sq hc).integrableOn
  have hB0 : 0 ≤ B := by
    have := hB 0 le_rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
      exp_zero, mul_one] at this
    linarith [abs_nonneg (g 0)]
  set E := exp (-(θ * (a * x ^ 2 / (1 + 4 * a * τ)))) with hE
  have hA := A_pos hτ
  rw [heatDir, ← Real.norm_eq_abs]
  have e : A τ * (x / τ) * B * (∫ y in Ioi 0, y * exp (-((1 - θ) * a) * y ^ 2)) * E =
      ∫ y in Ioi 0, A τ * (x / τ) * B * E * (y * exp (-((1 - θ) * a) * y ^ 2)) := by
    rw [integral_const_mul]; ring
  rw [e]
  refine norm_integral_le_of_norm_le (hint.const_mul _) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
  have hy' : (0 : ℝ) < y := hy
  have hD0 := D_nonneg hτ hx hy'.le
  have hDle := D_le_gauss hτ x y
  have hgy := hB y hy'.le
  have hcomb := gauss_combine (x := x) (y := y) hτ ha.le
  have hexp : exp (-(x - y) ^ 2 / (4 * τ)) * exp (-(a * y ^ 2)) ≤
      E * exp (-((1 - θ) * a) * y ^ 2) := by
    rw [← exp_add, hE, ← exp_add]
    refine exp_le_exp.mpr ?_
    have hs : 0 ≤ (x - y) ^ 2 / (4 * τ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hcomb hθ0
    have h2 : θ * ((x - y) ^ 2 / (4 * τ)) ≤ (x - y) ^ 2 / (4 * τ) := by nlinarith
    have e1 : -(x - y) ^ 2 / (4 * τ) = -((x - y) ^ 2 / (4 * τ)) := by ring
    rw [e1]
    nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hD0]
  calc D τ x y * |g y|
      ≤ (A τ * exp (-(x - y) ^ 2 / (4 * τ)) * (x * y / τ)) * (B * exp (-(a * y ^ 2))) :=
        mul_le_mul hDle hgy (abs_nonneg _) (by positivity)
    _ = A τ * (x / τ) * B * y * (exp (-(x - y) ^ 2 / (4 * τ)) * exp (-(a * y ^ 2))) := by ring
    _ ≤ A τ * (x / τ) * B * y * (E * exp (-((1 - θ) * a) * y ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = A τ * (x / τ) * B * E * (y * exp (-((1 - θ) * a) * y ^ 2)) := by ring


/-! ### The Dirichlet solution solves the heat equation -/

/-- `∂_x heatDir g τ x = ∫_{y>0} D_x(τ, x, y) g(y) dy`. -/
theorem hasDerivAt_heatDir_x {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ y, 0 ≤ y → |g y| ≤ M) {τ : ℝ} (hτ : 0 < τ) (x₀ : ℝ) :
    HasDerivAt (heatDir g τ) (∫ y in Ioi 0, Dx τ x₀ y * g y) x₀ := by
  have hs : Ioo (x₀ - 1) (x₀ + 1) ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hR : ∀ x ∈ Ioo (x₀ - 1) (x₀ + 1), |x| ≤ |x₀| + 1 := fun x hx => by
    rw [abs_le]; constructor <;> linarith [neg_abs_le x₀, le_abs_self x₀, hx.1, hx.2]
  have hmem : x₀ ∈ Ioo (x₀ - 1) (x₀ + 1) := ⟨by linarith, by linarith⟩
  exact hasDerivAt_integral_Ioi (k := fun x y => D τ x y) (k' := fun x y => Dx τ x y)
    (B := Bnd τ τ (|x₀| + 1)) hs (integrable_Bnd hτ) (fun x => continuous_D _ _)
    (continuous_Dx _ _) (fun y => (D_bound hτ le_rfl le_rfl (hR x₀ hmem) y).1)
    (fun x hx y => (D_bound hτ le_rfl le_rfl (hR x hx) y).2.1)
    (fun x _ y => (hasDerivAt_D_x hτ (hasDerivAt_id x) y).congr_deriv (by simp)) hg hM

/-- `∂_x² heatDir g τ x = ∫_{y>0} D_xx(τ, x, y) g(y) dy`. -/
theorem hasDerivAt_heatDir_xx {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ y, 0 ≤ y → |g y| ≤ M) {τ : ℝ} (hτ : 0 < τ) (x₀ : ℝ) :
    HasDerivAt (fun x => ∫ y in Ioi 0, Dx τ x y * g y) (∫ y in Ioi 0, Dxx τ x₀ y * g y) x₀ := by
  have hs : Ioo (x₀ - 1) (x₀ + 1) ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hR : ∀ x ∈ Ioo (x₀ - 1) (x₀ + 1), |x| ≤ |x₀| + 1 := fun x hx => by
    rw [abs_le]; constructor <;> linarith [neg_abs_le x₀, le_abs_self x₀, hx.1, hx.2]
  have hmem : x₀ ∈ Ioo (x₀ - 1) (x₀ + 1) := ⟨by linarith, by linarith⟩
  exact hasDerivAt_integral_Ioi (k := fun x y => Dx τ x y) (k' := fun x y => Dxx τ x y)
    (B := Bnd τ τ (|x₀| + 1)) hs (integrable_Bnd hτ) (fun x => continuous_Dx _ _)
    (continuous_Dxx _ _) (fun y => (D_bound hτ le_rfl le_rfl (hR x₀ hmem) y).2.1)
    (fun x hx y => (D_bound hτ le_rfl le_rfl (hR x hx) y).2.2)
    (fun x _ y => (hasDerivAt_Dx_x hτ (hasDerivAt_id x) y).congr_deriv (by simp)) hg hM

/-- **The heat equation.** `∂_τ heatDir g τ x = ∫_{y>0} D_xx(τ, x, y) g(y) dy = ∂_x² heatDir g τ
    x`. -/
theorem hasDerivAt_heatDir_t {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ y, 0 ≤ y → |g y| ≤ M) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (x : ℝ) :
    HasDerivAt (fun τ => heatDir g τ x) (∫ y in Ioi 0, Dxx τ₀ x y * g y) τ₀ := by
  have hs : Ioo (τ₀ / 2) (2 * τ₀) ∈ 𝓝 τ₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hmem : τ₀ ∈ Ioo (τ₀ / 2) (2 * τ₀) := ⟨by linarith, by linarith⟩
  have ha : 0 < τ₀ / 2 := by positivity
  exact hasDerivAt_integral_Ioi (k := fun τ y => D τ x y) (k' := fun τ y => Dxx τ x y)
    (B := Bnd (τ₀ / 2) (2 * τ₀) |x|) hs (integrable_Bnd (by positivity))
    (fun τ => continuous_D _ _) (continuous_Dxx _ _)
    (fun y => (D_bound ha hmem.1.le hmem.2.le le_rfl y).1)
    (fun τ hτ y => (D_bound ha hτ.1.le hτ.2.le le_rfl y).2.2)
    (fun τ hτ y => (hasDerivAt_D_comp (hasDerivAt_id τ) (hasDerivAt_const τ x)
      (ha.trans hτ.1) y).congr_deriv (by simp)) hg hM

end Nanofluid.Heat
