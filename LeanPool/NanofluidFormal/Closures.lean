/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
Formalization of `paper/main.tex`, Section 4 ("Conductivity closures, orientation and
shape rankings").

All closures are written for the ratio `k_nf / k_f`, with
`r = k_p / k_f` (particle), `g = k_l / k_f` (nanolayer), `α = 1 + h/(2a)`, `β = 1 + h/a`,
and `φ` the volume fraction.  Every closure considered is a ratio of two affine functions of
`φ`, so dilute coefficients are derivatives of such ratios at `φ = 0`.
-/

@[expose] public section

open Filter Topology

namespace Nanofluid.Closures

/-! ### Ratios of affine functions -/

/-- Value and derivative at `0` of `φ ↦ (n₀ + n₁φ)/(d₀ + d₁φ)`. -/
lemma hasDerivAt_affine_div (n₀ n₁ d₀ d₁ : ℝ) (hd : d₀ ≠ 0) :
    HasDerivAt (fun φ : ℝ => (n₀ + n₁ * φ) / (d₀ + d₁ * φ)) ((n₁ * d₀ - n₀ * d₁) / d₀ ^ 2) 0 := by
  have hN : HasDerivAt (fun φ : ℝ => n₀ + n₁ * φ) n₁ 0 := by
    have := (hasDerivAt_const (0 : ℝ) n₀).add ((hasDerivAt_id (0 : ℝ)).const_mul n₁)
    convert this using 1
    · funext x; simp
    · ring
  have hD : HasDerivAt (fun φ : ℝ => d₀ + d₁ * φ) d₁ 0 := by
    have := (hasDerivAt_const (0 : ℝ) d₀).add ((hasDerivAt_id (0 : ℝ)).const_mul d₁)
    convert this using 1
    · funext x; simp
    · ring
  have h := hN.div hD (by simpa using hd)
  convert h using 1
  simp

lemma continuousAt_affine_div (n₀ n₁ d₀ d₁ : ℝ) (hd : d₀ ≠ 0) :
    ContinuousAt (fun φ : ℝ => (n₀ + n₁ * φ) / (d₀ + d₁ * φ)) 0 :=
  (hasDerivAt_affine_div n₀ n₁ d₀ d₁ hd).continuousAt

/-! ### The printed and corrected layered-sphere closure, Eq. (4.1) -/

/-- The layered-sphere (Leong–Murshed) closure of Eq. (4.1) with denominator exponent `p`;
`p = 2` is the form printed in Sandeep et al. (2026), `p = 3` the corrected form. -/
noncomputable def murshedSphere (p : ℕ) (r g α β φ : ℝ) : ℝ :=
  (g * φ * (r - g) * (2 * α ^ 3 - β ^ 3 + 1) + ((g - 1) * φ * β ^ 3 + 1) * α ^ 3 * (r + 2 * g)) /
    (α ^ p * (r + 2 * g) - (α ^ 3 + β ^ 3 - 1) * (r - g) * φ)

/-- The layered-sphere closure in affine-ratio form. -/
lemma murshedSphere_eq (p : ℕ) (r g α β : ℝ) :
    murshedSphere p r g α β = fun φ =>
      (α ^ 3 * (r + 2 * g) +
          (g * (r - g) * (2 * α ^ 3 - β ^ 3 + 1) + (g - 1) * β ^ 3 * α ^ 3 * (r + 2 * g)) * φ) /
        (α ^ p * (r + 2 * g) + (-((α ^ 3 + β ^ 3 - 1) * (r - g))) * φ) := by
  funext φ
  simp only [murshedSphere]
  congr 1 <;> ring

lemma murshedSphere_zero (p : ℕ) (r g α β : ℝ) :
    murshedSphere p r g α β 0 = α ^ 3 * (r + 2 * g) / (α ^ p * (r + 2 * g)) := by
  simp [murshedSphere]

lemma continuousAt_murshedSphere (p : ℕ) {r g α β : ℝ} (hα : α ≠ 0) (hrg : r + 2 * g ≠ 0) :
    ContinuousAt (murshedSphere p r g α β) 0 := by
  rw [murshedSphere_eq]
  exact continuousAt_affine_div _ _ _ _ (mul_ne_zero (pow_ne_zero p hα) hrg)

/-- **Observation 1 (printed closure), limit part.** As `φ → 0` the printed closure (`p = 2`)
tends to `α = 1 + h/(2a)` instead of the base-fluid value `1`. -/
theorem printed_closure_limit {r g α β : ℝ} (hα : α ≠ 0) (hrg : r + 2 * g ≠ 0) :
    Tendsto (murshedSphere 2 r g α β) (𝓝[≠] 0) (𝓝 α) := by
  have h := (continuousAt_murshedSphere 2 (β := β) hα hrg).tendsto
  rw [murshedSphere_zero] at h
  have : α ^ 3 * (r + 2 * g) / (α ^ 2 * (r + 2 * g)) = α := by
    field_simp
  rw [this] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **Observation 1, corrected form.** With `p = 3` the limit `φ → 0` is `1`. -/
theorem corrected_closure_limit {r g α β : ℝ} (hα : α ≠ 0) (hrg : r + 2 * g ≠ 0) :
    Tendsto (murshedSphere 3 r g α β) (𝓝[≠] 0) (𝓝 1) := by
  have h := (continuousAt_murshedSphere 3 (β := β) hα hrg).tendsto
  rw [murshedSphere_zero] at h
  have : α ^ 3 * (r + 2 * g) / (α ^ 3 * (r + 2 * g)) = 1 := by
    field_simp
  rw [this] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- Homogeneity of degree one: written in the dimensional conductivities `k_p, k_l, k_f`, the
closure `k_f · murshedSphere (k_p/k_f) (k_l/k_f)` scales linearly when all three conductivities
are multiplied by `t ≠ 0` (Observation 1). -/
theorem murshedSphere_homogeneous (p : ℕ) (kp kl kf α β φ t : ℝ) (ht : t ≠ 0) :
    (t * kf) * murshedSphere p ((t * kp) / (t * kf)) ((t * kl) / (t * kf)) α β φ =
      t * (kf * murshedSphere p (kp / kf) (kl / kf) α β φ) := by
  rw [mul_div_mul_left _ _ ht, mul_div_mul_left _ _ ht]; ring

/-- **Observation 1, first-order ratio.** Near `φ = 0`,
`(printed)/(corrected) = α + c φ + o(φ)` with `c = (α³+β³-1)(r-g)(α-1)/(α²(r+2g))`.
Since `α - 1 = h/(2a)`, the first-order coefficient is `O(h/a)`, i.e. the ratio is
`α + O(φ h / a)`. -/
theorem printed_over_corrected_hasDerivAt {r g α β : ℝ} (hα : α ≠ 0) (hrg : r + 2 * g ≠ 0) :
    HasDerivAt (fun φ => murshedSphere 2 r g α β φ / murshedSphere 3 r g α β φ)
      ((α ^ 3 + β ^ 3 - 1) * (r - g) * (α - 1) / (α ^ 2 * (r + 2 * g))) 0 ∧
    murshedSphere 2 r g α β 0 / murshedSphere 3 r g α β 0 = α := by
  set X := (α ^ 3 + β ^ 3 - 1) * (r - g) with hX
  set num : ℝ → ℝ := fun φ =>
    g * φ * (r - g) * (2 * α ^ 3 - β ^ 3 + 1) + ((g - 1) * φ * β ^ 3 + 1) * α ^ 3 * (r + 2 * g)
    with hnum
  have hnum0 : num 0 ≠ 0 := by simp [num, hα, hrg]
  have hnumc : ContinuousAt num 0 := by
    have : num = fun φ => α ^ 3 * (r + 2 * g) +
        (g * (r - g) * (2 * α ^ 3 - β ^ 3 + 1) + (g - 1) * β ^ 3 * α ^ 3 * (r + 2 * g)) * φ := by
      funext φ; simp only [num]; ring
    rw [this]
    exact (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
  -- near `0` the numerators cancel and the ratio is a ratio of the two denominators
  have hev : (fun φ => murshedSphere 2 r g α β φ / murshedSphere 3 r g α β φ) =ᶠ[𝓝 0]
      fun φ => (α ^ 3 * (r + 2 * g) + (-X) * φ) / (α ^ 2 * (r + 2 * g) + (-X) * φ) := by
    filter_upwards [hnumc.eventually_ne hnum0] with φ hφ
    simp only [murshedSphere]
    rw [show g * φ * (r - g) * (2 * α ^ 3 - β ^ 3 + 1) +
        ((g - 1) * φ * β ^ 3 + 1) * α ^ 3 * (r + 2 * g) = num φ from rfl,
      div_div_div_cancel_left' _ _ hφ]
    congr 1 <;> ring
  have hd2 : α ^ 2 * (r + 2 * g) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hα) hrg
  refine ⟨?_, ?_⟩
  · refine ((hasDerivAt_affine_div _ _ _ _ hd2).congr_of_eventuallyEq hev).congr_deriv ?_
    field_simp
    ring
  · rw [murshedSphere_zero, murshedSphere_zero]
    field_simp

/-! ### Dilute coefficients (Observations 2 and 3) -/

/-- General dilute coefficient of the corrected layered-sphere closure:
`k_nf/k_f = 1 + C φ + o(φ)` with
`C = β³(g-1) + (r-g)(g(2α³-β³+1) + α³+β³-1)/(α³(r+2g))`. -/
theorem murshedSphere_dilute {r g α β : ℝ} (hα : α ≠ 0) (hrg : r + 2 * g ≠ 0) :
    murshedSphere 3 r g α β 0 = 1 ∧
    HasDerivAt (murshedSphere 3 r g α β)
      (β ^ 3 * (g - 1) + (r - g) * (g * (2 * α ^ 3 - β ^ 3 + 1) + α ^ 3 + β ^ 3 - 1) /
        (α ^ 3 * (r + 2 * g))) 0 := by
  have hd : α ^ 3 * (r + 2 * g) ≠ 0 := mul_ne_zero (pow_ne_zero 3 hα) hrg
  refine ⟨by rw [murshedSphere_zero]; field_simp, ?_⟩
  rw [murshedSphere_eq]
  refine (hasDerivAt_affine_div _ _ _ _ hd).congr_deriv ?_
  rw [eq_comm, add_div' _ _ _ hd, div_eq_div_iff hd (pow_ne_zero 2 hd)]
  ring

/-- **Observation 2 (zero layer thickness).** At `h = 0` (`α = β = 1`) the corrected closure has
dilute coefficient `3g(r-1)/(r+2g)`. -/
theorem murshedSphere_dilute_h0 {r g : ℝ} (hrg : r + 2 * g ≠ 0) :
    HasDerivAt (murshedSphere 3 r g 1 1) (3 * g * (r - 1) / (r + 2 * g)) 0 := by
  refine (murshedSphere_dilute (α := 1) (β := 1) one_ne_zero hrg).2.congr_deriv ?_
  simp only [one_pow, one_mul]
  rw [add_div' _ _ _ hrg, div_eq_div_iff hrg hrg]
  ring

/-- Maxwell's closure for spheres. -/
noncomputable def maxwell (r φ : ℝ) : ℝ := (r + 2 + 2 * φ * (r - 1)) / (r + 2 - φ * (r - 1))

/-- Maxwell's dilute coefficient is `3(r-1)/(r+2)`. -/
theorem maxwell_dilute {r : ℝ} (hr : r + 2 ≠ 0) :
    maxwell r 0 = 1 ∧ HasDerivAt (maxwell r) (3 * (r - 1) / (r + 2)) 0 := by
  refine ⟨by simp [maxwell, hr], ?_⟩
  have : maxwell r = fun φ => ((r + 2) + (2 * (r - 1)) * φ) / ((r + 2) + (-(r - 1)) * φ) := by
    funext φ; simp only [maxwell]; congr 1 <;> ring
  rw [this]
  refine (hasDerivAt_affine_div _ _ _ _ hr).congr_deriv ?_
  field_simp
  ring

/-- **Observation 2, comparison with Maxwell.** For `r ≠ 1` (and positive conductivity ratios)
the zero-thickness dilute coefficient `3g(r-1)/(r+2g)` equals Maxwell's `3(r-1)/(r+2)` iff
`g = 1`. -/
theorem dilute_h0_eq_maxwell_iff {r g : ℝ} (hr : 0 < r) (hg : 0 < g) (hr1 : r ≠ 1) :
    3 * g * (r - 1) / (r + 2 * g) = 3 * (r - 1) / (r + 2) ↔ g = 1 := by
  have h1 : r + 2 * g ≠ 0 := by positivity
  have h2 : r + 2 ≠ 0 := by positivity
  have h3 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  rw [div_eq_div_iff h1 h2]
  constructor
  · intro h
    have h4 : (r - 1) * (3 * r * (g - 1)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 h3
    · rcases mul_eq_zero.mp h5 with h6 | h6
      · exact absurd h6 (by positivity)
      · linarith
  · rintro rfl; ring

/-- The ratio `g(r+2)/(r+2g)` quoted after Observation 2 is `2.24` (to two decimals) for
`g = 3`, `r = 9.79`. -/
theorem dilute_ratio_value : |(3 : ℝ) * (9.79 + 2) / (9.79 + 2 * 3) - 2.24| < 0.005 := by
  rw [abs_lt]; constructor <;> norm_num

/-- The layered-cylinder (2-D) closure of Sandeep et al. (2026), Eq. (2). -/
noncomputable def murshedCylinder (r g α β φ : ℝ) : ℝ :=
  (φ * (r - g) * g * (α ^ 2 - β ^ 2 + 1) + (r + g) * α ^ 2 * (φ * β ^ 2 * (g - 1) + 1)) /
    ((r + g) * α ^ 2 - (r - g) * φ * (α ^ 2 + β ^ 2 - 1))

/-- Rayleigh's two-dimensional closure for parallel cylinders, heat flow normal to the axes. -/
noncomputable def rayleigh2D (r φ : ℝ) : ℝ := (r + 1 + φ * (r - 1)) / (r + 1 - φ * (r - 1))

/-- **Observation 3 (cylindrical closure).** At `h = 0`, `g = 1` the cylindrical closure is
exactly Rayleigh's two-dimensional result. -/
theorem murshedCylinder_h0_g1 (r φ : ℝ) : murshedCylinder r 1 1 1 φ = rayleigh2D r φ := by
  simp only [murshedCylinder, rayleigh2D]
  congr 1 <;> ring

/-- **Observation 3, dilute coefficient.** At `h = 0` the cylindrical closure has dilute
coefficient `2g(r-1)/(r+g)`. -/
theorem murshedCylinder_dilute_h0 {r g : ℝ} (hrg : r + g ≠ 0) :
    murshedCylinder r g 1 1 0 = 1 ∧
    HasDerivAt (murshedCylinder r g 1 1) (2 * g * (r - 1) / (r + g)) 0 := by
  refine ⟨by simp [murshedCylinder, hrg], ?_⟩
  have : murshedCylinder r g 1 1 = fun φ =>
      ((r + g) + ((r - g) * g + (r + g) * (g - 1)) * φ) / ((r + g) + (-(r - g)) * φ) := by
    funext φ; simp only [murshedCylinder]; congr 1 <;> ring
  rw [this]
  refine (hasDerivAt_affine_div _ _ _ _ hrg).congr_deriv ?_
  field_simp
  ring

/-! ### Orientation at dilute order, Eq. (4.2) -/

/-- Dilute coefficient of uncoated long cylinders with orientation parameter
`t = ⟨cos² θ⟩` (mixture of axial coefficient `r - 1` and transverse coefficient
`2(r-1)/(r+1)`). -/
noncomputable def cylCoeff (r t : ℝ) : ℝ := t * (r - 1) + (1 - t) * (2 * (r - 1) / (r + 1))

/-- Maxwell's (sphere) dilute coefficient. -/
noncomputable def sphCoeff (r : ℝ) : ℝ := 3 * (r - 1) / (r + 2)

lemma sphCoeff_sub_cylCoeff {r t : ℝ} (hr : 1 < r) :
    sphCoeff r - cylCoeff r t = (r - 1) ^ 2 / ((r + 1) * (r + 2)) * (1 - t * (r + 2)) := by
  have h1 : r + 1 ≠ 0 := by linarith
  have h2 : r + 2 ≠ 0 := by linarith
  unfold cylCoeff sphCoeff
  field_simp
  ring

/-- **Eq. (4.2) (orientation threshold).** For `r > 1`, long uncoated cylinders rank below
spheres at dilute order iff `⟨cos² θ⟩ < 1/(r+2)`. -/
theorem cylCoeff_lt_sphCoeff_iff {r t : ℝ} (hr : 1 < r) :
    cylCoeff r t < sphCoeff r ↔ t < 1 / (r + 2) := by
  have h2 : 0 < r + 2 := by linarith
  have hpos : 0 < (r - 1) ^ 2 / ((r + 1) * (r + 2)) := by
    have : 0 < r - 1 := by linarith
    have : 0 < r + 1 := by linarith
    positivity
  rw [← sub_pos, sphCoeff_sub_cylCoeff hr, lt_div_iff₀ h2]
  constructor
  · intro h
    have := (pos_iff_pos_of_mul_pos h).mp hpos
    linarith
  · intro h
    exact mul_pos hpos (by linarith)

/-- Equality case of Eq. (4.2): the coefficients coincide exactly at `t = 1/(r+2)`. -/
theorem cylCoeff_eq_sphCoeff_iff {r t : ℝ} (hr : 1 < r) :
    cylCoeff r t = sphCoeff r ↔ t = 1 / (r + 2) := by
  have h2 : 0 < r + 2 := by linarith
  have hpos : (r - 1) ^ 2 / ((r + 1) * (r + 2)) ≠ 0 := by
    have : 0 < r - 1 := by linarith
    have : 0 < r + 1 := by linarith
    positivity
  rw [eq_comm, ← sub_eq_zero, sphCoeff_sub_cylCoeff hr, eq_div_iff h2.ne']
  constructor
  · intro h
    have := (mul_eq_zero.mp h).resolve_left hpos
    linarith
  · intro h; rw [h]; ring

/-- Heat flow normal to aligned axes (`t = 0`) always ranks below the sphere. -/
theorem aligned_below_sphere {r : ℝ} (hr : 1 < r) : cylCoeff r 0 < sphCoeff r := by
  rw [cylCoeff_lt_sphCoeff_iff hr]
  have : 0 < r + 2 := by linarith
  positivity

/-- An isotropic orientation distribution (`t = 1/3`) always ranks above the sphere. -/
theorem isotropic_above_sphere {r : ℝ} (hr : 1 < r) : sphCoeff r < cylCoeff r (1 / 3) := by
  have h := sphCoeff_sub_cylCoeff (t := 1 / 3) hr
  have hpos : 0 < (r - 1) ^ 2 / ((r + 1) * (r + 2)) := by
    have : 0 < r - 1 := by linarith
    have : 0 < r + 1 := by linarith
    positivity
  have : (r - 1) ^ 2 / ((r + 1) * (r + 2)) * (1 - 1 / 3 * (r + 2)) < 0 :=
    mul_neg_of_pos_of_neg hpos (by linarith)
  linarith

/-- For the magnetite–water ratio `r = 9.79` the orientation threshold is `t = 0.085`
(to three decimals). -/
theorem threshold_value : |1 / ((9.79 : ℝ) + 2) - 0.085| < 0.0005 := by
  rw [abs_lt]; constructor <;> norm_num

/-! ### Coated particles -/

/-- Equivalent conductivity of a core (`r`) with shell (`g`), outer/inner radius `β`
(single coated sphere). -/
noncomputable def coatedSphereEquiv (r g β : ℝ) : ℝ :=
  g * ((r + 2 * g) + 2 * (1 / β ^ 3) * (r - g)) / ((r + 2 * g) - (1 / β ^ 3) * (r - g))

/-- Maxwell's closure applied to the complex (coated) particle at volume fraction `φ β³`. -/
noncomputable def maxwellCoatedSphere (r g β φ : ℝ) : ℝ :=
  maxwell (coatedSphereEquiv r g β) (φ * β ^ 3)

/-- The coated-sphere closure loses all layer influence when `g = 1` (the layer is fluid): it
reduces to Maxwell's closure for the bare core (remark after Observation 2). -/
theorem maxwellCoatedSphere_g1 {r β φ : ℝ} (hβ : β ≠ 0)
    (hQ : (r + 2 * 1) - (1 / β ^ 3) * (r - 1) ≠ 0) :
    maxwellCoatedSphere r 1 β φ = maxwell r φ := by
  unfold maxwellCoatedSphere maxwell coatedSphereEquiv
  set Q := (r + 2 * 1) - (1 / β ^ 3) * (r - 1) with hQdef
  have hβ3 : β ^ 3 ≠ 0 := pow_ne_zero 3 hβ
  set ke := 1 * ((r + 2 * 1) + 2 * (1 / β ^ 3) * (r - 1)) / Q with hkedef
  have hke : ke * Q = 1 * ((r + 2 * 1) + 2 * (1 / β ^ 3) * (r - 1)) := by
    rw [hkedef]; exact div_mul_cancel₀ _ hQ
  have hc : β ^ 3 * (1 / β ^ 3) = 1 := mul_one_div_cancel hβ3
  have e1 : ke + 2 + 2 * (φ * β ^ 3) * (ke - 1) = 3 * (r + 2 + 2 * φ * (r - 1)) / Q := by
    rw [eq_div_iff hQ]
    linear_combination (1 + 2 * (φ * β ^ 3)) * hke + (2 - 2 * (φ * β ^ 3)) * hQdef +
      6 * φ * (r - 1) * hc
  have e2 : ke + 2 - φ * β ^ 3 * (ke - 1) = 3 * (r + 2 - φ * (r - 1)) / Q := by
    rw [eq_div_iff hQ]
    linear_combination (1 - φ * β ^ 3) * hke + (2 + φ * β ^ 3) * hQdef -
      3 * φ * (r - 1) * hc
  rw [e1, e2, div_div_div_cancel_right₀ hQ, mul_div_mul_left _ _ three_ne_zero]

/-- The coated-sphere closure also loses all layer influence when `h = 0` (`β = 1`). -/
theorem coatedSphereEquiv_h0 {r g : ℝ} (hg : g ≠ 0) : coatedSphereEquiv r g 1 = r := by
  unfold coatedSphereEquiv
  have : r + 2 * g - 1 / 1 ^ 3 * (r - g) = 3 * g := by ring
  rw [this, div_eq_iff (mul_ne_zero three_ne_zero hg)]
  ring

/-- The counterexample after Eq. (4.2): with coatings at fixed core fraction no universal
ranking holds. For `r = g = 2`, `h/a = 1/2` (`β = 3/2`) the coated sphere has dilute
coefficient `3β³(k_e-1)/(k_e+2) = 81/32 ≈ 2.53` while coated random cylinders have
`β²((k_a-1) + 4(k_t-1)/(k_t+1))/3 = 7/4 = 1.75`. (With `r = g` the equivalent core-shell
conductivities all equal `2`.) -/
theorem coated_counterexample :
    coatedSphereEquiv 2 2 (3 / 2) = 2 ∧
    3 * (3 / 2 : ℝ) ^ 3 * (2 - 1) / (2 + 2) = 81 / 32 ∧
    (3 / 2 : ℝ) ^ 2 * ((2 - 1) + 4 * (2 - 1) / (2 + 1)) / 3 = 7 / 4 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  unfold coatedSphereEquiv
  norm_num

end Nanofluid.Closures
