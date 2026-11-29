/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.Upstream.SturmPicone
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Picone's inequality: positivity of the Sturm–Liouville quadratic form

Let `(φ, Φ)` solve `(P φ')' + Q φ = 0` on `[a, b]` (quasi-derivative form, `ODE.IsSturmSolOn`),
with `P > 0` and `P`, `Q` continuous. Suppose `φ > 0` on `(a, b)`; `φ` may vanish at `a` or `b`.

* `ODE.integral_quadratic_nonneg` (**Picone's inequality**; Jacobi's condition in the calculus of
  variations): for every `C¹` function `G` with `G(a) = G(b) = 0`,
  `0 ≤ ∫ₐᵇ (P G'² - Q G²)`.

Equivalently, the Dirichlet form `∫ (P G'² - Q G²)` is nonnegative on an interval where the
equation has a positive solution. This is the variational form of Sturm's theory. It gives
spectral-gap (Poincaré-type) inequalities: if `(P φ')' + λ ρ φ = 0` has a positive solution, then
`∫ P G'² ≥ λ ∫ ρ G²`.

## Proof

On `(a, b)` we have Picone's identity
`P G'² - Q G² = P (G' - G Φ / (P φ))² + (G² Φ / φ)'`.
Hence `K(t) = ∫ₐᵗ (P G'² - Q G²) - G(t)² Φ(t) / φ(t)` is monotone on `(a, b)`. As `t → a⁺`,
`K(t) → 0`. As `t → b⁻`, `K(t) → ∫ₐᵇ (P G'² - Q G²)`. At an endpoint where `φ` vanishes, the
boundary term still tends to `0`, since `G / φ` has a finite limit
(`ODE.tendsto_div_of_hasDerivWithinAt`).
No improper integrals are needed.

## References

* M. Picone, *Sui valori eccezionali di un parametro da cui dipende un'equazione differenziale
  lineare ordinaria del second'ordine*, Ann. Sc. Norm. Super. Pisa 11 (1909)
* [P. Hartman, *Ordinary Differential Equations*, Chapter XI][hartman2002]
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace ODE

variable {P Q φ Φ G G' : ℝ → ℝ} {a b : ℝ}

/-- The boundary term `G² Φ / φ` tends to `0` at an endpoint where `G` vanishes. -/
theorem tendsto_boundary_term (hab : a < b) (hP : ∀ t ∈ Icc a b, 0 < P t)
    (hPc : ContinuousOn P (Icc a b)) (hQc : ContinuousOn Q (Icc a b))
    (hφ : IsSturmSolOn P Q (Icc a b) φ Φ) (hφpos : ∀ t ∈ Ioo a b, 0 < φ t)
    (hG : ∀ t ∈ Icc a b, HasDerivWithinAt G (G' t) (Icc a b) t) {x : ℝ} (hx : x ∈ Icc a b)
    (hxs : x ∉ Ioo a b) (hGx : G x = 0) :
    Tendsto (fun t => G t ^ 2 * Φ t / φ t) (𝓝[Ioo a b] x) (𝓝 0) := by
  have hcont : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc a b) →
      Tendsto f (𝓝[Ioo a b] x) (𝓝 (f x)) := fun hf => (hf x hx).mono Ioo_subset_Icc_self
  have hGc : ContinuousOn G (Icc a b) := fun t ht => (hG t ht).continuousWithinAt
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun t => G t / φ t) (𝓝[Ioo a b] x) (𝓝 L) := by
    rcases eq_or_ne (φ x) 0 with hφx | hφx
    · have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
      have hΦx : Φ x ≠ 0 := hφ.quasiDeriv_ne_zero (fun t ht => (hP t ht).ne') hPc hQc
        ⟨_, Ioo_subset_Icc_self hmid, (hφpos _ hmid).ne'⟩ hx hφx
      exact ⟨_, tendsto_div_of_hasDerivWithinAt hxs ((hG x hx).mono Ioo_subset_Icc_self)
        ((hφ x hx).1.mono Ioo_subset_Icc_self) hGx hφx (div_ne_zero hΦx (hP x hx).ne')⟩
    · exact ⟨_, (hcont hGc).div (hcont hφ.continuousOn.1) hφx⟩
  have h := ((hcont hGc).mul hL).mul (hcont hφ.continuousOn.2)
  rw [hGx, zero_mul, zero_mul] at h
  exact h.congr fun t => by ring

/-- **Picone's inequality.** If `(P φ')' + Q φ = 0` has a solution `φ > 0` on `(a, b)`, with
`P > 0` and `P`, `Q` continuous on `[a, b]`, then `∫ₐᵇ (P G'² - Q G²) ≥ 0` for every `C¹`
function `G` with `G(a) = G(b) = 0`. -/
theorem integral_quadratic_nonneg (hab : a < b) (hP : ∀ t ∈ Icc a b, 0 < P t)
    (hPc : ContinuousOn P (Icc a b)) (hQc : ContinuousOn Q (Icc a b))
    (hφ : IsSturmSolOn P Q (Icc a b) φ Φ) (hφpos : ∀ t ∈ Ioo a b, 0 < φ t)
    (hG : ∀ t ∈ Icc a b, HasDerivWithinAt G (G' t) (Icc a b) t)
    (hG'c : ContinuousOn G' (Icc a b)) (hGa : G a = 0) (hGb : G b = 0) :
    0 ≤ ∫ t in a..b, (P t * G' t ^ 2 - Q t * G t ^ 2) := by
  have hGc : ContinuousOn G (Icc a b) := fun t ht => (hG t ht).continuousWithinAt
  set f : ℝ → ℝ := fun t => P t * G' t ^ 2 - Q t * G t ^ 2 with hf
  have hfc : ContinuousOn f (Icc a b) := (hPc.mul (hG'c.pow 2)).sub (hQc.mul (hGc.pow 2))
  set K : ℝ → ℝ := fun t => (∫ s in a..t, f s) - G t ^ 2 * Φ t / φ t with hK
  have hIcc : ∀ {t}, t ∈ Ioo a b → Icc a b ∈ 𝓝 t := fun ht => Icc_mem_nhds ht.1 ht.2
  -- Picone's identity: `K' = P (G' - G Φ / (P φ))² ≥ 0`
  have hKd : ∀ t ∈ Ioo a b,
      HasDerivAt K (P t * (G' t - G t * Φ t / (P t * φ t)) ^ 2) t := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    have hPt := (hP t htI).ne'
    have hφt := (hφpos t ht).ne'
    have hprim : HasDerivAt (fun u => ∫ s in a..u, f s) (f t) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hfc.mono (Icc_subset_Icc le_rfl htI.2)).intervalIntegrable_of_Icc htI.1)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hfc.mono Ioo_subset_Icc_self) t ht)
        (hfc.continuousAt (hIcc ht))
    have hGd := (hG t htI).hasDerivAt (hIcc ht)
    have hφd := (hφ t htI).1.hasDerivAt (hIcc ht)
    have hΦd := (hφ t htI).2.hasDerivAt (hIcc ht)
    refine (hprim.sub (((hGd.pow 2).mul hΦd).div hφd hφt)).congr_deriv ?_
    simp only [hf, Pi.pow_apply, Pi.mul_apply]
    field_simp
    ring
  have hmono : MonotoneOn K (Ioo a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo a b)
      (fun t ht => (hKd t ht).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]; exact fun t ht => (hKd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro t ht
      rw [(hKd t ht).deriv]
      exact mul_nonneg (hP t (Ioo_subset_Icc_self ht)).le (sq_nonneg _)
  -- limits at the endpoints
  have hprimc : ContinuousOn (fun x => ∫ s in a..x, f s) (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b) (μ := volume)
      (f := f) (by rw [uIcc_of_le hab.le]; exact hfc.integrableOn_Icc)
    rwa [uIcc_of_le hab.le] at this
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have hlima : Tendsto K (𝓝[Ioo a b] a) (𝓝 0) := by
    have h1 := ((hprimc a ha).mono (Ioo_subset_Icc_self (a := a) (b := b))).tendsto
    simp only [intervalIntegral.integral_same] at h1
    have h2 := tendsto_boundary_term hab hP hPc hQc hφ hφpos hG ha (fun h => lt_irrefl a h.1) hGa
    simpa using h1.sub h2
  have hlimb : Tendsto K (𝓝[Ioo a b] b) (𝓝 (∫ s in a..b, f s)) := by
    have h1 := ((hprimc b hb).mono (Ioo_subset_Icc_self (a := a) (b := b))).tendsto
    have h2 := tendsto_boundary_term hab hP hPc hQc hφ hφpos hG hb (fun h => lt_irrefl b h.2) hGb
    simpa using h1.sub h2
  -- compare at the midpoint
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have := left_nhdsWithin_Ioo_neBot hab
  have := right_nhdsWithin_Ioo_neBot hab
  have h0 : 0 ≤ K ((a + b) / 2) := by
    refine le_of_tendsto hlima ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hmid.1)]
      with s hs hst
    exact hmono hs hmid (le_of_lt hst)
  have h1 : K ((a + b) / 2) ≤ ∫ s in a..b, f s := by
    refine ge_of_tendsto hlimb ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hmid.2)]
      with s hs hst
    exact hmono hmid hs (le_of_lt hst)
  exact h0.trans h1

end ODE
