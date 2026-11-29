/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.Upstream.Sturm

/-!
# The Sturm–Picone comparison theorem

Let `(u, U)` solve `(P₁ u')' + Q₁ u = 0` and `(v, V)` solve `(P₂ v')' + Q₂ v = 0` on `[a, b]`
(in the quasi-derivative form of `ODE.IsSturmSolOn`). Assume `P₁ ≥ P₂ > 0` and `Q₁ ≤ Q₂`.

* `ODE.sturm_picone` (**Sturm–Picone theorem**): if `a < b` are consecutive zeros of `u`, then `v`
  vanishes in `(a, b)` or `v` is a constant multiple of `u`.

This generalizes `ODE.sturm_comparison` (the case `P₁ = P₂`). Only `P₂` and `Q₂` need to be
continuous; `P₁` and `Q₁` are arbitrary.

## Proof

Where `v ≠ 0`, the *Picone function* `Φ = u U - u² V / v` satisfies Picone's identity
`Φ' = (Q₂ - Q₁) u² + (U - u V / v)² / P₁ + (u V / v)² (1 / P₂ - 1 / P₁) ≥ 0`
(`ODE.hasDerivAt_picone`). If `v` has no zero in `(a, b)`, then `Φ` is monotone on `(a, b)` and
tends to `0` at both endpoints. At an endpoint where `v` also vanishes, this uses
`u / v → u'/v'` (`ODE.tendsto_div_of_hasDerivWithinAt`). Hence `Φ ≡ 0`, so every term of `Φ'`
vanishes, which forces `(u / v)' = 0`.

## References

* [P. Hartman, *Ordinary Differential Equations*, Chapter XI, Theorem 3.1][hartman2002]
* M. Picone, *Sui valori eccezionali di un parametro da cui dipende un'equazione differenziale
  lineare ordinaria del second'ordine*, Ann. Sc. Norm. Super. Pisa 11 (1909)
-/

@[expose] public section

open Set Filter Topology

namespace ODE

/-- If `f x = g x = 0` and `g'(x) ≠ 0`, then `f / g → f'(x) / g'(x)` along `s`, for `x ∉ s`. -/
theorem tendsto_div_of_hasDerivWithinAt {f g : ℝ → ℝ} {f' g' x : ℝ} {s : Set ℝ} (hxs : x ∉ s)
    (hf : HasDerivWithinAt f f' s x) (hg : HasDerivWithinAt g g' s x) (hf0 : f x = 0)
    (hg0 : g x = 0) (hg' : g' ≠ 0) :
    Tendsto (fun t => f t / g t) (𝓝[s] x) (𝓝 (f' / g')) := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' hxs).mp hf
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' hxs).mp hg
  refine (h1.div h2 hg').congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
  have htx : t - x ≠ 0 := sub_ne_zero.mpr fun h => hxs (h ▸ ht)
  change slope f x t / slope g x t = f t / g t
  rw [slope_def_field, slope_def_field, hf0, hg0, sub_zero, sub_zero]
  rcases eq_or_ne (g t) 0 with h | h
  · simp [h]
  · field_simp

variable {P₁ P₂ Q₁ Q₂ u U v V : ℝ → ℝ} {a b : ℝ}

/-- **Picone's identity.** Where `v ≠ 0`, the Picone function `u U - u² V / v` has derivative
`(Q₂ - Q₁) u² + (U - u V / v)² / P₁ + (u V / v)² (1 / P₂ - 1 / P₁)`. -/
theorem hasDerivAt_picone {t : ℝ} (hP₁ : P₁ t ≠ 0) (hP₂ : P₂ t ≠ 0) (hvt : v t ≠ 0)
    (hu : HasDerivAt u (U t / P₁ t) t) (hU : HasDerivAt U (-(Q₁ t * u t)) t)
    (hv : HasDerivAt v (V t / P₂ t) t) (hV : HasDerivAt V (-(Q₂ t * v t)) t) :
    HasDerivAt (fun t => u t * U t - u t ^ 2 * V t / v t)
      ((Q₂ t - Q₁ t) * u t ^ 2 + (U t - u t * V t / v t) ^ 2 / P₁ t +
        (u t * V t / v t) ^ 2 * (1 / P₂ t - 1 / P₁ t)) t := by
  refine ((hu.mul hU).sub (((hu.pow 2).mul hV).div hv hvt)).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply]
  field_simp
  ring

/-- The Picone function tends to `0` at an endpoint of `[a, b]` where `u` vanishes. -/
theorem tendsto_picone (hab : a < b) (hP₂ : ∀ t ∈ Icc a b, 0 < P₂ t)
    (hP₂c : ContinuousOn P₂ (Icc a b)) (hQ₂c : ContinuousOn Q₂ (Icc a b))
    (hu : IsSturmSolOn P₁ Q₁ (Icc a b) u U) (hv : IsSturmSolOn P₂ Q₂ (Icc a b) v V)
    (hv0 : ∀ t ∈ Ioo a b, v t ≠ 0) {x : ℝ} (hx : x ∈ Icc a b) (hxs : x ∉ Ioo a b)
    (hux : u x = 0) :
    Tendsto (fun t => u t * U t - u t ^ 2 * V t / v t) (𝓝[Ioo a b] x) (𝓝 0) := by
  have hcont : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc a b) →
      Tendsto f (𝓝[Ioo a b] x) (𝓝 (f x)) := fun hf => (hf x hx).mono Ioo_subset_Icc_self
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun t => u t / v t) (𝓝[Ioo a b] x) (𝓝 L) := by
    rcases eq_or_ne (v x) 0 with hvx | hvx
    · have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
      have hVx : V x ≠ 0 := hv.quasiDeriv_ne_zero (fun t ht => (hP₂ t ht).ne') hP₂c hQ₂c
        ⟨_, Ioo_subset_Icc_self hmid, hv0 _ hmid⟩ hx hvx
      exact ⟨_, tendsto_div_of_hasDerivWithinAt hxs ((hu x hx).1.mono Ioo_subset_Icc_self)
        ((hv x hx).1.mono Ioo_subset_Icc_self) hux hvx (div_ne_zero hVx (hP₂ x hx).ne')⟩
    · exact ⟨_, (hcont hu.continuousOn.1).div (hcont hv.continuousOn.1) hvx⟩
  have h := ((hcont hu.continuousOn.1).mul (hcont hu.continuousOn.2)).sub
    (((hcont hu.continuousOn.1).mul hL).mul (hcont hv.continuousOn.2))
  rw [hux, zero_mul, zero_mul, zero_mul, sub_zero] at h
  exact h.congr fun t => by ring

/-- **Sturm–Picone comparison theorem.** Let `(u, U)` solve `(P₁ u')' + Q₁ u = 0` and `(v, V)` solve
`(P₂ v')' + Q₂ v = 0` on `[a, b]`, with `P₁ ≥ P₂ > 0`, `Q₁ ≤ Q₂`, and `P₂`, `Q₂` continuous. If
`a < b` are consecutive zeros of `u`, then `v` vanishes in `(a, b)` or `v` is a constant multiple
of `u`. -/
theorem sturm_picone (hab : a < b) (hP₂ : ∀ t ∈ Icc a b, 0 < P₂ t)
    (hP : ∀ t ∈ Icc a b, P₂ t ≤ P₁ t) (hP₂c : ContinuousOn P₂ (Icc a b))
    (hQ₂c : ContinuousOn Q₂ (Icc a b)) (hQ : ∀ t ∈ Icc a b, Q₁ t ≤ Q₂ t)
    (hu : IsSturmSolOn P₁ Q₁ (Icc a b) u U) (hv : IsSturmSolOn P₂ Q₂ (Icc a b) v V)
    (hua : u a = 0) (hub : u b = 0) (hu0 : ∀ t ∈ Ioo a b, u t ≠ 0) :
    (∃ c ∈ Ioo a b, v c = 0) ∨ ∃ k : ℝ, ∀ t ∈ Icc a b, v t = k * u t := by
  by_cases hv0 : ∃ c ∈ Ioo a b, v c = 0
  · exact Or.inl hv0
  right
  push Not at hv0
  have hP₁ : ∀ t ∈ Icc a b, 0 < P₁ t := fun t ht => (hP₂ t ht).trans_le (hP t ht)
  have hIcc : ∀ {t}, t ∈ Ioo a b → Icc a b ∈ 𝓝 t := fun ht => Icc_mem_nhds ht.1 ht.2
  have hda : ∀ t ∈ Ioo a b, HasDerivAt u (U t / P₁ t) t ∧ HasDerivAt U (-(Q₁ t * u t)) t ∧
      HasDerivAt v (V t / P₂ t) t ∧ HasDerivAt V (-(Q₂ t * v t)) t := fun t ht =>
    ⟨(hu t (Ioo_subset_Icc_self ht)).1.hasDerivAt (hIcc ht),
      (hu t (Ioo_subset_Icc_self ht)).2.hasDerivAt (hIcc ht),
      (hv t (Ioo_subset_Icc_self ht)).1.hasDerivAt (hIcc ht),
      (hv t (Ioo_subset_Icc_self ht)).2.hasDerivAt (hIcc ht)⟩
  set Φ : ℝ → ℝ := fun t => u t * U t - u t ^ 2 * V t / v t with hΦ
  set Φ' : ℝ → ℝ := fun t => (Q₂ t - Q₁ t) * u t ^ 2 + (U t - u t * V t / v t) ^ 2 / P₁ t +
    (u t * V t / v t) ^ 2 * (1 / P₂ t - 1 / P₁ t) with hΦ'
  have hΦd : ∀ t ∈ Ioo a b, HasDerivAt Φ (Φ' t) t := fun t ht => by
    obtain ⟨h1, h2, h3, h4⟩ := hda t ht
    exact hasDerivAt_picone (hP₁ t (Ioo_subset_Icc_self ht)).ne'
      (hP₂ t (Ioo_subset_Icc_self ht)).ne' (hv0 t ht) h1 h2 h3 h4
  -- the three terms of `Φ'` are nonnegative
  have hterms : ∀ t ∈ Ioo a b, 0 ≤ (Q₂ t - Q₁ t) * u t ^ 2 ∧
      0 ≤ (U t - u t * V t / v t) ^ 2 / P₁ t ∧
      0 ≤ (u t * V t / v t) ^ 2 * (1 / P₂ t - 1 / P₁ t) := fun t ht => by
    have htI := Ioo_subset_Icc_self ht
    refine ⟨mul_nonneg (sub_nonneg.mpr (hQ t htI)) (sq_nonneg _),
      div_nonneg (sq_nonneg _) (hP₁ t htI).le, mul_nonneg (sq_nonneg _) ?_⟩
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (hP₂ t htI) (hP t htI))
  have hmono : MonotoneOn Φ (Ioo a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo a b)
      (fun t ht => (hΦd t ht).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]; exact fun t ht => (hΦd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro t ht
      rw [(hΦd t ht).deriv]
      obtain ⟨h1, h2, h3⟩ := hterms t ht
      simp only [hΦ']
      linarith
  -- `Φ → 0` at both ends, so `Φ ≡ 0` on `(a, b)`
  have hlima := tendsto_picone hab hP₂ hP₂c hQ₂c hu hv hv0 (left_mem_Icc.mpr hab.le)
    (fun h => lt_irrefl a h.1) hua
  have hlimb := tendsto_picone hab hP₂ hP₂c hQ₂c hu hv hv0 (right_mem_Icc.mpr hab.le)
    (fun h => lt_irrefl b h.2) hub
  have hΦ0 : ∀ t ∈ Ioo a b, Φ t = 0 := by
    intro t ht
    have := left_nhdsWithin_Ioo_neBot hab
    have := right_nhdsWithin_Ioo_neBot hab
    refine le_antisymm ?_ ?_
    · refine ge_of_tendsto hlimb ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.2)]
        with s hs hst
      exact hmono ht hs (le_of_lt hst)
    · refine le_of_tendsto hlima ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.1)]
        with s hs hst
      exact hmono hs ht (le_of_lt hst)
  -- hence `Φ' = 0`, and every term vanishes
  have hΦ'0 : ∀ t ∈ Ioo a b, Φ' t = 0 := fun t ht => by
    have h0 : HasDerivAt Φ 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => hΦ0 s hs)
    exact (hΦd t ht).unique h0
  -- `(u / v)' = 0` on `(a, b)`
  have hg : ∀ t ∈ Ioo a b, HasDerivAt (fun t => u t / v t) 0 t := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    obtain ⟨h1, -, h3, -⟩ := hda t ht
    obtain ⟨g1, g2, g3⟩ := hterms t ht
    have hsum := hΦ'0 t ht
    simp only [hΦ'] at hsum
    have e2 : (U t - u t * V t / v t) ^ 2 / P₁ t = 0 := by linarith
    have e3 : (u t * V t / v t) ^ 2 * (1 / P₂ t - 1 / P₁ t) = 0 := by linarith
    have hUe : U t = u t * V t / v t := by
      rw [div_eq_zero_iff, or_iff_left (hP₁ t htI).ne', sq_eq_zero_iff, sub_eq_zero] at e2
      exact e2
    refine (h1.div h3 (hv0 t ht)).congr_deriv ?_
    have hvt := hv0 t ht
    have hP1 := (hP₁ t htI).ne'
    have hP2 := (hP₂ t htI).ne'
    rcases mul_eq_zero.mp e3 with h | h
    · have huV : u t * V t = 0 := by
        rw [sq_eq_zero_iff, div_eq_zero_iff, or_iff_left hvt] at h; exact h
      rw [hUe]
      field_simp
      linear_combination (P₂ t - P₁ t) * huV
    · have hPP : P₁ t = P₂ t := by
        rw [sub_eq_zero, one_div, one_div, inv_inj] at h; exact h.symm
      rw [hUe, hPP]
      field_simp
      ring
  -- `u / v` is constant on `(a, b)`
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  set k := u ((a + b) / 2) / v ((a + b) / 2) with hk
  have hconst : ∀ t ∈ Ioo a b, u t / v t = k := by
    have key : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → u x / v x = u y / v y := by
      intro x hx y hy hxy
      have hsub : Icc x y ⊆ Ioo a b := Icc_subset_Ioo hx.1 hy.2
      have hd : ∀ s ∈ Icc x y, HasDerivWithinAt (fun t => u t / v t) 0 (Icc x y) s :=
        fun s hs => (hg s (hsub hs)).hasDerivWithinAt
      have hxI : x ∈ Icc x y := left_mem_Icc.mpr hxy
      have hyI : y ∈ Icc x y := right_mem_Icc.mpr hxy
      exact le_antisymm
        (monotoneOn_Icc_of_hasDerivWithinAt (f' := fun _ => 0) hd (fun _ _ => le_rfl) hxI hyI hxy)
        (antitoneOn_Icc_of_hasDerivWithinAt (f' := fun _ => 0) hd (fun _ _ => le_rfl) hxI hyI hxy)
    intro t ht
    rcases le_total t ((a + b) / 2) with h | h
    · exact key t ht _ hmid h
    · exact (key _ hmid t ht h).symm
  have hk0 : k ≠ 0 := div_ne_zero (hu0 _ hmid) (hv0 _ hmid)
  refine ⟨k⁻¹, fun t ht => ?_⟩
  have hIoo : EqOn v (fun t => k⁻¹ * u t) (Ioo a b) := fun s hs => by
    have h := hconst s hs
    have hvs := hv0 s hs
    rw [div_eq_iff hvs] at h
    change v s = k⁻¹ * u s
    rw [h]
    field_simp
  exact Set.EqOn.of_subset_closure hIoo hv.continuousOn.1
    (continuousOn_const.mul hu.continuousOn.1) Ioo_subset_Icc_self (closure_Ioo hab.ne).ge ht

end ODE
