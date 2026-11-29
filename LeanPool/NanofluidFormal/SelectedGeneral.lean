/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.SlowMode

/-!
Proposition 3 of the paper (the selected problem and what truncation imposes) for a general drift
`F = ξ + δ + r` satisfying `Drift` (`F' → 1`, `r = O(ξ⁻¹)`), and the mode structure of
Proposition 2(a) at the level of the limit functional.

Write `Λ(H) = lim (ξ+δ)^μ H(ξ)`; it exists for every solution (`SlowMode.slow_limit`). The proof of
the paper writes `H_L = α_L H_s + β_L H_f` with the asymptotics of both modes. Here only `Λ` is
used:
* `Λ` is not identically zero, so there is a slow solution with `Λ(H_s) = 1`
  (`exists_slow_mode`);
* the fast solutions (`H = o((ξ+δ)^{-μ})`, i.e. `Λ(H) = 0`) form a line (`fast_mode`);
* **Prop. 3(1)**: the selected problem has a solution iff `H_f(0) ≠ 0`, and it is then unique,
  `H_sel = H_f/H_f(0)` (`prop3_selected`);
* **Prop. 3(2),(3)**: if `H_f(0) ≠ 0`, the truncated problems `H_L(0) = 1`,
  `H_L(L) = C(L+δ)^{-μ}` have unique solutions for large `L`, converging in `C¹` on compact sets
  to `H_sel + C(H_s - H_s(0)H_sel)` (`prop3_truncation`), so `Nu_L` converges
  (`prop3_nusselt`); if `H_f(0) = 0` and `C = 0`, `|H_L'(0)| → ∞` (`prop3_resonance`).
-/

@[expose] public section

open Filter Topology Set Asymptotics Real

namespace Nanofluid.SelectedGeneral

open Nanofluid.SlowMode Nanofluid.GlobalODE

variable {F F' : ℝ → ℝ} {δ ε μ : ℝ}

/-- Solutions on `[0, ∞)` of `H'' + εFH' + εμH = 0` (one-sided derivatives at `0`). -/
def IsSol (F : ℝ → ℝ) (ε μ : ℝ) (H H' : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt H (H' t) (Ici 0) t ∧
    HasDerivWithinAt H' (-(ε * F t * H' t) - ε * μ * H t) (Ici 0) t

/-- Solutions on `[0, L]` (one-sided derivatives at the endpoints). -/
def IsSolOn (F : ℝ → ℝ) (ε μ L : ℝ) (H H' : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 L, HasDerivWithinAt H (H' t) (Icc 0 L) t ∧
    HasDerivWithinAt H' (-(ε * F t * H' t) - ε * μ * H t) (Icc 0 L) t

section Basic

variable {H H' G G' : ℝ → ℝ}

lemma IsSol.isSolOn (h : IsSol F ε μ H H') (L : ℝ) : IsSolOn F ε μ L H H' := fun t ht =>
  ⟨(h t ht.1).1.mono Icc_subset_Ici_self, (h t ht.1).2.mono Icc_subset_Ici_self⟩

lemma IsSol.add (hH : IsSol F ε μ H H') (hG : IsSol F ε μ G G') :
    IsSol F ε μ (fun t => H t + G t) (fun t => H' t + G' t) := fun t ht =>
  ⟨(hH t ht).1.add (hG t ht).1, ((hH t ht).2.add (hG t ht).2).congr_deriv (by ring)⟩

lemma IsSol.sub (hH : IsSol F ε μ H H') (hG : IsSol F ε μ G G') :
    IsSol F ε μ (fun t => H t - G t) (fun t => H' t - G' t) := fun t ht =>
  ⟨(hH t ht).1.sub (hG t ht).1, ((hH t ht).2.sub (hG t ht).2).congr_deriv (by ring)⟩

lemma IsSol.smul (hH : IsSol F ε μ H H') (a : ℝ) :
    IsSol F ε μ (fun t => a * H t) (fun t => a * H' t) := fun t ht =>
  ⟨(hH t ht).1.const_mul a, ((hH t ht).2.const_mul a).congr_deriv (by ring)⟩

lemma IsSol.div_const (hH : IsSol F ε μ H H') (a : ℝ) :
    IsSol F ε μ (fun t => H t / a) (fun t => H' t / a) := fun t ht =>
  ⟨(hH t ht).1.div_const a, ((hH t ht).2.div_const a).congr_deriv (by ring)⟩

lemma IsSol.lincomb (hH : IsSol F ε μ H H') (hG : IsSol F ε μ G G') (a b : ℝ) :
    IsSol F ε μ (fun t => a * H t + b * G t) (fun t => a * H' t + b * G' t) :=
  (hH.smul a).add (hG.smul b)

lemma isSol_zero : IsSol F ε μ (fun _ => 0) (fun _ => 0) := fun t _ =>
  ⟨hasDerivWithinAt_const _ _ _, (hasDerivWithinAt_const _ _ _).congr_deriv (by ring)⟩

lemma IsSol.hasDerivAt (h : IsSol F ε μ H H') {x : ℝ} (hx : 0 < x) :
    HasDerivAt H (H' x) x ∧ HasDerivAt H' (-(ε * F x * H' x) - ε * μ * H x) x :=
  ⟨(h x hx.le).1.hasDerivAt (Ici_mem_nhds hx), (h x hx.le).2.hasDerivAt (Ici_mem_nhds hx)⟩

lemma IsSol.continuousOn (h : IsSol F ε μ H H') :
    ContinuousOn H (Ici 0) ∧ ContinuousOn H' (Ici 0) :=
  ⟨fun t ht => (h t ht).1.continuousWithinAt, fun t ht => (h t ht).2.continuousWithinAt⟩

/-- Every solution has a limit functional `Λ(H) = lim (ξ+δ)^μ H` (`SlowMode.slow_limit`). -/
lemma IsSol.limit (hF : Drift F F' δ) (hε : 0 < ε) (h : IsSol F ε μ H H') :
    ∃ ℓ, Tendsto (fun ξ => (ξ + δ) ^ μ * H ξ) atTop (𝓝 ℓ) ∧
      Tendsto (fun ξ => (ξ + δ) ^ (μ + 1) * H' ξ) atTop (𝓝 (-(μ * ℓ))) :=
  slow_limit hF hε (H'' := fun x => -(ε * F x * H' x) - ε * μ * H x)
    (fun x hx => (h.hasDerivAt hx).1) (fun x hx => (h.hasDerivAt hx).2) (fun x _ => by ring)

lemma exists_sol (hFc : ContinuousOn F (Ici 0)) (ε μ h₀ h₁ : ℝ) :
    ∃ H H', IsSol F ε μ H H' ∧ H 0 = h₀ ∧ H' 0 = h₁ := by
  obtain ⟨H, H', hH0, hH1, hsol⟩ := exists_linear_second_order (p := fun t => ε * F t)
    (q := fun _ => ε * μ) (a := 0) (continuousOn_const.mul hFc) continuousOn_const h₀ h₁
  exact ⟨H, H', hsol, hH0, hH1⟩

lemma IsSolOn.unique (hFc : ContinuousOn F (Ici 0)) {L : ℝ} (hH : IsSolOn F ε μ L H H')
    (hG : IsSolOn F ε μ L G G') (h0 : H 0 = G 0) (h1 : H' 0 = G' 0) :
    ∀ t ∈ Icc 0 L, H t = G t ∧ H' t = G' t :=
  linear_second_order_unique (p := fun t => ε * F t) (q := fun _ => ε * μ)
    (continuousOn_const.mul hFc) continuousOn_const hH hG h0 h1

lemma IsSol.unique (hFc : ContinuousOn F (Ici 0)) (hH : IsSol F ε μ H H')
    (hG : IsSol F ε μ G G') (h0 : H 0 = G 0) (h1 : H' 0 = G' 0) :
    ∀ t ∈ Ici 0, H t = G t ∧ H' t = G' t := fun t ht =>
  (hH.isSolOn t).unique hFc (hG.isSolOn t) h0 h1 t ⟨ht, le_rfl⟩

lemma IsSol.eq_zero (hFc : ContinuousOn F (Ici 0)) (hH : IsSol F ε μ H H') (h0 : H 0 = 0)
    (h1 : H' 0 = 0) : ∀ t ∈ Ici 0, H t = 0 ∧ H' t = 0 :=
  hH.unique hFc isSol_zero h0 h1

/-- A function vanishing on `[0, ∞)` has limit functional `0`. -/
lemma lim_eq_zero {H : ℝ → ℝ} (hz : ∀ t ∈ Ici (0 : ℝ), H t = 0) {ℓ : ℝ}
    (h : Tendsto (fun ξ => (ξ + δ) ^ μ * H ξ) atTop (𝓝 ℓ)) : ℓ = 0 :=
  tendsto_nhds_unique h (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun t ht => by
    change 0 = (t + δ) ^ μ * H t; rw [hz t ht, mul_zero]⟩))

/-- The limit functional of a combination. -/
lemma lim_lincomb {H₁ H₂ G : ℝ → ℝ} {a b ℓ₁ ℓ₂ ℓ : ℝ}
    (hrep : ∀ t ∈ Ici (0 : ℝ), G t = a * H₁ t + b * H₂ t)
    (h₁ : Tendsto (fun ξ => (ξ + δ) ^ μ * H₁ ξ) atTop (𝓝 ℓ₁))
    (h₂ : Tendsto (fun ξ => (ξ + δ) ^ μ * H₂ ξ) atTop (𝓝 ℓ₂))
    (h : Tendsto (fun ξ => (ξ + δ) ^ μ * G ξ) atTop (𝓝 ℓ)) : ℓ = a * ℓ₁ + b * ℓ₂ :=
  tendsto_nhds_unique h (((h₁.const_mul a).add (h₂.const_mul b)).congr'
    (eventually_atTop.mpr ⟨0, fun t ht => by change _ = (t + δ) ^ μ * G t; rw [hrep t ht]; ring⟩))

/-- The selection condition `H = o((ξ+δ)^{-μ})` is `Λ(H) = 0`. -/
lemma isLittleO_iff_tendsto {H : ℝ → ℝ} :
    (H =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) ↔ Tendsto (fun ξ => (ξ + δ) ^ μ * H ξ) atTop (𝓝 0) := by
  rw [isLittleO_iff_tendsto']
  · refine tendsto_congr' (eventually_atTop.mpr ⟨-δ + 1, fun ξ hξ => ?_⟩)
    have hp : 0 < ξ + δ := by linarith
    change H ξ / (ξ + δ) ^ (-μ) = (ξ + δ) ^ μ * H ξ
    rw [Real.rpow_neg hp.le, div_inv_eq_mul, mul_comm]
  · exact eventually_atTop.mpr ⟨-δ + 1, fun ξ hξ h =>
      absurd h (Real.rpow_pos_of_pos (by linarith) _).ne'⟩

end Basic

/-- **Abel's identity, qualitative form.** The Wronskian of two solutions vanishes nowhere on
`[0, ∞)` if it does not vanish at `0`. -/
lemma wronskian_ne_zero (hFc : ContinuousOn F (Ici 0)) {H₁ H₁' H₂ H₂' : ℝ → ℝ}
    (h₁ : IsSol F ε μ H₁ H₁') (h₂ : IsSol F ε μ H₂ H₂')
    (hW : H₁ 0 * H₂' 0 - H₂ 0 * H₁' 0 ≠ 0) :
    ∀ t ∈ Ici (0 : ℝ), H₁ t * H₂' t - H₂ t * H₁' t ≠ 0 := by
  set Fe : ℝ → ℝ := fun s => F (max s 0) with hFe
  have hFec : Continuous Fe :=
    hFc.comp_continuous (continuous_id.max continuous_const)
      (fun s => mem_Ici.mpr (le_max_right _ _))
  set I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ε * Fe s with hI
  have hId : ∀ t, HasDerivAt I (ε * Fe t) t := fun t =>
    ((continuous_const.mul hFec).integral_hasStrictDerivAt 0 t).hasDerivAt
  set W : ℝ → ℝ := fun t => H₁ t * H₂' t - H₂ t * H₁' t with hWdef
  set G : ℝ → ℝ := fun t => W t * exp (I t) with hG
  have hGd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt G 0 (Ici 0) t := fun t ht => by
    have hWd := ((h₁ t ht).1.mul (h₂ t ht).2).sub ((h₂ t ht).1.mul (h₁ t ht).2)
    have h := hWd.mul ((hId t).exp.hasDerivWithinAt (s := Ici 0))
    refine h.congr_deriv ?_
    have : Fe t = F t := by simp only [hFe, max_eq_left (mem_Ici.mp ht)]
    simp only [Pi.sub_apply, Pi.mul_apply, this]; ring
  intro t ht
  have hc := constant_of_has_deriv_right_zero (f := G) (a := 0) (b := t)
    (fun x hx => (hGd x hx.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun x hx => (hGd x hx.1).mono (Ici_subset_Ici.mpr hx.1)) t ⟨mem_Ici.mp ht, le_rfl⟩
  have hG0 : G 0 = W 0 := by simp [hG, hI]
  intro hWt
  have : G t = 0 := by simp only [hG]; rw [show W t = 0 from hWt, zero_mul]
  exact hW (by rw [← hG0, ← hc, this] : W 0 = 0)

/-- **Existence of the slow mode (paper, Prop. 2(a)).** There is a solution with
`(ξ+δ)^μ H_s → 1` and `(ξ+δ)^{μ+1} H_s' → -μ`, i.e. `H_s = x^{-μ}(1 + o(1))`,
`H_s' = -μ x^{-μ-1}(1 + o(1))` with `x = ξ + δ`. -/
theorem exists_slow_mode (hF : Drift F F' δ) (hε : 0 < ε) (μ : ℝ) :
    ∃ Hs Hs' : ℝ → ℝ, IsSol F ε μ Hs Hs' ∧ Tendsto (fun ξ => (ξ + δ) ^ μ * Hs ξ) atTop (𝓝 1) ∧
      Tendsto (fun ξ => (ξ + δ) ^ (μ + 1) * Hs' ξ) atTop (𝓝 (-μ)) := by
  obtain ⟨H₁, H₁', h₁, h₁0, h₁1⟩ := exists_sol hF.cont ε μ 1 0
  obtain ⟨H₂, H₂', h₂, h₂0, h₂1⟩ := exists_sol hF.cont ε μ 0 1
  obtain ⟨X₁, hX₁, hX₁δ, hne⟩ := slow_limit_ne_zero hF hε μ
  have hW := wronskian_ne_zero hF.cont h₁ h₂ (by rw [h₁0, h₁1, h₂0, h₂1]; norm_num) X₁ hX₁.le
  set W := H₁ X₁ * H₂' X₁ - H₂ X₁ * H₁' X₁ with hWdef
  set v := -(μ * 1 / (X₁ + δ)) with hv
  set c₁ := (1 * H₂' X₁ - v * H₂ X₁) / W with hc₁
  set c₂ := (v * H₁ X₁ - 1 * H₁' X₁) / W with hc₂
  have hG := h₁.lincomb h₂ c₁ c₂
  have hGX : c₁ * H₁ X₁ + c₂ * H₂ X₁ = 1 := by
    rw [hc₁, hc₂]; field_simp; rw [hWdef]; ring
  have hG'X : c₁ * H₁' X₁ + c₂ * H₂' X₁ = -(μ * (c₁ * H₁ X₁ + c₂ * H₂ X₁) / (X₁ + δ)) := by
    rw [hGX, hc₁, hc₂, ← hv]; field_simp; rw [hWdef]; ring
  obtain ⟨ℓ, hℓ, hℓ'⟩ := hG.limit hF hε
  have hℓ0 : ℓ ≠ 0 := hne (fun x hx => (hG.hasDerivAt hx).1) (fun x hx => (hG.hasDerivAt hx).2)
    (fun x _ => by ring) (by rw [hGX]; norm_num) hG'X ℓ hℓ
  refine ⟨_, _, hG.smul ℓ⁻¹, ?_, ?_⟩
  · have := hℓ.const_mul ℓ⁻¹
    rw [inv_mul_cancel₀ hℓ0] at this
    exact this.congr fun ξ => by ring
  · have := hℓ'.const_mul ℓ⁻¹
    rw [show ℓ⁻¹ * -(μ * ℓ) = -μ by field_simp] at this
    exact this.congr fun ξ => by ring

/-- **The fast mode (paper, Prop. 2(a) and Def. 2).** There is a nontrivial solution with
`H_f = o((ξ+δ)^{-μ})`, and every solution with this property is a multiple of it. -/
theorem fast_mode (hF : Drift F F' δ) (hε : 0 < ε) (μ : ℝ) :
    (∃ Hf Hf' : ℝ → ℝ, IsSol F ε μ Hf Hf' ∧ (Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0) ∧
      Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) ∧
    ∀ Hf Hf' : ℝ → ℝ, IsSol F ε μ Hf Hf' → (Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0) →
      (Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) →
      ∀ G G' : ℝ → ℝ, IsSol F ε μ G G' → (G =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) →
        ∃ c, ∀ t ∈ Ici (0 : ℝ), G t = c * Hf t ∧ G' t = c * Hf' t := by
  obtain ⟨Hs, Hs', hs, hsl, -⟩ := exists_slow_mode hF hε μ
  constructor
  · obtain ⟨H₁, H₁', h₁, h₁0, h₁1⟩ := exists_sol hF.cont ε μ 1 0
    obtain ⟨H₂, H₂', h₂, h₂0, h₂1⟩ := exists_sol hF.cont ε μ 0 1
    obtain ⟨ℓ₁, hℓ₁, -⟩ := h₁.limit hF hε
    obtain ⟨ℓ₂, hℓ₂, -⟩ := h₂.limit hF hε
    have hrep := hs.unique hF.cont (h₁.lincomb h₂ (Hs 0) (Hs' 0))
      (by rw [h₁0, h₂0]; ring) (by rw [h₁1, h₂1]; ring)
    have hΛ := lim_lincomb (fun t ht => (hrep t ht).1) hℓ₁ hℓ₂ hsl
    refine ⟨_, _, h₁.lincomb h₂ ℓ₂ (-ℓ₁), ?_, ?_⟩
    · simp only [h₁0, h₁1, h₂0, h₂1]
      by_contra hc
      push Not at hc
      have e1 : ℓ₂ = 0 := by linarith [hc.1]
      have e2 : ℓ₁ = 0 := by linarith [hc.2]
      rw [e1, e2] at hΛ; norm_num at hΛ
    · rw [isLittleO_iff_tendsto]
      have := (hℓ₁.const_mul ℓ₂).add (hℓ₂.const_mul (-ℓ₁))
      rw [show ℓ₂ * ℓ₁ + -ℓ₁ * ℓ₂ = 0 by ring] at this
      exact this.congr fun ξ => by ring
  · intro Hf Hf' hf hfn hfo G G' hg hgo
    rw [isLittleO_iff_tendsto] at hfo hgo
    set d := Hf 0 * Hs' 0 - Hs 0 * Hf' 0 with hd
    have hd0 : d ≠ 0 := by
      intro hd0
      -- `Hs(0) H_f - H_f(0) H_s` and `Hs'(0) H_f - H_f'(0) H_s` have zero data
      have k₁ := (hf.smul (Hs 0)).sub (hs.smul (Hf 0))
      have z₁ := k₁.eq_zero hF.cont (by ring) (by linarith)
      have l₁ := lim_eq_zero (fun t ht => (z₁ t ht).1)
        (((hfo.const_mul (Hs 0)).sub (hsl.const_mul (Hf 0))).congr fun ξ => by ring)
      have k₂ := (hf.smul (Hs' 0)).sub (hs.smul (Hf' 0))
      have z₂ := k₂.eq_zero hF.cont (by linarith) (by ring)
      have l₂ := lim_eq_zero (fun t ht => (z₂ t ht).1)
        (((hfo.const_mul (Hs' 0)).sub (hsl.const_mul (Hf' 0))).congr fun ξ => by ring)
      rcases hfn with h | h
      · exact h (by linarith)
      · exact h (by linarith)
    set a := (G 0 * Hs' 0 - Hs 0 * G' 0) / d
    set b := (Hf 0 * G' 0 - G 0 * Hf' 0) / d
    have hrep := hg.unique hF.cont (hf.lincomb hs a b)
      (by simp only [a, b]; field_simp; rw [hd]; ring)
      (by simp only [a, b]; field_simp; rw [hd]; ring)
    have hΛ := lim_lincomb (fun t ht => (hrep t ht).1) hfo hsl hgo
    have hb : b = 0 := by linarith
    refine ⟨a, fun t ht => ?_⟩
    rw [(hrep t ht).1, (hrep t ht).2, hb]; constructor <;> ring

/-- **Proposition 3(1).** Let `H_f` be a nontrivial fast solution. The selected problem
(`H(0) = 1`, `H = o((ξ+δ)^{-μ})`) has a solution if and only if `H_f(0) ≠ 0`, and any solution
equals `H_f/H_f(0)` on `[0, ∞)`. -/
theorem prop3_selected (hF : Drift F F' δ) (hε : 0 < ε) {Hf Hf' : ℝ → ℝ}
    (hf : IsSol F ε μ Hf Hf') (hfn : Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0)
    (hfo : Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) :
    ((∃ H H' : ℝ → ℝ, IsSol F ε μ H H' ∧ H 0 = 1 ∧ H =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) ↔
      Hf 0 ≠ 0) ∧
    ∀ H H' : ℝ → ℝ, IsSol F ε μ H H' → H 0 = 1 → (H =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) →
      ∀ t ∈ Ici (0 : ℝ), H t = Hf t / Hf 0 ∧ H' t = Hf' t / Hf 0 := by
  have huniq := (fast_mode hF hε μ).2 Hf Hf' hf hfn hfo
  refine ⟨⟨fun ⟨H, H', hH, hH0, hHo⟩ => ?_, fun h0 => ?_⟩, fun H H' hH hH0 hHo t ht => ?_⟩
  · obtain ⟨c, hc⟩ := huniq H H' hH hHo
    intro h0
    have := (hc 0 (mem_Ici.mpr le_rfl)).1
    rw [hH0, h0, mul_zero] at this
    exact one_ne_zero this
  · refine ⟨_, _, hf.div_const (Hf 0), by simp [h0], ?_⟩
    rw [isLittleO_iff_tendsto] at hfo ⊢
    simpa [mul_div_assoc] using hfo.div_const (Hf 0)
  · obtain ⟨c, hc⟩ := huniq H H' hH hHo
    have h0 := (hc 0 (mem_Ici.mpr le_rfl)).1
    rw [hH0] at h0
    have hf0 : Hf 0 ≠ 0 := by intro h; rw [h, mul_zero] at h0; exact one_ne_zero h0
    have hcv : c = 1 / Hf 0 := by field_simp; linarith
    rw [(hc t ht).1, (hc t ht).2, hcv]; constructor <;> ring

/-- The common analysis of the truncated problems in the non-resonant case: for large `L`, every
solution on `[0, L]` with `H(0) = 1` and `H(L) = C(L+δ)^{-μ}` equals `H_sel + β_L H₀` on `[0, L]`,
where `H₀ = H_s - H_s(0) H_sel` and `β_L → C`; and `H_sel + β_L H₀` is such a solution. -/
lemma trunc_core (hF : Drift F F' δ) {Hf Hf' Hs Hs' : ℝ → ℝ}
    (hf : IsSol F ε μ Hf Hf') (hf0 : Hf 0 ≠ 0)
    (hfo : Tendsto (fun ξ => (ξ + δ) ^ μ * Hf ξ) atTop (𝓝 0))
    (hs : IsSol F ε μ Hs Hs') (hsl : Tendsto (fun ξ => (ξ + δ) ^ μ * Hs ξ) atTop (𝓝 1)) (C : ℝ) :
    let H₀ := fun t => Hs t - Hs 0 * (Hf t / Hf 0)
    let H₀' := fun t => Hs' t - Hs 0 * (Hf' t / Hf 0)
    let β := fun L => (C - (L + δ) ^ μ * (Hf L / Hf 0)) / ((L + δ) ^ μ * H₀ L)
    IsSol F ε μ H₀ H₀' ∧ Tendsto β atTop (𝓝 C) ∧
    (∀ᶠ L in atTop, 0 ≤ L ∧
      IsSolOn F ε μ L (fun t => Hf t / Hf 0 + β L * H₀ t) (fun t => Hf' t / Hf 0 + β L * H₀' t) ∧
      Hf 0 / Hf 0 + β L * H₀ 0 = 1 ∧ Hf L / Hf 0 + β L * H₀ L = C * (L + δ) ^ (-μ) ∧
      ∀ H H' : ℝ → ℝ, IsSolOn F ε μ L H H' → H 0 = 1 → H L = C * (L + δ) ^ (-μ) →
        ∀ t ∈ Icc 0 L, H t = Hf t / Hf 0 + β L * H₀ t ∧ H' t = Hf' t / Hf 0 + β L * H₀' t) := by
  intro H₀ H₀' β
  have hsel := hf.div_const (Hf 0)
  have h₀ : IsSol F ε μ H₀ H₀' := hs.sub (hsel.smul (Hs 0))
  have hsel0 : Tendsto (fun ξ => (ξ + δ) ^ μ * (Hf ξ / Hf 0)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using hfo.div_const (Hf 0)
  have hH₀l : Tendsto (fun ξ => (ξ + δ) ^ μ * H₀ ξ) atTop (𝓝 1) := by
    have := hsl.sub (hsel0.const_mul (Hs 0))
    rw [mul_zero, sub_zero] at this
    exact this.congr fun ξ => by simp only [H₀]; ring
  have hH₀0 : H₀ 0 = 0 := by simp only [H₀]; field_simp; ring
  have hH₀'0 : H₀' 0 ≠ 0 := by
    intro h
    have z := h₀.eq_zero hF.cont hH₀0 h
    have := lim_eq_zero (fun t ht => (z t ht).1) hH₀l
    exact one_ne_zero this
  have hβ : Tendsto β atTop (𝓝 C) := by
    have := ((tendsto_const_nhds (x := C)).sub hsel0).div hH₀l one_ne_zero
    rw [sub_zero, div_one] at this
    exact this
  refine ⟨h₀, hβ, ?_⟩
  filter_upwards [eventually_ge_atTop (max 0 (-δ + 1)),
    hH₀l.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with L hL hL₀
  have hL0 : 0 ≤ L := le_trans (le_max_left _ _) hL
  have hLδ : 0 < L + δ := by linarith [le_max_right 0 (-δ + 1)]
  have hP : 0 < (L + δ) ^ μ := Real.rpow_pos_of_pos hLδ μ
  have hPP : (L + δ) ^ μ * (L + δ) ^ (-μ) = 1 := by
    rw [Real.rpow_neg hLδ.le, mul_inv_cancel₀ hP.ne']
  have hden : (L + δ) ^ μ * H₀ L ≠ 0 := by
    have : (1 : ℝ) / 2 < (L + δ) ^ μ * H₀ L := hL₀; intro h; rw [h] at this; norm_num at this
  have hH₀L : H₀ L ≠ 0 := fun h => hden (by rw [h, mul_zero])
  -- the value at `L` of `H_sel + β H₀`
  have hval : Hf L / Hf 0 + β L * H₀ L = C * (L + δ) ^ (-μ) := by
    have e : (L + δ) ^ μ * (Hf L / Hf 0 + β L * H₀ L) = C := by
      simp only [β]; field_simp; ring
    have := congrArg (· * (L + δ) ^ (-μ)) e
    rw [← this, mul_comm ((L + δ) ^ μ), mul_assoc, hPP, mul_one]
  have hK := hsel.add (h₀.smul (β L))
  refine ⟨hL0, hK.isSolOn L, by rw [hH₀0, div_self hf0]; ring, hval, ?_⟩
  intro H H' hH hH0 hHL
  set b := (H' 0 - Hf' 0 / Hf 0) / H₀' 0 with hb
  have hrep := hH.unique hF.cont ((hsel.add (h₀.smul b)).isSolOn L)
    (by rw [hH0, hH₀0, div_self hf0]; ring) (by rw [hb]; field_simp; ring)
  have hbL : b = β L := by
    have hLmem : L ∈ Icc 0 L := ⟨hL0, le_rfl⟩
    have h1 := (hrep L hLmem).1
    rw [hHL] at h1
    have h2 : (b - β L) * H₀ L = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · exact absurd h hH₀L
  intro t ht
  have := hrep t ht
  rw [this.1, this.2, hbL]
  exact ⟨rfl, rfl⟩

/-- **Proposition 3(2),(3).** Let `H_f` be a fast solution with `H_f(0) ≠ 0`, `H_sel = H_f/H_f(0)`,
and `H_s` a slow solution (`(ξ+δ)^μ H_s → 1`). For every `C`:
* for large `L` the truncated problem on `[0, L]` with `H(0) = 1`, `H(L) = C(L+δ)^{-μ}` has a
  solution, and it is unique;
* these solutions converge in `C¹` on every `[0, T]` to `H_sel + C(H_s - H_s(0)H_sel)`.
For `C = 0` this is `H_L → H_sel` (Prop. 3(2)). -/
theorem prop3_truncation (hF : Drift F F' δ) (hε : 0 < ε) {Hf Hf' Hs Hs' : ℝ → ℝ}
    (hf : IsSol F ε μ Hf Hf') (hf0 : Hf 0 ≠ 0) (hfo : Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ))
    (hs : IsSol F ε μ Hs Hs') (hsl : Tendsto (fun ξ => (ξ + δ) ^ μ * Hs ξ) atTop (𝓝 1)) (C : ℝ) :
    (∀ᶠ L in atTop, ∃ H H' : ℝ → ℝ, IsSolOn F ε μ L H H' ∧ H 0 = 1 ∧ H L = C * (L + δ) ^ (-μ)) ∧
    (∀ᶠ L in atTop, ∀ H H' G G' : ℝ → ℝ,
      IsSolOn F ε μ L H H' → H 0 = 1 → H L = C * (L + δ) ^ (-μ) →
      IsSolOn F ε μ L G G' → G 0 = 1 → G L = C * (L + δ) ^ (-μ) →
      ∀ t ∈ Icc 0 L, H t = G t ∧ H' t = G' t) ∧
    ∀ T η : ℝ, 0 < η → ∀ᶠ L in atTop, ∀ H H' : ℝ → ℝ,
      IsSolOn F ε μ L H H' → H 0 = 1 → H L = C * (L + δ) ^ (-μ) →
      ∀ t ∈ Icc 0 T, |H t - (Hf t / Hf 0 + C * (Hs t - Hs 0 * (Hf t / Hf 0)))| ≤ η ∧
        |H' t - (Hf' t / Hf 0 + C * (Hs' t - Hs 0 * (Hf' t / Hf 0)))| ≤ η := by
  have _ := hε
  rw [isLittleO_iff_tendsto] at hfo
  obtain ⟨h₀, hβ, hev⟩ := trunc_core hF hf hf0 hfo hs hsl C
  refine ⟨hev.mono fun L hL => ⟨_, _, hL.2.1, hL.2.2.1, hL.2.2.2.1⟩, hev.mono fun L hL =>
    fun H H' G G' hH hH0 hHL hG hG0 hGL t ht => ?_, fun T η hη => ?_⟩
  · have a := hL.2.2.2.2 H H' hH hH0 hHL t ht
    have b := hL.2.2.2.2 G G' hG hG0 hGL t ht
    exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩
  · -- a bound for `H₀, H₀'` on `[0, T]`
    obtain ⟨S₁, hS₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      (h₀.continuousOn.1.mono Icc_subset_Ici_self)
    obtain ⟨S₂, hS₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      (h₀.continuousOn.2.mono Icc_subset_Ici_self)
    set S := max (max S₁ S₂) 0 + 1 with hS
    have hSpos : 0 < S := by positivity
    have hβev := (Metric.tendsto_nhds.mp hβ) (η / S) (by positivity)
    filter_upwards [hev, hβev, eventually_ge_atTop T] with L hL hβL hLT
    intro H H' hH hH0 hHL t ht
    have htL : t ∈ Icc 0 L := ⟨ht.1, ht.2.trans hLT⟩
    have hrep := hL.2.2.2.2 H H' hH hH0 hHL t htL
    rw [hrep.1, hrep.2]
    rw [Real.dist_eq] at hβL
    have hb1 : |Hs t - Hs 0 * (Hf t / Hf 0)| ≤ S := by
      have := hS₁ t ht; rw [Real.norm_eq_abs] at this
      linarith [le_max_left S₁ S₂, le_max_left (max S₁ S₂) 0]
    have hb2 : |Hs' t - Hs 0 * (Hf' t / Hf 0)| ≤ S := by
      have := hS₂ t ht; rw [Real.norm_eq_abs] at this
      linarith [le_max_right S₁ S₂, le_max_left (max S₁ S₂) 0]
    set βL := (C - (L + δ) ^ μ * (Hf L / Hf 0)) / ((L + δ) ^ μ * (Hs L - Hs 0 * (Hf L / Hf 0)))
    have key : ∀ u : ℝ, |u| ≤ S → |βL - C| * |u| ≤ η := fun u hu => by
      calc |βL - C| * |u| ≤ (η / S) * S :=
            mul_le_mul hβL.le hu (abs_nonneg _) (by positivity)
        _ = η := by field_simp
    constructor
    · rw [show Hf t / Hf 0 + βL * (Hs t - Hs 0 * (Hf t / Hf 0)) -
          (Hf t / Hf 0 + C * (Hs t - Hs 0 * (Hf t / Hf 0))) =
          (βL - C) * (Hs t - Hs 0 * (Hf t / Hf 0)) by ring, abs_mul]
      exact key _ hb1
    · rw [show Hf' t / Hf 0 + βL * (Hs' t - Hs 0 * (Hf' t / Hf 0)) -
          (Hf' t / Hf 0 + C * (Hs' t - Hs 0 * (Hf' t / Hf 0))) =
          (βL - C) * (Hs' t - Hs 0 * (Hf' t / Hf 0)) by ring, abs_mul]
      exact key _ hb2

/-- **Proposition 3(2), Nusselt number.** In the setting of `prop3_truncation`, `Nu_L = -D H_L'(0)`
converges to `-D H_∞'(0)`, `H_∞ = H_sel + C(H_s - H_s(0)H_sel)`. -/
theorem prop3_nusselt (hF : Drift F F' δ) (hε : 0 < ε) {Hf Hf' Hs Hs' : ℝ → ℝ}
    (hf : IsSol F ε μ Hf Hf') (hf0 : Hf 0 ≠ 0) (hfo : Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ))
    (hs : IsSol F ε μ Hs Hs') (hsl : Tendsto (fun ξ => (ξ + δ) ^ μ * Hs ξ) atTop (𝓝 1))
    (C D : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L in atTop, ∀ H H' : ℝ → ℝ,
      IsSolOn F ε μ L H H' → H 0 = 1 → H L = C * (L + δ) ^ (-μ) →
      |-D * H' 0 - -D * (Hf' 0 / Hf 0 + C * (Hs' 0 - Hs 0 * (Hf' 0 / Hf 0)))| ≤ η := by
  have h := (prop3_truncation hF hε hf hf0 hfo hs hsl C).2.2 0 (η / (|D| + 1)) (by positivity)
  filter_upwards [h] with L hL
  intro H H' hH hH0 hHL
  have := (hL H H' hH hH0 hHL 0 ⟨le_rfl, le_rfl⟩).2
  rw [show -D * H' 0 - -D * (Hf' 0 / Hf 0 + C * (Hs' 0 - Hs 0 * (Hf' 0 / Hf 0))) =
    -D * (H' 0 - (Hf' 0 / Hf 0 + C * (Hs' 0 - Hs 0 * (Hf' 0 / Hf 0)))) by ring, abs_mul, abs_neg]
  calc |D| * |H' 0 - (Hf' 0 / Hf 0 + C * (Hs' 0 - Hs 0 * (Hf' 0 / Hf 0)))|
      ≤ (|D| + 1) * (η / (|D| + 1)) :=
        mul_le_mul (by linarith) this (abs_nonneg _) (by positivity)
    _ = η := by field_simp

/-- **Proposition 3(2), resonant case.** If the fast solution vanishes at the wall
(`H_f(0) = 0`), the truncations `H_L(0) = 1`, `H_L(L) = 0` do not converge: `|H_L'(0)| → ∞`,
i.e. for every `M`, eventually every such solution has `|H_L'(0)| ≥ M`. -/
theorem prop3_resonance (hF : Drift F F' δ) (hε : 0 < ε) {Hf Hf' : ℝ → ℝ}
    (hf : IsSol F ε μ Hf Hf') (hfn : Hf 0 ≠ 0 ∨ Hf' 0 ≠ 0)
    (hfo : Hf =o[atTop] fun ξ => (ξ + δ) ^ (-μ)) (hf0 : Hf 0 = 0) (M : ℝ) :
    ∀ᶠ L in atTop, ∀ H H' : ℝ → ℝ, IsSolOn F ε μ L H H' → H 0 = 1 → H L = 0 → M ≤ |H' 0| := by
  have hf1 : Hf' 0 ≠ 0 := hfn.resolve_left fun h => h hf0
  obtain ⟨G, G', hg, hg0, hg1⟩ := exists_sol hF.cont ε μ 1 0
  obtain ⟨g, hgl, -⟩ := hg.limit hF hε
  have hgne : g ≠ 0 := by
    intro hg0'
    rw [hg0'] at hgl
    obtain ⟨c, hc⟩ := (fast_mode hF hε μ).2 Hf Hf' hf hfn hfo G G' hg
      (isLittleO_iff_tendsto.mpr hgl)
    have := (hc 0 (mem_Ici.mpr le_rfl)).1
    rw [hg0, hf0, mul_zero] at this
    exact one_ne_zero this
  rw [isLittleO_iff_tendsto] at hfo
  have hf1a : 0 < |Hf' 0| := abs_pos.mpr hf1
  set K := |M| / |Hf' 0| + 1 with hK
  have hKpos : 0 < K := by positivity
  have hgpos : 0 < |g| := abs_pos.mpr hgne
  have hfabs := hfo.abs
  rw [abs_zero] at hfabs
  have hev1 := hgl.abs.eventually (Ioi_mem_nhds (by linarith : |g| / 2 < |g|))
  have hev2 := hfabs.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < |g| / (2 * K)))
  filter_upwards [hev1, hev2, eventually_ge_atTop 0] with L h1 h2 hL0
  intro H H' hH hH0 hHL
  have h1 : |g| / 2 < |(L + δ) ^ μ * G L| := h1
  have h2 : |(L + δ) ^ μ * Hf L| < |g| / (2 * K) := h2
  set β := H' 0 / Hf' 0 with hβ
  have hrep := hH.unique hF.cont ((hg.add (hf.smul β)).isSolOn L)
    (show H 0 = G 0 + β * Hf 0 by rw [hH0, hg0, hf0]; ring)
    (show H' 0 = G' 0 + β * Hf' 0 by rw [hg1, hβ, zero_add, div_mul_cancel₀ _ hf1])
  have hLv : H L = G L + β * Hf L := (hrep L ⟨hL0, le_rfl⟩).1
  rw [hHL] at hLv
  have e : (L + δ) ^ μ * G L = -(β * ((L + δ) ^ μ * Hf L)) := by
    have : G L = -(β * Hf L) := by linarith
    rw [this]; ring
  rw [e, abs_neg, abs_mul] at h1
  have hβK : K ≤ |β| := by
    by_contra hlt
    push Not at hlt
    have h4 : |β| * |(L + δ) ^ μ * Hf L| ≤ |β| * (|g| / (2 * K)) :=
      mul_le_mul_of_nonneg_left h2.le (abs_nonneg _)
    have h5 : |β| * (|g| / (2 * K)) ≤ K * (|g| / (2 * K)) :=
      mul_le_mul_of_nonneg_right hlt.le (by positivity)
    have h6 : K * (|g| / (2 * K)) = |g| / 2 := by field_simp
    linarith
  have hH'0 : H' 0 = β * Hf' 0 := by rw [hβ]; field_simp
  rw [hH'0, abs_mul]
  calc M ≤ |M| := le_abs_self M
    _ ≤ |M| + |Hf' 0| := by linarith
    _ = K * |Hf' 0| := by rw [hK]; field_simp
    _ ≤ |β| * |Hf' 0| := mul_le_mul_of_nonneg_right hβK (abs_nonneg _)

end Nanofluid.SelectedGeneral
