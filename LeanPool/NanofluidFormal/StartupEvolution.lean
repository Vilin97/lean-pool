/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.StartupSpectral
public import LeanPool.NanofluidFormal.Upstream.PiconeInequality
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
Proposition 4 of the paper (start-up selection): the time-dependent part, on truncated domains.

The start-up problem is `H_t = H'' + εF H' + εμ H` with `H(t, 0) = 1` and `H(0, ξ) = 0`. The
weight is `ρ = e^{εΦ}`.
* `IsSol.toSturm`: the stationary equation is the Sturm–Liouville equation
  `(ρ H')' + εμ ρ H = 0`.
* `spectral_gap` (**spectral gap**): if `φ₁ > 0` is a ground state with `q₁ = εμ₁`
  (`Spectral.GroundState`), then `εμ₁ ∫₀ᴸ ρ G² ≤ ∫₀ᴸ ρ G'²` for every `L > 0` and every
  `C¹` function `G` with
  `G(0) = G(L) = 0`. This is Picone's inequality (`ODE.integral_quadratic_nonneg`); the constant
  does not depend on `L`.
* `IsHeatSolOn`: classical solutions of the homogeneous problem `G_t = G'' + εF G' + εμ G` on
  `[0, L]` with `G(t, 0) = G(t, L) = 0`.
* `hasDerivAt_energy`, `energy_deriv_eq`: the energy `E(t) = ∫₀ᴸ ρ G(t)²` satisfies
  `E' = -2 ∫₀ᴸ ρ G_ξ² + 2εμ E`.
* `energy_decay` (**Proposition 4(1), rate**): `E(t) ≤ e^{-2(q₁ - q) t} E(0)`.
* `prop4_startup`: applied to the start-up problem on `[0, L]` with `H(t, L) = 0`,
  `‖H(t) - H_L‖_ρ² ≤ e^{-2(q₁ - q)t} ‖H_L‖_ρ²`, where `H_L` is the stationary solution with
  `H_L(0) = 1`, `H_L(L) = 0`. Together with `SelectedGeneral.prop3_truncation` (`H_L → H_sel`),
  this is the paper's statement that the cold start-up converges to the selected solution at rate
  `e^{-(q₁ - q)t}`, with constants uniform in `L`.

Existence of classical solutions of the parabolic problem is assumed (it is standard parabolic
theory, not in Mathlib); every estimate is proved for every such solution.
-/

@[expose] public section

open Filter Topology Set Asymptotics Real MeasureTheory
open scoped Interval

namespace Nanofluid.Evolution

open Nanofluid.SlowMode Nanofluid.SelectedGeneral Nanofluid.FastMode Nanofluid.Spectral ODE

variable {F F' : ℝ → ℝ} {δ ε : ℝ}

/-- The stationary equation `H'' + εF H' + εμ H = 0` in Sturm–Liouville form
`(ρ H')' + εμ ρ H = 0`, with quasi-derivative `ρ H'`. -/
theorem _root_.Nanofluid.SelectedGeneral.IsSol.toSturm (hFc : ContinuousOn F (Ici 0)) {μ : ℝ}
    {H H' : ℝ → ℝ} (h : IsSol F ε μ H H') (L : ℝ) :
    IsSturmSolOn (rho F ε) (fun t => ε * μ * rho F ε t) (Icc 0 L) H
      (fun t => rho F ε t * H' t) := fun t ht => by
  have hρ : rho F ε t ≠ 0 := (exp_pos _).ne'
  refine ⟨((h t ht.1).1.mono Icc_subset_Ici_self).congr_deriv (by field_simp), ?_⟩
  refine (((hasDerivAt_rho hFc ht.1).hasDerivWithinAt.mul
    ((h t ht.1).2.mono Icc_subset_Ici_self))).congr_deriv ?_
  ring

/-- **Spectral gap.** Let `φ₁` be a positive ground state with `q₁ = εμ₁`. Then for every `L > 0`
and every `C¹` function `G` on `[0, L]` with `G(0) = G(L) = 0`,
`εμ₁ ∫₀ᴸ ρ G² ≤ ∫₀ᴸ ρ G'²`. -/
theorem spectral_gap (hF : Drift F F' δ) {μ₁ : ℝ} {φ φ' : ℝ → ℝ}
    (hg : GroundState F ε δ μ₁ φ φ') {L : ℝ} (hL : 0 < L) {G G' : ℝ → ℝ}
    (hG : ∀ t ∈ Icc 0 L, HasDerivWithinAt G (G' t) (Icc 0 L) t)
    (hG'c : ContinuousOn G' (Icc 0 L)) (hG0 : G 0 = 0) (hGL : G L = 0) :
    ε * μ₁ * ∫ t in (0 : ℝ)..L, rho F ε t * G t ^ 2 ≤ ∫ t in (0 : ℝ)..L, rho F ε t * G' t ^ 2 := by
  have hρc : ContinuousOn (rho F ε) (Icc 0 L) := (continuous_rho hF.cont).continuousOn
  have hGc : ContinuousOn G (Icc 0 L) := fun t ht => (hG t ht).continuousWithinAt
  have h := integral_quadratic_nonneg hL (fun t _ => exp_pos _) hρc
    (continuousOn_const.mul hρc) (hg.sol.toSturm hF.cont L) (fun t ht => hg.pos t ht.1) hG hG'c
    hG0 hGL
  have i1 : IntervalIntegrable (fun t => rho F ε t * G' t ^ 2) volume 0 L :=
    (hρc.mul (hG'c.pow 2)).intervalIntegrable_of_Icc hL.le
  have i2 : IntervalIntegrable (fun t => ε * μ₁ * rho F ε t * G t ^ 2) volume 0 L :=
    ((continuousOn_const.mul hρc).mul (hGc.pow 2)).intervalIntegrable_of_Icc hL.le
  have h' : 0 ≤ ∫ t in (0 : ℝ)..L, (rho F ε t * G' t ^ 2 - ε * μ₁ * rho F ε t * G t ^ 2) := by
    refine h.trans_eq (intervalIntegral.integral_congr fun t _ => ?_)
    simp only [Pi.mul_apply, rho]
  rw [intervalIntegral.integral_sub i1 i2] at h'
  have e : ∫ t in (0 : ℝ)..L, ε * μ₁ * rho F ε t * G t ^ 2 =
      ε * μ₁ * ∫ t in (0 : ℝ)..L, rho F ε t * G t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  linarith

/-- **Cauchy–Schwarz for weighted interval integrals.** For `ρ ≥ 0`,
`(∫₀ᴸ ρ φ G)² ≤ (∫₀ᴸ ρ φ²)(∫₀ᴸ ρ G²)`. -/
theorem pairing_sq_le {L : ℝ} (hL : 0 ≤ L) {φ G : ℝ → ℝ} {ρ : ℝ → ℝ}
    (hρ : ∀ ξ ∈ Icc 0 L, 0 ≤ ρ ξ) (hρc : ContinuousOn ρ (Icc 0 L))
    (hφc : ContinuousOn φ (Icc 0 L)) (hGc : ContinuousOn G (Icc 0 L)) :
    (∫ ξ in (0 : ℝ)..L, ρ ξ * φ ξ * G ξ) ^ 2 ≤
      (∫ ξ in (0 : ℝ)..L, ρ ξ * φ ξ ^ 2) * ∫ ξ in (0 : ℝ)..L, ρ ξ * G ξ ^ 2 := by
  set I := ∫ ξ in (0 : ℝ)..L, ρ ξ * φ ξ * G ξ
  set A := ∫ ξ in (0 : ℝ)..L, ρ ξ * φ ξ ^ 2
  set E := ∫ ξ in (0 : ℝ)..L, ρ ξ * G ξ ^ 2
  have iI : IntervalIntegrable (fun ξ => ρ ξ * φ ξ * G ξ) volume 0 L :=
    ((hρc.mul hφc).mul hGc).intervalIntegrable_of_Icc hL
  have iA : IntervalIntegrable (fun ξ => ρ ξ * φ ξ ^ 2) volume 0 L :=
    (hρc.mul (hφc.pow 2)).intervalIntegrable_of_Icc hL
  have iE : IntervalIntegrable (fun ξ => ρ ξ * G ξ ^ 2) volume 0 L :=
    (hρc.mul (hGc.pow 2)).intervalIntegrable_of_Icc hL
  -- `0 ≤ ∫ ρ (l φ - G)² = l² A - 2 l I + E`
  have key : ∀ l : ℝ, 0 ≤ l ^ 2 * A - 2 * l * I + E := by
    intro l
    have h0 : 0 ≤ ∫ ξ in (0 : ℝ)..L, ρ ξ * (l * φ ξ - G ξ) ^ 2 :=
      intervalIntegral.integral_nonneg hL fun ξ hξ => mul_nonneg (hρ ξ hξ) (sq_nonneg _)
    have e : ∫ ξ in (0 : ℝ)..L, ρ ξ * (l * φ ξ - G ξ) ^ 2 = l ^ 2 * A - 2 * l * I + E := by
      have h1 : ∫ ξ in (0 : ℝ)..L, ρ ξ * (l * φ ξ - G ξ) ^ 2 =
          ∫ ξ in (0 : ℝ)..L, (l ^ 2 * (ρ ξ * φ ξ ^ 2) - 2 * l * (ρ ξ * φ ξ * G ξ) +
            ρ ξ * G ξ ^ 2) :=
        intervalIntegral.integral_congr fun ξ _ => by ring
      rw [h1, intervalIntegral.integral_add ((iA.const_mul _).sub (iI.const_mul _)) iE,
        intervalIntegral.integral_sub (iA.const_mul _) (iI.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hL fun ξ hξ =>
    mul_nonneg (hρ ξ hξ) (sq_nonneg _)
  rcases hA0.eq_or_lt with hA | hA
  · -- `A = 0` forces `I = 0`
    rw [← hA, zero_mul]
    have hI : I = 0 := by
      by_contra hI
      have h := key ((E + 1) / (2 * I))
      rw [← hA] at h
      have : 2 * ((E + 1) / (2 * I)) * I = E + 1 := by field_simp
      linarith
    rw [hI]; norm_num
  · have h := key (I / A)
    have hA0' := hA.ne'
    have : 0 ≤ (E * A - I ^ 2) / A := by
      have e : (I / A) ^ 2 * A - 2 * (I / A) * I + E = (E * A - I ^ 2) / A := by
        field_simp; ring
      rwa [e] at h
    have := (div_nonneg_iff.mp this).resolve_right (fun h => absurd h.2 (not_le.mpr hA))
    nlinarith [this.1]

/-- Classical solutions of `G_t = G'' + εF G' + εμ G` on `(0, ∞) × [0, L]` with
`G(t, 0) = G(t, L) = 0` for `t > 0`. Here `G t ξ` is the value at time `t` and position `ξ`, `Gx`,
`Gxx` are the first two `ξ`-derivatives, and `Gt` is the `t`-derivative. Nothing is required at
`t = 0`: the initial condition is imposed separately, as a limit (this allows initial data that
are incompatible with the boundary condition, as in the cold start-up problem). -/
structure IsHeatSolOn (F : ℝ → ℝ) (ε μ L : ℝ) (G Gx Gxx Gt : ℝ → ℝ → ℝ) : Prop where
  space : ∀ t, 0 < t → ∀ ξ ∈ Icc 0 L,
    HasDerivWithinAt (G t) (Gx t ξ) (Icc 0 L) ξ ∧ HasDerivWithinAt (Gx t) (Gxx t ξ) (Icc 0 L) ξ
  time : ∀ ξ ∈ Icc 0 L, ∀ t, 0 < t → HasDerivAt (fun s => G s ξ) (Gt t ξ) t
  pde : ∀ t, 0 < t → ∀ ξ ∈ Icc 0 L, Gt t ξ = Gxx t ξ + ε * F ξ * Gx t ξ + ε * μ * G t ξ
  bc : ∀ t, 0 < t → G t 0 = 0 ∧ G t L = 0
  cont : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ Icc 0 L)
  cont_t : ContinuousOn (Function.uncurry Gt) (Ioi 0 ×ˢ Icc 0 L)
  cont_x : ∀ t, 0 < t → ContinuousOn (Gx t) (Icc 0 L)

/-- The energy `E(t) = ∫₀ᴸ ρ G(t)²`. -/
noncomputable def energy (F : ℝ → ℝ) (ε L : ℝ) (G : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..L, rho F ε ξ * G t ξ ^ 2

section Energy

variable {μ L : ℝ} {G Gx Gxx Gt : ℝ → ℝ → ℝ}

lemma IsHeatSolOn.continuousOn_slice (hG : IsHeatSolOn F ε μ L G Gx Gxx Gt) {t : ℝ}
    (ht : 0 < t) : ContinuousOn (G t) (Icc 0 L) :=
  hG.cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hξ => ⟨mem_Ioi.mpr ht, hξ⟩

lemma IsHeatSolOn.continuousOn_slice_t (hG : IsHeatSolOn F ε μ L G Gx Gxx Gt) {t : ℝ}
    (ht : 0 < t) : ContinuousOn (Gt t) (Icc 0 L) :=
  hG.cont_t.comp (continuousOn_const.prodMk continuousOn_id) fun _ hξ => ⟨mem_Ioi.mpr ht, hξ⟩

/-- A weighted pairing `t ↦ ∫₀ᴸ w(ξ) Φ(G(t, ξ))` of a function continuous on `(0, ∞) × [0, L]`
is continuous on `(0, ∞)`. -/
theorem continuousOn_param_integral (hL : 0 ≤ L) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 L))
    {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Ioi 0 ×ˢ Icc 0 L)) :
    ContinuousOn (fun t => ∫ ξ in (0 : ℝ)..L, w ξ * Φ (g t ξ)) (Ioi 0) := by
  intro t₀ ht₀
  have ht₀' : (0 : ℝ) < t₀ := ht₀
  -- on `[t₀/2, ∞)`, extend continuously by clamping
  set s := t₀ / 2 with hs
  have hs0 : 0 < s := by positivity
  set c : ℝ × ℝ → ℝ × ℝ := fun p => (max p.1 s, max 0 (min p.2 L)) with hc
  have hcc : Continuous c := (continuous_fst.max continuous_const).prodMk
    (continuous_const.max (continuous_snd.min continuous_const))
  have hcmem : ∀ p, c p ∈ Ioi (0 : ℝ) ×ˢ Icc 0 L := fun p =>
    ⟨mem_Ioi.mpr (hs0.trans_le (le_max_right _ _)), le_max_left _ _,
      max_le hL (min_le_right _ _)⟩
  have hge : Continuous (Function.uncurry g ∘ c) := hg.comp_continuous hcc hcmem
  have hwe : Continuous fun ξ : ℝ => w (max 0 (min ξ L)) :=
    hw.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      fun ξ => ⟨le_max_left _ _, max_le hL (min_le_right _ _)⟩
  have hint : Continuous fun x =>
      ∫ ξ in (0 : ℝ)..L, w (max 0 (min ξ L)) * Φ ((Function.uncurry g ∘ c) (x, ξ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hwe.comp continuous_snd).mul (hΦ.comp hge)) 0 L
  have heq : ∀ t, s ≤ t → (∫ ξ in (0 : ℝ)..L, w (max 0 (min ξ L)) *
      Φ ((Function.uncurry g ∘ c) (t, ξ))) = ∫ ξ in (0 : ℝ)..L, w ξ * Φ (g t ξ) := fun t ht =>
    intervalIntegral.integral_congr fun ξ hξ => by
      rw [uIcc_of_le hL] at hξ
      simp only [Function.comp_apply, Function.uncurry_apply_pair, hc, max_eq_left ht,
        min_eq_left hξ.2, max_eq_right hξ.1]
  refine (hint.continuousAt.congr ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds (show s < t₀ by linarith)] with t ht
  exact heq t (le_of_lt ht)

/-- The energy is continuous on `(0, ∞)`. -/
theorem continuousOn_energy (hFc : ContinuousOn F (Ici 0)) (hL : 0 ≤ L)
    (hG : IsHeatSolOn F ε μ L G Gx Gxx Gt) : ContinuousOn (energy F ε L G) (Ioi 0) :=
  continuousOn_param_integral hL (continuous_rho hFc).continuousOn (continuous_pow 2) hG.cont

/-- The energy is differentiable for `t > 0`, with `E'(t) = ∫₀ᴸ ρ · 2 G G_t`. -/
theorem hasDerivAt_energy (hFc : ContinuousOn F (Ici 0)) (hL : 0 ≤ L)
    (hG : IsHeatSolOn F ε μ L G Gx Gxx Gt) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (energy F ε L G) (∫ ξ in (0 : ℝ)..L, rho F ε ξ * (2 * G t ξ * Gt t ξ)) t := by
  have hρc : ContinuousOn (rho F ε) (Icc 0 L) := (continuous_rho hFc).continuousOn
  have hIoc : Ι (0 : ℝ) L ⊆ Icc 0 L := by
    rw [uIoc_of_le hL]; exact Ioc_subset_Icc_self
  set K := Icc (t / 2) (2 * t) ×ˢ Icc 0 L with hK
  -- (`K ⊆ (0, ∞) × [0, L]`)
  have hKsub2 : K ⊆ Ioi 0 ×ˢ Icc 0 L := prod_mono (fun x hx => mem_Ioi.mpr (by linarith [hx.1]))
    subset_rfl
  have hKc : ContinuousOn (fun p : ℝ × ℝ => rho F ε p.2 * (2 * G p.1 p.2 * Gt p.1 p.2)) K :=
    ((continuous_rho hFc).comp continuous_snd).continuousOn.mul
      ((continuousOn_const.mul (hG.cont.mono hKsub2)).mul (hG.cont_t.mono hKsub2))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hKc
  have hs : Ioo (t / 2) (2 * t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hmeas : ∀ x, 0 < x → AEStronglyMeasurable (fun ξ => rho F ε ξ * G x ξ ^ 2)
      (volume.restrict (Ι (0 : ℝ) L)) := fun x hx =>
    ((hρc.mul ((hG.continuousOn_slice hx).pow 2)).mono hIoc).aestronglyMeasurable
      measurableSet_uIoc
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x ξ => rho F ε ξ * G x ξ ^ 2)
    (F' := fun x ξ => rho F ε ξ * (2 * G x ξ * Gt x ξ)) (bound := fun _ => C) hs
    (Eventually.mono (Ioi_mem_nhds ht) fun x hx => hmeas x hx)
    ((hρc.mul ((hG.continuousOn_slice ht).pow 2)).intervalIntegrable_of_Icc hL)
    (((hρc.mul ((continuousOn_const.mul (hG.continuousOn_slice ht)).mul
      (hG.continuousOn_slice_t ht))).mono hIoc).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun ξ hξ x hx => by
      have := hC (x, ξ) ⟨⟨hx.1.le, hx.2.le⟩, hIoc hξ⟩
      simpa using this)
    intervalIntegrable_const
    (Eventually.of_forall fun ξ hξ x hx => by
      have hx0 : 0 < x := by linarith [hx.1]
      exact (((hG.time ξ (hIoc hξ) x hx0).pow 2).const_mul (rho F ε ξ)).congr_deriv (by ring))
  exact h.2

/-- **Energy identity.** For `t > 0`, `∫₀ᴸ ρ · 2 G G_t = -2 ∫₀ᴸ ρ G_ξ² + 2εμ E(t)`. -/
theorem energy_deriv_eq (hFc : ContinuousOn F (Ici 0)) (hL : 0 < L)
    (hG : IsHeatSolOn F ε μ L G Gx Gxx Gt) {t : ℝ} (ht : 0 < t) :
    ∫ ξ in (0 : ℝ)..L, rho F ε ξ * (2 * G t ξ * Gt t ξ) =
      -2 * (∫ ξ in (0 : ℝ)..L, rho F ε ξ * Gx t ξ ^ 2) + 2 * (ε * μ) * energy F ε L G t := by
  have hρc : ContinuousOn (rho F ε) (Icc 0 L) := (continuous_rho hFc).continuousOn
  have hFcL : ContinuousOn F (Icc 0 L) := hFc.mono Icc_subset_Ici_self
  have hGc := hG.continuousOn_slice ht
  have hGxc := hG.cont_x t ht
  have hGtc := hG.continuousOn_slice_t ht
  -- `Gxx` is continuous (from the equation)
  have hGxxc : ContinuousOn (Gxx t) (Icc 0 L) := by
    have hc : ContinuousOn (fun ξ => Gt t ξ - ε * F ξ * Gx t ξ - ε * μ * G t ξ) (Icc 0 L) :=
      (hGtc.sub ((continuousOn_const.mul hFcL).mul hGxc)).sub (continuousOn_const.mul hGc)
    refine hc.congr fun ξ hξ => ?_
    change Gxx t ξ = Gt t ξ - ε * F ξ * Gx t ξ - ε * μ * G t ξ
    rw [hG.pde t ht ξ hξ]
    ring
  set v' : ℝ → ℝ := fun ξ => ε * F ξ * rho F ε ξ * Gx t ξ + rho F ε ξ * Gxx t ξ with hv'
  have hv'c : ContinuousOn v' (Icc 0 L) :=
    (((continuousOn_const.mul hFcL).mul hρc).mul hGxc).add (hρc.mul hGxxc)
  have hIcc : ∀ {ξ}, ξ ∈ Ioo (min 0 L) (max 0 L) → ξ ∈ Ioo 0 L := fun hξ => by
    rwa [min_eq_left hL.le, max_eq_right hL.le] at hξ
  -- integration by parts: `∫ G (ρ G_ξ)' = -∫ ρ G_ξ²`
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := G t) (v := fun ξ => rho F ε ξ * Gx t ξ) (u' := Gx t) (v' := v')
    (by rw [uIcc_of_le hL.le]; exact hGc) (by rw [uIcc_of_le hL.le]; exact hρc.mul hGxc)
    (fun ξ hξ => ((hG.space t ht ξ (Ioo_subset_Icc_self (hIcc hξ))).1).hasDerivAt
      (Icc_mem_nhds (hIcc hξ).1 (hIcc hξ).2))
    (fun ξ hξ => by
      have h1 := (hasDerivAt_rho (ε := ε) hFc (hIcc hξ).1.le)
      have h2 := ((hG.space t ht ξ (Ioo_subset_Icc_self (hIcc hξ))).2).hasDerivAt
        (Icc_mem_nhds (hIcc hξ).1 (hIcc hξ).2)
      exact (h1.mul h2).congr_deriv (by simp only [hv']))
    (hGxc.intervalIntegrable_of_Icc hL.le) (hv'c.intervalIntegrable_of_Icc hL.le)
  rw [(hG.bc t ht).1, (hG.bc t ht).2, zero_mul, zero_mul, sub_zero, zero_sub] at hparts
  -- rewrite the left-hand side with the equation
  have hcongr : ∫ ξ in (0 : ℝ)..L, rho F ε ξ * (2 * G t ξ * Gt t ξ) =
      ∫ ξ in (0 : ℝ)..L, (2 * (G t ξ * v' ξ) + 2 * (ε * μ) * (rho F ε ξ * G t ξ ^ 2)) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [uIcc_of_le hL.le] at hξ
    simp only [hG.pde t ht ξ hξ, hv']
    ring
  have i1 : IntervalIntegrable (fun ξ => 2 * (G t ξ * v' ξ)) volume 0 L :=
    (continuousOn_const.mul (hGc.mul hv'c)).intervalIntegrable_of_Icc hL.le
  have i2 : IntervalIntegrable (fun ξ => 2 * (ε * μ) * (rho F ε ξ * G t ξ ^ 2)) volume 0 L :=
    (continuousOn_const.mul (hρc.mul (hGc.pow 2))).intervalIntegrable_of_Icc hL.le
  rw [hcongr, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hparts]
  have e : ∫ ξ in (0 : ℝ)..L, Gx t ξ * (rho F ε ξ * Gx t ξ) =
      ∫ ξ in (0 : ℝ)..L, rho F ε ξ * Gx t ξ ^ 2 :=
    intervalIntegral.integral_congr fun ξ _ => by ring
  rw [e, energy]
  ring

/-- **Proposition 4(1), energy decay.** Let `φ₁ > 0` be a ground state with `q₁ = εμ₁`. Let `G`
be a classical solution of `G_t = G'' + εFG' + εμG` on `(0, ∞) × [0, L]` with
`G(t, 0) = G(t, L) = 0`, whose energy `E(t) = ∫₀ᴸ ρ G(t)²` tends to `E₀` as `t → 0⁺`. Then
`E(t) ≤ e^{-2ε(μ₁ - μ) t} E₀` for `t > 0`. The rate does not depend on `L`. -/
theorem energy_decay (hF : Drift F F' δ) {μ₁ : ℝ} {φ φ' : ℝ → ℝ}
    (hg : GroundState F ε δ μ₁ φ φ') (hL : 0 < L) (hG : IsHeatSolOn F ε μ L G Gx Gxx Gt)
    {E₀ : ℝ} (hE₀ : Tendsto (energy F ε L G) (𝓝[>] 0) (𝓝 E₀)) {t : ℝ} (ht : 0 < t) :
    energy F ε L G t ≤ exp (-(2 * (ε * (μ₁ - μ)) * t)) * E₀ := by
  set lam := 2 * (ε * (μ₁ - μ)) with hlam
  set g : ℝ → ℝ := fun s => energy F ε L G s * exp (lam * s) with hg_def
  have hEc := continuousOn_energy hF.cont hL.le hG
  have hgc : ContinuousOn g (Ioi 0) :=
    hEc.mul ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hgd : ∀ s, 0 < s → HasDerivAt g
      ((∫ ξ in (0 : ℝ)..L, rho F ε ξ * (2 * G s ξ * Gt s ξ)) * exp (lam * s) +
        energy F ε L G s * (exp (lam * s) * lam)) s := fun s hs =>
    (hasDerivAt_energy hF.cont hL.le hG hs).mul
      (((hasDerivAt_id s).const_mul lam).exp.congr_deriv (by simp))
  have hanti : AntitoneOn g (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hgc ?_ ?_
    · rw [interior_Ioi]; exact fun s hs => (hgd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro s hs
      rw [(hgd s hs).deriv, energy_deriv_eq hF.cont hL hG hs]
      have hgap := spectral_gap (ε := ε) hF hg hL (G := G s) (G' := Gx s)
        (fun ξ hξ => (hG.space s hs ξ hξ).1) (hG.cont_x s hs) (hG.bc s hs).1 (hG.bc s hs).2
      have he := exp_pos (lam * s)
      have : -2 * (∫ ξ in (0 : ℝ)..L, rho F ε ξ * Gx s ξ ^ 2) + 2 * (ε * μ) * energy F ε L G s +
          energy F ε L G s * lam ≤ 0 := by
        simp only [energy] at hgap ⊢
        rw [hlam]
        nlinarith
      nlinarith
  -- `g(t) ≤ g(s)` for `0 < s ≤ t`, and `g(s) → E₀` as `s → 0⁺`
  have hglim : Tendsto g (𝓝[>] 0) (𝓝 E₀) := by
    have hc : Continuous fun s : ℝ => exp (lam * s) :=
      continuous_exp.comp (continuous_const.mul continuous_id)
    have h1 : Tendsto (fun s => exp (lam * s)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    simpa using hE₀.mul h1
  have h : g t ≤ E₀ := by
    refine ge_of_tendsto hglim ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)]
      with s hs hst
    exact hanti hs (mem_Ioi.mpr ht) (le_of_lt hst)
  have he := exp_pos (lam * t)
  calc energy F ε L G t = energy F ε L G t * exp (lam * t) * exp (-(lam * t)) := by
        rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    _ ≤ E₀ * exp (-(lam * t)) := mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = exp (-(lam * t)) * E₀ := mul_comm _ _

end Energy

/-- **Pairings vanish with the energy.** If `∫₀ᴸ ρ H(t)² → 0` as `t → 0⁺`, then
`∫₀ᴸ ρ K H(t) → 0` for every continuous `K`. -/
theorem tendsto_pairing_zero (hFc : ContinuousOn F (Ici 0)) {L : ℝ} (hL : 0 ≤ L)
    {H : ℝ → ℝ → ℝ} {K : ℝ → ℝ} (hHc : ∀ t, 0 < t → ContinuousOn (H t) (Icc 0 L))
    (hKc : ContinuousOn K (Icc 0 L))
    (hinit : Tendsto (fun t => ∫ ξ in (0 : ℝ)..L, rho F ε ξ * H t ξ ^ 2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => ∫ ξ in (0 : ℝ)..L, rho F ε ξ * K ξ * H t ξ) (𝓝[>] 0) (𝓝 0) := by
  have hρc : ContinuousOn (rho F ε) (Icc 0 L) := (continuous_rho hFc).continuousOn
  set A := ∫ ξ in (0 : ℝ)..L, rho F ε ξ * K ξ ^ 2 with hA
  set N : ℝ → ℝ := fun t => ∫ ξ in (0 : ℝ)..L, rho F ε ξ * H t ξ ^ 2 with hN
  have hP2 : ∀ t, 0 < t → (∫ ξ in (0 : ℝ)..L, rho F ε ξ * K ξ * H t ξ) ^ 2 ≤ A * N t :=
    fun t ht => pairing_sq_le hL (fun ξ _ => (exp_pos _).le) hρc hKc (hHc t ht)
  have hsq : Tendsto (fun t => √(A * N t)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t => A * N t) (𝓝[>] 0) (𝓝 0) := by
      simpa using hinit.const_mul A
    have := (continuous_sqrt.tendsto 0).comp h0
    rw [Real.sqrt_zero] at this
    exact this
  refine squeeze_zero_norm' ?_ hsq
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hP2 t ht)

/-- **Initial trace of the deviation.** If `∫₀ᴸ ρ H(t)² → 0` as `t → 0⁺`, then
`∫₀ᴸ ρ (H(t) - K)² → ∫₀ᴸ ρ K²`. -/
theorem tendsto_energy_sub (hFc : ContinuousOn F (Ici 0)) {L : ℝ} (hL : 0 ≤ L)
    {H : ℝ → ℝ → ℝ} {K : ℝ → ℝ} (hHc : ∀ t, 0 < t → ContinuousOn (H t) (Icc 0 L))
    (hKc : ContinuousOn K (Icc 0 L))
    (hinit : Tendsto (fun t => ∫ ξ in (0 : ℝ)..L, rho F ε ξ * H t ξ ^ 2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => ∫ ξ in (0 : ℝ)..L, rho F ε ξ * (H t ξ - K ξ) ^ 2) (𝓝[>] 0)
      (𝓝 (∫ ξ in (0 : ℝ)..L, rho F ε ξ * K ξ ^ 2)) := by
  have hρc : ContinuousOn (rho F ε) (Icc 0 L) := (continuous_rho hFc).continuousOn
  set A := ∫ ξ in (0 : ℝ)..L, rho F ε ξ * K ξ ^ 2 with hA
  set P : ℝ → ℝ := fun t => ∫ ξ in (0 : ℝ)..L, rho F ε ξ * K ξ * H t ξ with hP
  set N : ℝ → ℝ := fun t => ∫ ξ in (0 : ℝ)..L, rho F ε ξ * H t ξ ^ 2 with hN
  have hPlim : Tendsto P (𝓝[>] 0) (𝓝 0) := tendsto_pairing_zero hFc hL hHc hKc hinit
  have heq : ∀ t, 0 < t → ∫ ξ in (0 : ℝ)..L, rho F ε ξ * (H t ξ - K ξ) ^ 2 =
      N t - 2 * P t + A := by
    intro t ht
    have iN : IntervalIntegrable (fun ξ => rho F ε ξ * H t ξ ^ 2) volume 0 L :=
      (hρc.mul ((hHc t ht).pow 2)).intervalIntegrable_of_Icc hL
    have iP : IntervalIntegrable (fun ξ => 2 * (rho F ε ξ * K ξ * H t ξ)) volume 0 L :=
      (continuousOn_const.mul ((hρc.mul hKc).mul (hHc t ht))).intervalIntegrable_of_Icc hL
    have iA : IntervalIntegrable (fun ξ => rho F ε ξ * K ξ ^ 2) volume 0 L :=
      (hρc.mul (hKc.pow 2)).intervalIntegrable_of_Icc hL
    have h1 : ∫ ξ in (0 : ℝ)..L, rho F ε ξ * (H t ξ - K ξ) ^ 2 =
        ∫ ξ in (0 : ℝ)..L, (rho F ε ξ * H t ξ ^ 2 - 2 * (rho F ε ξ * K ξ * H t ξ) +
          rho F ε ξ * K ξ ^ 2) :=
      intervalIntegral.integral_congr fun ξ _ => by ring
    rw [h1, intervalIntegral.integral_add (iN.sub iP) iA, intervalIntegral.integral_sub iN iP,
      intervalIntegral.integral_const_mul]
  have hlim : Tendsto (fun t => N t - 2 * P t + A) (𝓝[>] 0) (𝓝 (0 - 2 * 0 + A)) :=
    ((hinit.sub (hPlim.const_mul 2)).add tendsto_const_nhds)
  rw [show (0 : ℝ) - 2 * 0 + A = A by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (heq t ht).symm

/-- The deviation `G = H - H_L` of a start-up solution from the stationary solution solves the
homogeneous problem. -/
theorem isHeatSolOn_sub {μ L : ℝ} {K K' : ℝ → ℝ} (hK : IsSol F ε μ K K') (hK0 : K 0 = 1)
    (hKL : K L = 0) {H Hx Hxx Ht : ℝ → ℝ → ℝ}
    (hspace : ∀ t, 0 < t → ∀ ξ ∈ Icc 0 L,
      HasDerivWithinAt (H t) (Hx t ξ) (Icc 0 L) ξ ∧ HasDerivWithinAt (Hx t) (Hxx t ξ) (Icc 0 L) ξ)
    (htime : ∀ ξ ∈ Icc 0 L, ∀ t, 0 < t → HasDerivAt (fun s => H s ξ) (Ht t ξ) t)
    (hpde : ∀ t, 0 < t → ∀ ξ ∈ Icc 0 L, Ht t ξ = Hxx t ξ + ε * F ξ * Hx t ξ + ε * μ * H t ξ)
    (hbc : ∀ t, 0 < t → H t 0 = 1 ∧ H t L = 0)
    (hcont : ContinuousOn (Function.uncurry H) (Ioi 0 ×ˢ Icc 0 L))
    (hcont_t : ContinuousOn (Function.uncurry Ht) (Ioi 0 ×ˢ Icc 0 L))
    (hcont_x : ∀ t, 0 < t → ContinuousOn (Hx t) (Icc 0 L)) :
    IsHeatSolOn F ε μ L (fun t ξ => H t ξ - K ξ) (fun t ξ => Hx t ξ - K' ξ)
      (fun t ξ => Hxx t ξ - (-(ε * F ξ * K' ξ) - ε * μ * K ξ)) Ht := by
  have hKc := hK.continuousOn
  refine ⟨fun t ht ξ hξ => ?_, fun ξ hξ t ht => ?_, fun t ht ξ hξ => ?_, fun t ht => ?_, ?_,
    hcont_t, fun t ht => ?_⟩
  · exact ⟨(hspace t ht ξ hξ).1.sub ((hK ξ hξ.1).1.mono Icc_subset_Ici_self),
      (hspace t ht ξ hξ).2.sub ((hK ξ hξ.1).2.mono Icc_subset_Ici_self)⟩
  · exact (htime ξ hξ t ht).sub_const _
  · rw [hpde t ht ξ hξ]; ring
  · simp [(hbc t ht).1, (hbc t ht).2, hK0, hKL]
  · exact hcont.sub ((hKc.1.mono Icc_subset_Ici_self).comp continuousOn_snd fun p hp => hp.2)
  · exact (hcont_x t ht).sub (hKc.2.mono Icc_subset_Ici_self)

/-- **Proposition 4(1), the cold start-up problem on `[0, L]`.** Let `φ₁ > 0` be a ground state
with `q₁ = εμ₁`. Let `H` be a classical solution of `H_t = H'' + εF H' + εμ H` on
`(0, ∞) × [0, L]` with `H(t, 0) = 1`, `H(t, L) = 0` for `t > 0`, starting from the cold state in the
sense that `∫₀ᴸ ρ H(t)² → 0` as `t → 0⁺`. (The data `H(t, 0) = 1`, `H(0, ξ) = 0` are incompatible at
the corner, so `H` cannot be continuous at `(0, 0)`; the initial condition holds in `L²_ρ`.) Let
`H_L` be the stationary solution with `H_L(0) = 1`, `H_L(L) = 0`. Then for `t > 0`
`∫₀ᴸ ρ (H(t) - H_L)² ≤ e^{-2(q₁ - q) t} ∫₀ᴸ ρ H_L²`. -/
theorem prop4_startup (hF : Drift F F' δ) {μ₁ : ℝ} {φ φ' : ℝ → ℝ}
    (hg : GroundState F ε δ μ₁ φ φ') {μ L : ℝ} (hL : 0 < L) {K K' : ℝ → ℝ}
    (hK : IsSol F ε μ K K') (hK0 : K 0 = 1) (hKL : K L = 0) {H Hx Hxx Ht : ℝ → ℝ → ℝ}
    (hspace : ∀ t, 0 < t → ∀ ξ ∈ Icc 0 L,
      HasDerivWithinAt (H t) (Hx t ξ) (Icc 0 L) ξ ∧ HasDerivWithinAt (Hx t) (Hxx t ξ) (Icc 0 L) ξ)
    (htime : ∀ ξ ∈ Icc 0 L, ∀ t, 0 < t → HasDerivAt (fun s => H s ξ) (Ht t ξ) t)
    (hpde : ∀ t, 0 < t → ∀ ξ ∈ Icc 0 L, Ht t ξ = Hxx t ξ + ε * F ξ * Hx t ξ + ε * μ * H t ξ)
    (hbc : ∀ t, 0 < t → H t 0 = 1 ∧ H t L = 0)
    (hinit : Tendsto (fun t => ∫ ξ in (0 : ℝ)..L, rho F ε ξ * H t ξ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hcont : ContinuousOn (Function.uncurry H) (Ioi 0 ×ˢ Icc 0 L))
    (hcont_t : ContinuousOn (Function.uncurry Ht) (Ioi 0 ×ˢ Icc 0 L))
    (hcont_x : ∀ t, 0 < t → ContinuousOn (Hx t) (Icc 0 L)) {t : ℝ} (ht : 0 < t) :
    ∫ ξ in (0 : ℝ)..L, rho F ε ξ * (H t ξ - K ξ) ^ 2 ≤
      exp (-(2 * (ε * (μ₁ - μ)) * t)) * ∫ ξ in (0 : ℝ)..L, rho F ε ξ * K ξ ^ 2 := by
  have hGsol := isHeatSolOn_sub hK hK0 hKL hspace htime hpde hbc hcont hcont_t hcont_x
  have hHc : ∀ t, 0 < t → ContinuousOn (H t) (Icc 0 L) := fun t ht =>
    hcont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hξ => ⟨mem_Ioi.mpr ht, hξ⟩
  exact energy_decay hF hg hL hGsol (tendsto_energy_sub hF.cont hL.le hHc
    (hK.continuousOn.1.mono Icc_subset_Ici_self) hinit) ht

/-- **Proposition 5(2), start-up for `F = ξ`.** For `F = ξ` the ground state `ξ e^{-εξ²/2}` has
`q₁ = 2ε` (`Spectral.prop4_S0`). So every classical cold start-up solution on `[0, L]` (in the sense
of `prop4_startup`) satisfies `∫₀ᴸ ρ (H(t) - H_L)² ≤ e^{-2ε(2 - μ) t} ∫₀ᴸ ρ H_L²` for `t > 0`:
for `μ < 2` it converges to the stationary solution, uniformly in `L`. -/
theorem prop5_startup_S0 (hε : 0 < ε) {μ L : ℝ} (hL : 0 < L) {K K' : ℝ → ℝ}
    (hK : IsSol (fun ξ => ξ + 0) ε μ K K') (hK0 : K 0 = 1) (hKL : K L = 0)
    {H Hx Hxx Ht : ℝ → ℝ → ℝ}
    (hspace : ∀ t, 0 < t → ∀ ξ ∈ Icc 0 L,
      HasDerivWithinAt (H t) (Hx t ξ) (Icc 0 L) ξ ∧ HasDerivWithinAt (Hx t) (Hxx t ξ) (Icc 0 L) ξ)
    (htime : ∀ ξ ∈ Icc 0 L, ∀ t, 0 < t → HasDerivAt (fun s => H s ξ) (Ht t ξ) t)
    (hpde : ∀ t, 0 < t → ∀ ξ ∈ Icc 0 L,
      Ht t ξ = Hxx t ξ + ε * (ξ + 0) * Hx t ξ + ε * μ * H t ξ)
    (hbc : ∀ t, 0 < t → H t 0 = 1 ∧ H t L = 0)
    (hinit : Tendsto (fun t => ∫ ξ in (0 : ℝ)..L, rho (fun ξ => ξ + 0) ε ξ * H t ξ ^ 2) (𝓝[>] 0)
      (𝓝 0))
    (hcont : ContinuousOn (Function.uncurry H) (Ioi 0 ×ˢ Icc 0 L))
    (hcont_t : ContinuousOn (Function.uncurry Ht) (Ioi 0 ×ˢ Icc 0 L))
    (hcont_x : ∀ t, 0 < t → ContinuousOn (Hx t) (Icc 0 L)) {t : ℝ} (ht : 0 < t) :
    ∫ ξ in (0 : ℝ)..L, rho (fun ξ => ξ + 0) ε ξ * (H t ξ - K ξ) ^ 2 ≤
      exp (-(2 * (ε * (2 - μ)) * t)) * ∫ ξ in (0 : ℝ)..L, rho (fun ξ => ξ + 0) ε ξ * K ξ ^ 2 :=
  prop4_startup (Nanofluid.Shifted.drift_linear 0) (prop4_S0 hε le_rfl).2.1 hL hK hK0 hKL hspace
    htime hpde hbc hinit hcont hcont_t hcont_x ht

end Nanofluid.Evolution
