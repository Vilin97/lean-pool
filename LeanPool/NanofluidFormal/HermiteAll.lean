/-
Copyright (c) 2026 Bibek Nagpal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bibek Nagpal
-/
module

public import LeanPool.NanofluidFormal.CriticalValue
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
Hermite functions `H_ν` of every real order, and Proposition 5(1),(2) of the paper for every
`μ ≥ 0` (`F = ξ + S`).

`Shifted.hermiteH ν` is defined by an integral representation for `ν < 1`. For larger orders we
use the three-term recurrence `H_{ν+1}(z) = 2z H_ν(z) - 2ν H_{ν-1}(z)`: for `ν₀ ∈ [0, 1)` the
sequence `hseq ν₀ z k = H_{ν₀-2+k}(z)` starts from the integral representation at `k = 0, 1` and
continues by the recurrence; `hermite ν z` reads off the right entry. We prove
* the recurrence for `hermiteH` itself on `ν < 0` (so `hermite` is consistent);
* `H_ν' = 2ν H_{ν-1}` for every order (`hasDerivAt_hseq`);
* `H_ν(0) = 2^ν √π / Γ((1-ν)/2)` for every `ν` (`hermite_zero`).

With these, `e^{-σ²(ξ+S)²} H_{μ-1}(σ(ξ+S))`, `σ = √(ε/2)`, is the fast solution for every
`μ ≥ 0` (`isSol_E`, `fast_E`). This gives the paper's Proposition 5(1) for every `μ ≥ 0` and
every `S` (`prop5_selected_all`). At `S = 0` the resonances are exactly `μ ∈ {2, 4, 6, …}`, i.e.
`q_k = 2kε`, and off them the Nusselt number is the closed form `√(2cD) Γ(1-μ/2)/Γ((1-μ)/2)`
(`prop5_S0_all`).
-/

@[expose] public section

open Filter Topology Set Asymptotics Real

namespace Nanofluid.HermiteAll

open Nanofluid.SlowMode Nanofluid.SelectedGeneral Nanofluid.Exact Nanofluid.Shifted

/-! ### Hermite functions of order `< 1` -/

/-- The recurrence `H_{ν+1} = 2z H_ν - 2ν H_{ν-1}` for `ν < 0` (from the definitions). -/
lemma hermiteH_rec {ν : ℝ} (hν : ν < 0) (z : ℝ) :
    hermiteH (ν + 1) z = 2 * z * hermiteH ν z - 2 * ν * hermiteH (ν - 1) z := by
  rw [hermiteH_of_neg hν, hermiteH_of_neg (ν := ν - 1) (by linarith)]
  unfold hermiteH
  have hΓ : Gamma (-(ν - 1)) = -ν * Gamma (-ν) := by
    rw [show -(ν - 1) = -ν + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hΓpos := Gamma_pos_of_pos (show 0 < -ν by linarith)
  have hν0 : ν ≠ 0 := by linarith
  rw [hΓ, show 1 - (ν + 1) = -ν by ring, show -(ν + 1) = -ν - 1 by ring,
    show -(ν - 1) - 1 = -ν by ring]
  field_simp
  ring

/-- `H_ν' = 2ν H_{ν-1}` for `ν < 1`. -/
lemma hasDerivAt_hermiteH {ν : ℝ} (hν : ν < 1) (z : ℝ) :
    HasDerivAt (hermiteH ν) (2 * ν * hermiteH (ν - 1) z) z := by
  rw [hermiteH_of_neg (show ν - 1 < 0 by linarith), show -(ν - 1) - 1 = -ν by ring,
    show -(ν - 1) = 1 - ν by ring]
  have hΓ1 := Gamma_pos_of_pos (show 0 < 1 - ν by linarith)
  rcases lt_or_ge ν 0 with hneg | hnn
  · have hf : hermiteH ν = fun z => M (-ν - 1) z / Gamma (-ν) :=
      funext (hermiteH_of_neg hneg)
    rw [hf]
    have hΓ : Gamma (1 - ν) = -ν * Gamma (-ν) := by
      rw [show 1 - ν = -ν + 1 by ring, Real.Gamma_add_one (by linarith)]
    refine ((hasDerivAt_M (s := -ν - 1) (by linarith) z).div_const _).congr_deriv ?_
    rw [hΓ, show -ν - 1 + 1 = -ν by ring]
    have hΓpos := Gamma_pos_of_pos (show 0 < -ν by linarith)
    have hν0 : ν ≠ 0 := by linarith
    field_simp
  · have hd : HasDerivAt (fun z => 2 * (z * M (-ν) z + M (1 - ν) z) / Gamma (1 - ν))
        (2 * (1 * M (-ν) z + z * (-2 * M (-ν + 1) z) + -2 * M (1 - ν + 1) z) / Gamma (1 - ν)) z :=
      ((((hasDerivAt_id' z).fun_mul (hasDerivAt_M (by linarith) z)).fun_add
        (hasDerivAt_M (by linarith) z)).const_mul 2).div_const _
    refine hd.congr_deriv ?_
    have hibp := M_ibp (s := -ν) (by linarith) z
    rw [show -ν + 1 + 1 = 1 - ν + 1 by ring, show -ν + 1 = 1 - ν by ring] at hibp
    rw [show -ν + 1 = 1 - ν by ring]
    field_simp
    linear_combination hibp

/-- `H_ν(0) = 2^ν √π / Γ((1-ν)/2)` for `ν < 1` (Legendre's duplication formula). -/
lemma hermiteH_zero {ν : ℝ} (hν : ν < 1) :
    hermiteH ν 0 = (2 : ℝ) ^ ν * √π / Gamma ((1 - ν) / 2) := by
  unfold hermiteH
  rw [zero_mul, zero_add, M_zero (by linarith), show (1 - ν + 1) / 2 = (1 - ν) / 2 + 1 / 2 by ring]
  have hdup := Real.Gamma_mul_Gamma_add_half ((1 - ν) / 2)
  rw [show 2 * ((1 - ν) / 2) = 1 - ν by ring, show 1 - (1 - ν) = ν by ring] at hdup
  have hΓ1 := Gamma_pos_of_pos (show 0 < 1 - ν by linarith)
  have hΓ2 := Gamma_pos_of_pos (show 0 < (1 - ν) / 2 by linarith)
  rw [div_eq_div_iff hΓ1.ne' hΓ2.ne']
  linear_combination hdup

/-! ### Hermite functions of every order -/

/-- `hseq ν₀ z k = H_{ν₀ - 2 + k}(z)`: the integral representation for `k = 0, 1`, then the
three-term recurrence. -/
noncomputable def hseq (ν₀ z : ℝ) : ℕ → ℝ
  | 0 => hermiteH (ν₀ - 2) z
  | 1 => hermiteH (ν₀ - 1) z
  | n + 2 => 2 * z * hseq ν₀ z (n + 1) - 2 * (ν₀ - 1 + n) * hseq ν₀ z n

lemma hseq_zero' (ν₀ z : ℝ) : hseq ν₀ z 0 = hermiteH (ν₀ - 2) z := rfl
lemma hseq_one (ν₀ z : ℝ) : hseq ν₀ z 1 = hermiteH (ν₀ - 1) z := rfl
lemma hseq_succ_succ (ν₀ z : ℝ) (n : ℕ) :
    hseq ν₀ z (n + 2) = 2 * z * hseq ν₀ z (n + 1) - 2 * (ν₀ - 1 + n) * hseq ν₀ z n := rfl

lemma hseq_two {ν₀ : ℝ} (h1 : ν₀ < 1) (z : ℝ) : hseq ν₀ z 2 = hermiteH ν₀ z := by
  rw [hseq_succ_succ, hseq_one, hseq_zero']
  have := hermiteH_rec (ν := ν₀ - 1) (by linarith) z
  rw [show ν₀ - 1 + 1 = ν₀ by ring, show ν₀ - 1 - 1 = ν₀ - 2 by ring] at this
  rw [this]; push_cast; ring

/-- `H_ν' = 2ν H_{ν-1}` for every order: `(hseq ν₀ · (k+1))' = 2(ν₀ - 1 + k) hseq ν₀ · k`. -/
lemma hasDerivAt_hseq {ν₀ : ℝ} (h1 : ν₀ < 1) (k : ℕ) (z : ℝ) :
    HasDerivAt (fun z => hseq ν₀ z (k + 1)) (2 * (ν₀ - 1 + k) * hseq ν₀ z k) z := by
  suffices h : ∀ k : ℕ, (∀ z, HasDerivAt (fun z => hseq ν₀ z (k + 1))
      (2 * (ν₀ - 1 + k) * hseq ν₀ z k) z) ∧ (∀ z, HasDerivAt (fun z => hseq ν₀ z (k + 2))
      (2 * (ν₀ - 1 + (k + 1 : ℕ)) * hseq ν₀ z (k + 1)) z) from (h k).1 z
  intro k
  induction k with
  | zero =>
    refine ⟨fun z => ?_, fun z => ?_⟩
    · have := hasDerivAt_hermiteH (ν := ν₀ - 1) (by linarith) z
      rw [show ν₀ - 1 - 1 = ν₀ - 2 by ring] at this
      simpa [hseq_one, hseq_zero'] using this
    · have hf : (fun z => hseq ν₀ z (0 + 2)) = hermiteH ν₀ := funext (hseq_two h1)
      rw [hf]
      refine (hasDerivAt_hermiteH h1 z).congr_deriv ?_
      simp [hseq_one]
  | succ k ih =>
    refine ⟨ih.2, fun z => ?_⟩
    have hf : (fun z => hseq ν₀ z (k + 1 + 2)) = fun z =>
        2 * z * hseq ν₀ z (k + 2) - 2 * (ν₀ - 1 + (k + 1 : ℕ)) * hseq ν₀ z (k + 1) := by
      funext z; rw [hseq_succ_succ]
    rw [hf]
    have hd := ((((hasDerivAt_id' z).const_mul 2).fun_mul (ih.2 z)).fun_sub
      ((ih.1 z).const_mul (2 * (ν₀ - 1 + (k + 1 : ℕ)))))
    refine hd.congr_deriv ?_
    rw [show k + 1 + 1 = k + 2 by ring, hseq_succ_succ]
    push_cast
    ring

/-- The Hermite function `H_ν` of every real order. -/
noncomputable def hermite (ν z : ℝ) : ℝ :=
  if ν < 1 then hermiteH ν z else hseq (ν - ⌊ν⌋₊) z (⌊ν⌋₊ + 2)

lemma hermite_of_lt_one {ν : ℝ} (h : ν < 1) (z : ℝ) : hermite ν z = hermiteH ν z := by
  simp [hermite, h]

/-- `hermite (ν₀ - 2 + k) = hseq ν₀ · k` for `ν₀ ∈ [0, 1)`. -/
lemma hermite_eq_hseq {ν₀ : ℝ} (h0 : 0 ≤ ν₀) (h1 : ν₀ < 1) (k : ℕ) (z : ℝ) :
    hermite (ν₀ - 2 + k) z = hseq ν₀ z k := by
  match k with
  | 0 => rw [hermite_of_lt_one (by push_cast; linarith)]; simp [hseq_zero']
  | 1 => rw [hermite_of_lt_one (by push_cast; linarith)]; simp [hseq_one]; ring_nf
  | 2 =>
    rw [hermite_of_lt_one (by push_cast; linarith), hseq_two h1]
    push_cast; ring_nf
  | m + 3 =>
    have hge : ¬ (ν₀ - 2 + ((m + 3 : ℕ) : ℝ) < 1) := by
      push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hfl : ⌊ν₀ - 2 + ((m + 3 : ℕ) : ℝ)⌋₊ = m + 1 := by
      rw [Nat.floor_eq_iff (by push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])]
      push_cast; constructor <;> linarith
    simp only [hermite, hge, ↓reduceIte, hfl]
    congr 1
    push_cast; ring

/-- `H_ν(0) = 2^ν √π / Γ((1-ν)/2)` for every real `ν`. -/
lemma hseq_at_zero {ν₀ : ℝ} (h1 : ν₀ < 1) (k : ℕ) :
    hseq ν₀ 0 k = (2 : ℝ) ^ (ν₀ - 2 + k) * √π / Gamma ((1 - (ν₀ - 2 + k)) / 2) := by
  suffices h : ∀ k : ℕ, hseq ν₀ 0 k = (2 : ℝ) ^ (ν₀ - 2 + k) * √π / Gamma ((1 - (ν₀ - 2 + k)) / 2)
      ∧ hseq ν₀ 0 (k + 1) =
        (2 : ℝ) ^ (ν₀ - 2 + (k + 1 : ℕ)) * √π / Gamma ((1 - (ν₀ - 2 + (k + 1 : ℕ))) / 2) from
    (h k).1
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [hseq_zero', hermiteH_zero (by linarith)]; simp
    · rw [hseq_one, hermiteH_zero (by linarith)]; push_cast; ring_nf
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [show k + 1 + 1 = k + 2 by ring, hseq_succ_succ, ih.1, mul_zero, zero_mul, zero_sub]
    set ν := ν₀ - 1 + (k : ℝ) with hνdef
    have e1 : ν₀ - 2 + ((k + 2 : ℕ) : ℝ) = ν + 1 := by rw [hνdef]; push_cast; ring
    have e0 : ν₀ - 2 + (k : ℝ) = ν - 1 := by rw [hνdef]; ring
    rw [e1, e0, show (1 - (ν + 1)) / 2 = -ν / 2 by ring,
      show (1 - (ν - 1)) / 2 = -ν / 2 + 1 by ring]
    rcases eq_or_ne ν 0 with h0 | h0
    · rw [h0]; simp
    rw [Real.Gamma_add_one (by intro h; apply h0; linarith)]
    rcases eq_or_ne (Gamma (-ν / 2)) 0 with hg | hg
    · rw [hg]; simp
    rw [Real.rpow_add_one two_ne_zero, Real.rpow_sub_one two_ne_zero]
    field_simp

lemma hermite_zero (ν : ℝ) : hermite ν 0 = (2 : ℝ) ^ ν * √π / Gamma ((1 - ν) / 2) := by
  rcases lt_or_ge ν 1 with h | h
  · rw [hermite_of_lt_one h, hermiteH_zero h]
  · have hn : ¬ ν < 1 := not_lt.mpr h
    simp only [hermite, hn, ↓reduceIte]
    have hfl0 : 0 ≤ ν - ⌊ν⌋₊ := sub_nonneg.mpr (Nat.floor_le (by linarith))
    have hfl1 : ν - ⌊ν⌋₊ < 1 := by linarith [Nat.lt_floor_add_one ν]
    rw [hseq_at_zero hfl1]
    have e : ν - ⌊ν⌋₊ - 2 + ((⌊ν⌋₊ + 2 : ℕ) : ℝ) = ν := by push_cast; ring
    rw [e]

/-! ### The fast solution for every `μ ≥ 0` -/

section Fast

variable {ε S μ₀ : ℝ}

/-- `E k ξ = e^{-σ²(ξ+S)²} H_{μ₀-2+k}(σ(ξ+S))` with `σ = √(ε/2)`. For `μ = μ₀ + n` the fast
solution is `E (n+1)` (`isSol_E`, `fast_E`). -/
noncomputable def E (ε S μ₀ : ℝ) (k : ℕ) (ξ : ℝ) : ℝ :=
  exp (-(√(ε / 2) ^ 2 * (ξ + S) ^ 2)) * hseq μ₀ (√(ε / 2) * (ξ + S)) k

lemma hasDerivAt_E (h1 : μ₀ < 1) (k : ℕ) (ξ : ℝ) :
    HasDerivAt (E ε S μ₀ (k + 1)) (-√(ε / 2) * E ε S μ₀ (k + 2) ξ) ξ := by
  set σ := √(ε / 2) with hσdef
  have hs : HasDerivAt (fun ξ => σ * (ξ + S)) σ ξ := by
    simpa using ((hasDerivAt_id ξ).add_const S).const_mul σ
  have hE : HasDerivAt (fun ξ => exp (-(σ ^ 2 * (ξ + S) ^ 2)))
      (-(2 * σ ^ 2 * (ξ + S)) * exp (-(σ ^ 2 * (ξ + S) ^ 2))) ξ := by
    have := ((((hasDerivAt_id ξ).add_const S).pow 2).const_mul (σ ^ 2)).fun_neg.exp
    refine this.congr_deriv ?_
    simp; ring
  have hH := (hasDerivAt_hseq h1 k (σ * (ξ + S))).comp ξ hs
  refine (hE.fun_mul hH).congr_deriv ?_
  simp only [E, hseq_succ_succ, ← hσdef, Function.comp_apply]
  ring

/-- `E (n+1)` solves the flat equation with `F = ξ + S` and `μ = μ₀ + n`. -/
theorem isSol_E (hε : 0 < ε) (h1 : μ₀ < 1) (n : ℕ) :
    IsSol (fun ξ => ξ + S) ε (μ₀ + n) (E ε S μ₀ (n + 1))
      (fun ξ => -√(ε / 2) * E ε S μ₀ (n + 2) ξ) := by
  intro t _
  refine ⟨(hasDerivAt_E h1 n t).hasDerivWithinAt, ?_⟩
  refine (((hasDerivAt_E h1 (n + 1) t).const_mul (-√(ε / 2))).congr_deriv ?_).hasDerivWithinAt
  have hσ2 : √(ε / 2) ^ 2 = ε / 2 := sq_sqrt (by positivity)
  simp only [E]
  rw [show n + 1 + 2 = (n + 1) + 2 from rfl, hseq_succ_succ μ₀ _ (n + 1)]
  set σ := √(ε / 2) with hσdef
  have hε' : ε = 2 * σ ^ 2 := by rw [hσ2]; ring
  clear_value σ
  subst hε'
  push_cast
  ring

/-- A function `c` constant on `[0, ∞)` with `(ξ+δ)^μ c → 0`, `μ ≥ 0`, vanishes. -/
lemma const_fast {δ μ c : ℝ} (hμ : 0 ≤ μ)
    (h : Tendsto (fun ξ => (ξ + δ) ^ μ * c) atTop (𝓝 0)) : c = 0 := by
  by_contra hc
  have h2 : Tendsto (fun ξ => |(ξ + δ) ^ μ * c|) atTop (𝓝 0) := by simpa using h.abs
  have hle : ∀ᶠ ξ in atTop, |c| ≤ |(ξ + δ) ^ μ * c| := eventually_atTop.mpr ⟨1 - δ, fun ξ hξ => by
    rw [abs_mul, abs_of_nonneg (rpow_nonneg (by linarith) _)]
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow (by linarith) hμ)⟩
  exact hc (abs_nonpos_iff.mp (ge_of_tendsto h2 hle))

/-- `E (n+1)` is nontrivial and fast: `(ξ+S)^{μ₀+n} E (n+1) → 0`. The step `n → n+1` is the
derivative trick: `E (n+2) = -σ⁻¹ E (n+1)'`, and the derivative of a fast solution for `μ` is
fast for `μ + 1` (`SlowMode.slow_limit`). -/
theorem fast_E (hε : 0 < ε) (h0 : 0 ≤ μ₀) (h1 : μ₀ < 1) (n : ℕ) :
    (E ε S μ₀ (n + 1) 0 ≠ 0 ∨ E ε S μ₀ (n + 2) 0 ≠ 0) ∧
    Tendsto (fun ξ => (ξ + S) ^ (μ₀ + n) * E ε S μ₀ (n + 1) ξ) atTop (𝓝 0) := by
  have hσ : 0 < √(ε / 2) := sqrt_pos.mpr (by positivity)
  induction n with
  | zero =>
    obtain ⟨H, H', -, -, hHo, hform, -⟩ := prop5_selected (D := 1) (S := S) hε one_pos h0 h1
    have hΓ := Gamma_pos_of_pos (show 0 < 1 - μ₀ by linarith)
    have hMS := M_pos (s := -μ₀) (by linarith) (√(ε / 2) * S)
    set K := exp (-(√(ε / 2) ^ 2 * S ^ 2)) * M (-μ₀) (√(ε / 2) * S) / Gamma (1 - μ₀) with hK
    have hE1 : ∀ ξ, E ε S μ₀ 1 ξ = K * H ξ := fun ξ => by
      simp only [E, hseq_one, hK]
      rw [hform ξ, hermiteH_of_neg (by linarith), show -(μ₀ - 1) - 1 = -μ₀ by ring,
        show -(μ₀ - 1) = 1 - μ₀ by ring]
      have e : exp (-(√(ε / 2) ^ 2 * (ξ + S) ^ 2)) =
          exp (-(√(ε / 2) ^ 2 * ((ξ + S) ^ 2 - S ^ 2))) * exp (-(√(ε / 2) ^ 2 * S ^ 2)) := by
        rw [← Real.exp_add]; ring_nf
      rw [e]
      field_simp
    refine ⟨Or.inl ?_, ?_⟩
    · change exp _ * hermiteH (μ₀ - 1) _ ≠ 0
      exact (mul_pos (exp_pos _) (hermiteH_pos (by linarith) _)).ne'
    · have h := (isLittleO_iff_tendsto.mp hHo).const_mul K
      rw [mul_zero] at h
      refine h.congr fun ξ => ?_
      simp only [Nat.cast_zero, add_zero, zero_add, hE1]
      ring
  | succ n ih =>
    obtain ⟨hn, hlim⟩ := ih
    obtain ⟨ℓ, hℓ, hℓ'⟩ := (isSol_E (S := S) hε h1 n).limit (drift_linear S) hε
    rw [tendsto_nhds_unique hℓ hlim, mul_zero, neg_zero] at hℓ'
    refine ⟨?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      have z := (isSol_E (S := S) hε h1 (n + 1)).eq_zero (drift_linear S).cont hcon.1
        (by simp [hcon.2])
      have hc : ∀ y, 0 ≤ y → E ε S μ₀ (n + 1) y = E ε S μ₀ (n + 1) 0 := fun y hy =>
        constant_of_has_deriv_right_zero (f := E ε S μ₀ (n + 1)) (a := 0) (b := y)
          (fun x _ => (hasDerivAt_E h1 n x).continuousAt.continuousWithinAt)
          (fun x hx => by
            have h0' : E ε S μ₀ (n + 2) x = 0 := (z x (mem_Ici.mpr hx.1)).1
            exact (hasDerivAt_E h1 n x).hasDerivWithinAt.congr_deriv (by rw [h0', mul_zero]))
          y ⟨hy, le_rfl⟩
      have hc0 : E ε S μ₀ (n + 1) 0 = 0 := const_fast (δ := S) (μ := μ₀ + n) (by positivity)
        (hlim.congr' (eventually_atTop.mpr ⟨0, fun y hy => by rw [hc y hy]⟩))
      have h20 : E ε S μ₀ (n + 2) 0 = 0 := (z 0 (mem_Ici.mpr le_rfl)).1
      rcases hn with h | h
      · exact h hc0
      · exact h h20
    · have e : μ₀ + ((n + 1 : ℕ) : ℝ) = μ₀ + n + 1 := by push_cast; ring
      rw [e]
      change Tendsto (fun ξ => (ξ + S) ^ (μ₀ + n + 1) * E ε S μ₀ (n + 2) ξ) atTop (𝓝 0)
      have h2 := hℓ'.const_mul (-(√(ε / 2))⁻¹)
      rw [mul_zero] at h2
      refine h2.congr fun ξ => ?_
      field_simp

end Fast

/-! ### Proposition 5(1),(2) for every `μ ≥ 0` -/

/-- Proposition 5(1) for `μ = μ₀ + n`, `μ₀ ∈ [0, 1)`, `n ∈ ℕ`, in terms of `hseq`. -/
theorem prop5_selected_nat {ε D μ₀ S : ℝ} (hε : 0 < ε) (h0 : 0 ≤ μ₀) (h1 : μ₀ < 1) (n : ℕ) :
    ((∃ H H' : ℝ → ℝ, IsSol (fun ξ => ξ + S) ε (μ₀ + n) H H' ∧ H 0 = 1 ∧
      (H =o[atTop] fun ξ => (ξ + S) ^ (-(μ₀ + n)))) ↔ hseq μ₀ (√(ε / 2) * S) (n + 1) ≠ 0) ∧
    (hseq μ₀ (√(ε / 2) * S) (n + 1) ≠ 0 →
      ∃ H H' : ℝ → ℝ, IsSol (fun ξ => ξ + S) ε (μ₀ + n) H H' ∧ H 0 = 1 ∧
      (H =o[atTop] fun ξ => (ξ + S) ^ (-(μ₀ + n))) ∧
      (∀ ξ, H ξ = exp (-(√(ε / 2) ^ 2 * ((ξ + S) ^ 2 - S ^ 2))) *
        hseq μ₀ (√(ε / 2) * (ξ + S)) (n + 1) / hseq μ₀ (√(ε / 2) * S) (n + 1)) ∧
      -D * H' 0 = D * (ε * S - √(2 * ε) * (μ₀ + n - 1) * hseq μ₀ (√(ε / 2) * S) n /
        hseq μ₀ (√(ε / 2) * S) (n + 1)) ∧
      ∀ G G' : ℝ → ℝ, IsSol (fun ξ => ξ + S) ε (μ₀ + n) G G' → G 0 = 1 →
        (G =o[atTop] fun ξ => (ξ + S) ^ (-(μ₀ + n))) → ∀ t ∈ Ici (0 : ℝ), G t = H t ∧ G' t = H' t)
            := by
  have hσ : 0 < √(ε / 2) := sqrt_pos.mpr (by positivity)
  have hσ2 : √(ε / 2) ^ 2 = ε / 2 := sq_sqrt (by positivity)
  obtain ⟨hn, hlim⟩ := fast_E (S := S) hε h0 h1 n
  have hsol := isSol_E (S := S) hε h1 n
  have hfn : E ε S μ₀ (n + 1) 0 ≠ 0 ∨ (fun ξ => -√(ε / 2) * E ε S μ₀ (n + 2) ξ) 0 ≠ 0 := by
    rcases hn with h | h
    · exact Or.inl h
    · exact Or.inr (mul_ne_zero (neg_ne_zero.mpr hσ.ne') h)
  have hsel := prop3_selected (drift_linear S) hε hsol hfn (isLittleO_iff_tendsto.mpr hlim)
  have hE0 : ∀ k, E ε S μ₀ k 0 = exp (-(√(ε / 2) ^ 2 * S ^ 2)) * hseq μ₀ (√(ε / 2) * S) k :=
    fun k => by simp only [E, zero_add]
  have hiff : E ε S μ₀ (n + 1) 0 ≠ 0 ↔ hseq μ₀ (√(ε / 2) * S) (n + 1) ≠ 0 := by
    rw [hE0]
    exact ⟨fun h h' => h (by rw [h', mul_zero]), fun h => mul_ne_zero (exp_pos _).ne' h⟩
  refine ⟨hsel.1.trans hiff, fun hh => ?_⟩
  have hc : E ε S μ₀ (n + 1) 0 ≠ 0 := hiff.mpr hh
  refine ⟨_, _, hsol.div_const (E ε S μ₀ (n + 1) 0), div_self hc, ?_, fun ξ => ?_, ?_,
    fun G G' hG hG0 hGo t ht => hsel.2 G G' hG hG0 hGo t ht⟩
  · rw [isLittleO_iff_tendsto]
    have h := hlim.div_const (E ε S μ₀ (n + 1) 0)
    rw [zero_div] at h
    exact h.congr fun ξ => by ring
  · show E ε S μ₀ (n + 1) ξ / E ε S μ₀ (n + 1) 0 = _
    rw [hE0]
    simp only [E]
    have e : exp (-(√(ε / 2) ^ 2 * (ξ + S) ^ 2)) =
        exp (-(√(ε / 2) ^ 2 * ((ξ + S) ^ 2 - S ^ 2))) * exp (-(√(ε / 2) ^ 2 * S ^ 2)) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    have := exp_pos (-(√(ε / 2) ^ 2 * S ^ 2))
    field_simp
  · show -D * (-√(ε / 2) * E ε S μ₀ (n + 2) 0 / E ε S μ₀ (n + 1) 0) = _
    rw [hE0, hE0, hseq_succ_succ]
    have hsq : √(2 * ε) = 2 * √(ε / 2) := by
      rw [show 2 * ε = 2 ^ 2 * (ε / 2) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hsq]
    have hex := exp_pos (-(√(ε / 2) ^ 2 * S ^ 2))
    set σ := √(ε / 2) with hσdef
    have hε' : ε = 2 * σ ^ 2 := by rw [hσ2]; ring
    clear_value σ
    subst hε'
    field_simp
    ring

/-- **Proposition 5(1) for every `μ ≥ 0` and every `S`.** For `F = ξ + S`, `ε > 0`, `μ ≥ 0`,
`σ = √(ε/2)`, `x_S = σS`: the selected problem (`H(0) = 1`, `H = o((ξ+S)^{-μ})`) has a solution
if and only if `H_{μ-1}(x_S) ≠ 0`; it is then unique,
`H_sel = e^{-σ²((ξ+S)² - S²)} H_{μ-1}(σ(ξ+S)) / H_{μ-1}(x_S)`, and
`Nu_* = -D H_sel'(0) = D[εS - √(2ε) ν H_{ν-1}(x_S)/H_ν(x_S)]`, `ν = μ - 1`. Here `H_ν` is the
Hermite function `hermite ν` of order `ν`. -/
theorem prop5_selected_all {ε D μ S : ℝ} (hε : 0 < ε) (hμ : 0 ≤ μ) :
    ((∃ H H' : ℝ → ℝ, IsSol (fun ξ => ξ + S) ε μ H H' ∧ H 0 = 1 ∧
      (H =o[atTop] fun ξ => (ξ + S) ^ (-μ))) ↔ hermite (μ - 1) (√(ε / 2) * S) ≠ 0) ∧
    (hermite (μ - 1) (√(ε / 2) * S) ≠ 0 →
      ∃ H H' : ℝ → ℝ, IsSol (fun ξ => ξ + S) ε μ H H' ∧ H 0 = 1 ∧
      (H =o[atTop] fun ξ => (ξ + S) ^ (-μ)) ∧
      (∀ ξ, H ξ = exp (-(√(ε / 2) ^ 2 * ((ξ + S) ^ 2 - S ^ 2))) *
        hermite (μ - 1) (√(ε / 2) * (ξ + S)) / hermite (μ - 1) (√(ε / 2) * S)) ∧
      -D * H' 0 = D * (ε * S - √(2 * ε) * (μ - 1) * hermite (μ - 1 - 1) (√(ε / 2) * S) /
        hermite (μ - 1) (√(ε / 2) * S)) ∧
      ∀ G G' : ℝ → ℝ, IsSol (fun ξ => ξ + S) ε μ G G' → G 0 = 1 →
        (G =o[atTop] fun ξ => (ξ + S) ^ (-μ)) → ∀ t ∈ Ici (0 : ℝ), G t = H t ∧ G' t = H' t) := by
  obtain ⟨μ₀, n, h0, h1, rfl⟩ : ∃ μ₀ : ℝ, ∃ n : ℕ, 0 ≤ μ₀ ∧ μ₀ < 1 ∧ μ = μ₀ + n :=
    ⟨μ - ⌊μ⌋₊, ⌊μ⌋₊, sub_nonneg.mpr (Nat.floor_le hμ), by linarith [Nat.lt_floor_add_one μ],
      by ring⟩
  have e1 : ∀ z, hermite (μ₀ + n - 1) z = hseq μ₀ z (n + 1) := fun z => by
    rw [← hermite_eq_hseq h0 h1]; push_cast; ring_nf
  have e2 : ∀ z, hermite (μ₀ + n - 1 - 1) z = hseq μ₀ z n := fun z => by
    rw [← hermite_eq_hseq h0 h1]; ring_nf
  simp only [e1, e2]
  exact prop5_selected_nat hε h0 h1 n

/-- **Proposition 5(1),(2) at `S = 0`, every `μ ≥ 0`.** With `ε = c/D` (`c, D > 0`):
* the selected problem is solvable if and only if `μ ∉ {2, 4, 6, …}`; the resonances
  `q = εμ = 2kε` are the paper's `q_k = 2kε`;
* off the resonances the selected solution is unique and its Nusselt number is the closed form
  `Nu_* = √(2cD) Γ(1-μ/2)/Γ((1-μ)/2)` (`Exact.NuStar`). In particular `Nu_* = 0` at every odd
  `μ` (the pole of `Γ((1-μ)/2)`). -/
theorem prop5_S0_all {c D μ : ℝ} (hc : 0 < c) (hD : 0 < D) (hμ : 0 ≤ μ) :
    ((∃ H H' : ℝ → ℝ, IsSol (fun ξ => ξ + 0) (c / D) μ H H' ∧ H 0 = 1 ∧
      (H =o[atTop] fun ξ => (ξ + 0) ^ (-μ))) ↔ ∀ k : ℕ, μ ≠ 2 * (k + 1)) ∧
    ((∀ k : ℕ, μ ≠ 2 * (k + 1)) →
      ∃ H H' : ℝ → ℝ, IsSol (fun ξ => ξ + 0) (c / D) μ H H' ∧ H 0 = 1 ∧
      (H =o[atTop] fun ξ => (ξ + 0) ^ (-μ)) ∧ -D * H' 0 = NuStar c D μ ∧
      ∀ G G' : ℝ → ℝ, IsSol (fun ξ => ξ + 0) (c / D) μ G G' → G 0 = 1 →
        (G =o[atTop] fun ξ => (ξ + 0) ^ (-μ)) → ∀ t ∈ Ici (0 : ℝ), G t = H t ∧ G' t = H' t) := by
  have hε : 0 < c / D := div_pos hc hD
  have key := prop5_selected_all (D := D) (S := 0) hε hμ
  simp only [mul_zero] at key
  have h1 : hermite (μ - 1) 0 = (2 : ℝ) ^ (μ - 1) * √π / Gamma (1 - μ / 2) := by
    rw [hermite_zero]; congr 2; ring
  have h2 : hermite (μ - 1 - 1) 0 = (2 : ℝ) ^ (μ - 1 - 1) * √π / Gamma ((3 - μ) / 2) := by
    rw [hermite_zero]; congr 2; ring
  have hpi : 0 < √π := sqrt_pos.mpr pi_pos
  have hiff : hermite (μ - 1) 0 ≠ 0 ↔ ∀ k : ℕ, μ ≠ 2 * (k + 1) := by
    rw [h1]
    have hp : (2 : ℝ) ^ (μ - 1) * √π ≠ 0 := (mul_pos (rpow_pos_of_pos two_pos _) hpi).ne'
    have hΓ : Gamma (1 - μ / 2) ≠ 0 ↔ ∀ k : ℕ, μ ≠ 2 * (k + 1) := by
      rw [Ne, Real.Gamma_eq_zero_iff]
      constructor
      · intro h k hk
        exact h ⟨k, by rw [hk]; ring⟩
      · rintro h ⟨m, hm⟩
        exact h m (by linarith)
    rw [div_ne_zero_iff]
    exact ⟨fun h => hΓ.mp h.2, fun h => ⟨hp, hΓ.mpr h⟩⟩
  refine ⟨key.1.trans hiff, fun hk => ?_⟩
  obtain ⟨H, H', hH, hH0, hHo, -, hNu, huniq⟩ := key.2 (hiff.mpr hk)
  refine ⟨H, H', hH, hH0, hHo, ?_, huniq⟩
  rw [hNu, h1, h2]
  have hA : Gamma (1 - μ / 2) ≠ 0 := by
    intro h; apply hiff.mpr hk; rw [h1, h, div_zero]
  set σ := √(c / D / 2) with hσdef
  have hσ : 0 < σ := sqrt_pos.mpr (by positivity)
  have hσ2 : σ ^ 2 = c / D / 2 := sq_sqrt (by positivity)
  have hsqε : √(2 * (c / D)) = 2 * σ := by
    rw [show 2 * (c / D) = 2 ^ 2 * (c / D / 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsq : √(2 * c * D) = 2 * D * σ := by
    rw [show 2 * c * D = (2 * D * σ) ^ 2 by rw [mul_pow, hσ2]; field_simp]
    exact sqrt_sq (by positivity)
  simp only [NuStar]
  rw [hsqε, hsq, zero_sub]
  rcases eq_or_ne μ 1 with hμ1 | hμ1
  · subst hμ1; norm_num
  have hB : Gamma ((3 - μ) / 2) = (1 - μ) / 2 * Gamma ((1 - μ) / 2) := by
    rw [show (3 - μ) / 2 = (1 - μ) / 2 + 1 by ring, Real.Gamma_add_one]
    intro h; apply hμ1; linarith
  rw [hB]
  rcases eq_or_ne (Gamma ((1 - μ) / 2)) 0 with h0 | h0
  · rw [h0]; simp
  have e2 : (2 : ℝ) ^ (μ - 1) = (2 : ℝ) ^ (μ - 1 - 1) * 2 := by
    rw [← Real.rpow_add_one two_ne_zero]; ring_nf
  rw [e2]
  have h1μ : 1 - μ ≠ 0 := fun h => hμ1 (by linarith)
  have h2p := rpow_pos_of_pos (two_pos : (0 : ℝ) < 2) (μ - 1 - 1)
  field_simp
  ring

end Nanofluid.HermiteAll
