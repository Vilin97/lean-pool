/-
Copyright (c) 2026 tox5tox5. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tox5tox5
-/
module

public import LeanPool.BakerLean.Recipe

/-!
# Counting lemmas for the hypotheses `h1`, `h2`

* `Laurent.card_image_pow`: if `α` is not a root of unity, the powers `α^r`, `r < L`, are distinct
  (this gives `h1` with `R₁ = L`, `S₁ = 1`).
* `Laurent.card_image_lin`: if `gcd(b₁, b₂) = 1` and `R ≤ b₁`, the integers `r b₂ + s b₁`
  (`r < R`, `s < S`) are distinct (this gives `h2`).
-/

@[expose] public section

open Finset

namespace BakerLean.Laurent

variable {𝕂 : Type*} [Field 𝕂]

lemma pow_injOn_of_not_root {α : 𝕂} (hα : α ≠ 0) (hroot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1)
    {r r' : ℕ} (h : α ^ r = α ^ r') : r = r' := by
  wlog hlt : r < r' generalizing r r'
  · rcases Nat.lt_or_ge r' r with h' | h'
    · exact (this h.symm h').symm
    · omega
  exfalso
  apply hroot (r' - r) (by omega)
  have : α ^ r' = α ^ r * α ^ (r' - r) := by rw [← pow_add]; congr 1; omega
  rw [this] at h
  exact (mul_eq_left₀ (pow_ne_zero _ hα)).mp h.symm

theorem card_image_pow [DecidableEq 𝕂] (L : ℕ) (α₁ α₂ : 𝕂) (hα : α₁ ≠ 0)
    (hroot : ∀ n : ℕ, 0 < n → α₁ ^ n ≠ 1) :
    ((range L ×ˢ range 1).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card = L := by
  rw [card_image_of_injOn, card_product, card_range, card_range, mul_one]
  intro p hp q hq hpq
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, Nat.lt_one_iff] at hp hq
  have h := hpq
  simp only [hp.2, hq.2, pow_zero, mul_one] at h
  exact Prod.ext (pow_injOn_of_not_root hα hroot h) (hp.2.trans hq.2.symm)

theorem card_image_lin [DecidableEq 𝕂] [CharZero 𝕂] (R S b₁ b₂ : ℕ) (hb₁ : 0 < b₁)
    (hcop : Nat.gcd b₁ b₂ = 1) (hR : R ≤ b₁) :
    ((range R ×ˢ range S).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : 𝕂)).card = R * S := by
  rw [card_image_of_injOn, card_product, card_range, card_range]
  intro p hp q hq hpq
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
  have h : p.1 * b₂ + p.2 * b₁ = q.1 * b₂ + q.2 * b₁ := Nat.cast_injective (R := 𝕂) hpq
  have hmod : p.1 * b₂ ≡ q.1 * b₂ [MOD b₁] := by
    have := congrArg (· % b₁) h
    simpa [Nat.ModEq, Nat.add_mul_mod_self_right] using this
  have h1 : p.1 = q.1 := by
    have := Nat.ModEq.cancel_right_of_coprime hcop hmod
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  rw [h1] at h
  have h2 : p.2 = q.2 := Nat.eq_of_mul_eq_mul_right hb₁ (by omega)
  exact Prod.ext h1 h2

end BakerLean.Laurent
