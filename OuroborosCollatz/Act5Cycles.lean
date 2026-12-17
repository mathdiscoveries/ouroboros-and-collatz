/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosCollatz.Defs

/-!
# Act V: Unit-Gap Classification, `Q ≥ 7`, and Positive `c ≠ 1` Controls (`Act5Cycles`)

Pure-kernel, zero-Mathlib Lean 4.35.0 proofs for Act V:

1. `decimal_unit_gap_classification`: For any balanced decimal cycle spectrum
   `D = 15^{n3} * 35^{n7} * 9^{n9}` and `S ≥ 1` with `D < 2^S`:
   `2^S - D = 1 ↔ (S = 1 ∧ n3 = 0 ∧ n7 = 0 ∧ n9 = 0) ∨ (S = 4 ∧ n3 = 1 ∧ n7 = 0 ∧ n9 = 0)`.
2. `decimal_gap_ge_7`: For every other balanced decimal spectrum with `D > 1`
   and `2^S - D > 1`, the denominator satisfies `Q = 2^S - D ≥ 7`.
3. `five_test_a_controls`: Exact kernel verification of all five Test (a)
   positive periodic-orbit controls (`3x - 1`, `3x + 5`, `T_391`, `T_11`, `T_161`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace OuroborosCollatz

/-- Balanced decimal cycle denominator product `D = 15^n3 * 35^n7 * 9^n9`
    (reflecting mod-5 flow balance `n5 = n3 + n7`). -/
public def balD (n3 n7 n9 : Nat) : Nat :=
  15 ^ n3 * 35 ^ n7 * 9 ^ n9

private theorem pow_mod_eq_one (b k m : Nat) (hb : b % m = 1) (hm : m > 1) :
    (b ^ k) % m = 1 := by
  induction k with
  | zero => exact Nat.mod_eq_of_lt hm
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, hb]
    exact Nat.mod_eq_of_lt hm

private theorem balD_odd (n3 n7 n9 : Nat) : balD n3 n7 n9 % 2 = 1 := by
  unfold balD
  have h1 := pow_mod_eq_one 15 n3 2 rfl (by decide)
  have h2 := pow_mod_eq_one 35 n7 2 rfl (by decide)
  have h3 := pow_mod_eq_one 9 n9 2 rfl (by decide)
  rw [Nat.mul_mod, Nat.mul_mod (15 ^ n3) (35 ^ n7) 2, h1, h2, h3]

private theorem three_dvd_balD (n3 n7 n9 : Nat) (h : n3 + n9 ≥ 1) :
    balD n3 n7 n9 % 3 = 0 := by
  unfold balD
  by_cases h3 : n3 ≥ 1
  · have h3' : n3 = (n3 - 1) + 1 := by omega
    have h15 : 15 ^ n3 % 3 = 0 := by rw [h3', Nat.pow_succ, Nat.mul_mod]; simp
    rw [Nat.mul_mod, Nat.mul_mod (15 ^ n3) (35 ^ n7) 3, h15]; simp
  · have h9 : n9 ≥ 1 := by omega
    have h9' : n9 = (n9 - 1) + 1 := by omega
    have h9m : 9 ^ n9 % 3 = 0 := by rw [h9', Nat.pow_succ, Nat.mul_mod]; simp
    rw [Nat.mul_mod, h9m]; simp

private theorem five_dvd_balD (n3 n7 n9 : Nat) (h : n3 + n7 ≥ 1) :
    balD n3 n7 n9 % 5 = 0 := by
  unfold balD
  by_cases h3 : n3 ≥ 1
  · have h3' : n3 = (n3 - 1) + 1 := by omega
    have h15 : 15 ^ n3 % 5 = 0 := by rw [h3', Nat.pow_succ, Nat.mul_mod]; simp
    rw [Nat.mul_mod, Nat.mul_mod (15 ^ n3) (35 ^ n7) 5, h15]; simp
  · have h7 : n7 ≥ 1 := by omega
    have h7' : n7 = (n7 - 1) + 1 := by omega
    have h35 : 35 ^ n7 % 5 = 0 := by rw [h7', Nat.pow_succ, Nat.mul_mod]; simp
    rw [Nat.mul_mod, Nat.mul_mod (15 ^ n3) (35 ^ n7) 5, h35]; simp

private theorem pow2_mod3_ne0 (S : Nat) : 2 ^ S % 3 ≠ 0 := by
  induction S with
  | zero => decide
  | succ S ih => rw [Nat.pow_succ, Nat.mul_mod]; omega

private theorem pow2_mod5_ne0 (S : Nat) : 2 ^ S % 5 ≠ 0 := by
  induction S with
  | zero => decide
  | succ S ih => rw [Nat.pow_succ, Nat.mul_mod]; omega

private theorem pow2_mod5_eq1_iff (S : Nat) : 2 ^ S % 5 = 1 → S % 4 = 0 := by
  have hper : ∀ k, 2 ^ k % 5 = (2 ^ (k % 4)) % 5 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases hlt : k < 4
      · rw [Nat.mod_eq_of_lt hlt]
      · have h1 : k = (k - 4) + 4 := by omega
        have h2 : (k - 4) % 4 = k % 4 := by omega
        have h16 : 2 ^ 4 % 5 = 1 := rfl
        have hstep : 2 ^ k % 5 = (2 ^ (k - 4) % 5 * (2 ^ 4 % 5)) % 5 := by
          conv => lhs; rw [h1]
          rw [Nat.pow_add, Nat.mul_mod]
        rw [hstep, ih (k - 4) (by omega), h2, h16, Nat.mul_one, Nat.mod_mod]
  intro h
  rw [hper S] at h
  have : S % 4 = 0 ∨ S % 4 = 1 ∨ S % 4 = 2 ∨ S % 4 = 3 := by omega
  rcases this with c | c | c | c <;> rw [c] at h ⊢ <;> omega

private theorem pow2_even_mod3 (r : Nat) : 2 ^ (2 * r) % 3 = 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have h : 2 * (r + 1) = 2 * r + 2 := by omega
    rw [h, Nat.pow_add, Nat.mul_mod, ih]

private theorem pow2_mod7_ne6 (k : Nat) : 2 ^ k % 7 ≠ 6 := by
  have h : ∀ m, 2 ^ m % 7 = 1 ∨ 2 ^ m % 7 = 2 ∨ 2 ^ m % 7 = 4 := by
    intro m
    induction m with
    | zero => left; decide
    | succ m ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      rcases ih with c | c | c <;> rw [c]
      · right; left; decide
      · right; right; decide
      · left; decide
  rcases h k with c | c | c <;> omega

/-- Core coprimality helper: if `Nat.gcd a b = 1` and `Nat.gcd a c = 1`, then
    `Nat.gcd a (b * c) = 1`. -/
private theorem gcd_mul_right_eq_one (a b c : Nat)
    (hb : Nat.gcd a b = 1) (hc : Nat.gcd a c = 1) : Nat.gcd a (b * c) = 1 :=
  Nat.Coprime.mul_right hb hc

/-- Core helper: `Nat.gcd a p = 1` for a small prime `p ∈ {2,3,5,7}` when `a % p ≠ 0`. -/
private theorem gcd_eq_one_of_mod_small (a p : Nat) (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7)
    (hmod : a % p ≠ 0) : Nat.gcd a p = 1 := by
  have hp_pos : p > 0 := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hdvd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  have hle : Nat.gcd a p ≤ p := Nat.le_of_dvd hp_pos hdvd
  have hpos : Nat.gcd a p ≥ 1 := Nat.gcd_pos_of_pos_right a hp_pos
  have hne : Nat.gcd a p ≠ p := by
    intro heq
    have : p ∣ a := heq ▸ Nat.gcd_dvd_left a p
    exact hmod (Nat.mod_eq_zero_of_dvd this)
  rcases hp with rfl | rfl | rfl | rfl
  · omega
  · have : Nat.gcd a 3 = 1 ∨ Nat.gcd a 3 = 2 := by omega
    rcases this with h | h
    · exact h
    · rw [h] at hdvd; exact absurd hdvd (by decide)
  · have : Nat.gcd a 5 = 1 ∨ Nat.gcd a 5 = 2 ∨ Nat.gcd a 5 = 3 ∨ Nat.gcd a 5 = 4 := by omega
    rcases this with h | h | h | h
    · exact h
    · rw [h] at hdvd; exact absurd hdvd (by decide)
    · rw [h] at hdvd; exact absurd hdvd (by decide)
    · rw [h] at hdvd; exact absurd hdvd (by decide)
  · have : Nat.gcd a 7 = 1 ∨ Nat.gcd a 7 = 2 ∨ Nat.gcd a 7 = 3 ∨
        Nat.gcd a 7 = 4 ∨ Nat.gcd a 7 = 5 ∨ Nat.gcd a 7 = 6 := by omega
    rcases this with h | h | h | h | h | h
    · exact h
    · rw [h] at hdvd; exact absurd hdvd (by decide)
    · rw [h] at hdvd; exact absurd hdvd (by decide)
    · rw [h] at hdvd; exact absurd hdvd (by decide)
    · rw [h] at hdvd; exact absurd hdvd (by decide)
    · rw [h] at hdvd; exact absurd hdvd (by decide)

private theorem dvd_balD_coprime_3_7_is_pow5 :
    ∀ a n3 n7 n9 : Nat,
      a ≥ 1 → a ∣ balD n3 n7 n9 → a % 3 ≠ 0 → a % 7 ≠ 0 → ∃ e : Nat, a = 5 ^ e := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro n3 n7 n9 ha hdvd h3 h7
    by_cases ha1 : a = 1
    · exact ⟨0, ha1⟩
    · by_cases h5 : a % 5 = 0
      · have hq : a = 5 * (a / 5) := by omega
        have hq_pos : a / 5 ≥ 1 := by omega
        have hq_lt : a / 5 < a := by omega
        have hq_dvd : a / 5 ∣ balD n3 n7 n9 := Nat.dvd_trans ⟨5, by omega⟩ hdvd
        have hq3 : (a / 5) % 3 ≠ 0 := by intro h; apply h3; omega
        have hq7 : (a / 5) % 7 ≠ 0 := by intro h; apply h7; omega
        obtain ⟨e, he⟩ := ih (a / 5) hq_lt n3 n7 n9 hq_pos hq_dvd hq3 hq7
        refine ⟨e + 1, ?_⟩
        rw [hq, he, Nat.pow_succ, Nat.mul_comm]
      · exfalso
        have hcop3 : Nat.Coprime a 3 := gcd_eq_one_of_mod_small a 3 (Or.inr (Or.inl rfl)) h3
        have hcop5 : Nat.Coprime a 5 := gcd_eq_one_of_mod_small a 5 (Or.inr (Or.inr (Or.inl rfl))) h5
        have hcop7 : Nat.Coprime a 7 := gcd_eq_one_of_mod_small a 7 (Or.inr (Or.inr (Or.inr rfl))) h7
        have hcop15 : Nat.Coprime a 15 := hcop3.mul_right hcop5
        have hcop35 : Nat.Coprime a 35 := hcop5.mul_right hcop7
        have hcop9 : Nat.Coprime a 9 := hcop3.mul_right hcop3
        have hcopD : Nat.Coprime a (balD n3 n7 n9) := by
          unfold balD
          exact ((hcop15.pow_right n3).mul_right (hcop35.pow_right n7)).mul_right (hcop9.pow_right n9)
        have h1 : a ∣ 1 := by
          have := Nat.dvd_gcd (Nat.dvd_refl a) hdvd
          rw [hcopD] at this
          exact this
        have := Nat.le_of_dvd (by decide) h1
        omega

private theorem pow5_mod8_eq1_even (e : Nat) (h : 5 ^ e % 8 = 1) : e % 2 = 0 := by
  have hm : ∀ k, (5 ^ k) % 8 = if k % 2 = 0 then 1 else 5 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]
      by_cases hk : k % 2 = 0
      · have h1 : (k + 1) % 2 ≠ 0 := by omega
        simp [hk, h1]
      · have h1 : (k + 1) % 2 = 0 := by omega
        simp [hk, h1]
  rw [hm e] at h
  by_cases he : e % 2 = 0
  · exact he
  · simp [he] at h

private theorem odd_dvd_pow2_eq_one (d k : Nat) (hodd : d % 2 = 1) (hdvd : d ∣ 2 ^ k) : d = 1 := by
  have h2 : Nat.Coprime d 2 := gcd_eq_one_of_mod_small d 2 (Or.inl rfl) (by omega)
  have hcop : Nat.Coprime d (2 ^ k) := h2.pow_right k
  have h1 : d ∣ 1 := by
    have := Nat.dvd_gcd (Nat.dvd_refl d) hdvd
    rw [hcop] at this
    exact this
  have hle := Nat.le_of_dvd (by decide) h1
  omega

private theorem no_pow2_gap2_ge4 (x m : Nat) (hx : x ≥ 4) (h : x * (x + 2) = 2 ^ m) : False := by
  have hx_ev : x % 2 = 0 := by
    by_cases hev : x % 2 = 0
    · exact hev
    · exfalso
      have h1 := odd_dvd_pow2_eq_one x m (by omega) ⟨x + 2, h.symm⟩
      omega
  let u := x / 2
  have hu : u ≥ 2 := by omega
  have hxu : x = 2 * u := by omega
  have h4 : 4 * (u * (u + 1)) = 2 ^ m := by
    have : x * (x + 2) = 4 * (u * (u + 1)) := by
      rw [hxu]
      have : 2 * u + 2 = 2 * (u + 1) := by omega
      rw [this]
      calc 2 * u * (2 * (u + 1)) = 2 * (u * (2 * (u + 1))) := Nat.mul_assoc _ _ _
        _ = 2 * (2 * (u * (u + 1))) := by rw [Nat.mul_left_comm u 2 (u + 1)]
        _ = 4 * (u * (u + 1)) := by rw [← Nat.mul_assoc]
    omega
  by_cases hu_odd : u % 2 = 1
  · have := odd_dvd_pow2_eq_one u m hu_odd ⟨4 * (u + 1), by
      have : 4 * (u * (u + 1)) = u * (4 * (u + 1)) := by
        rw [Nat.mul_left_comm 4 u (u + 1)]
      omega⟩
    omega
  · have hu1_odd : (u + 1) % 2 = 1 := by omega
    have := odd_dvd_pow2_eq_one (u + 1) m hu1_odd ⟨4 * u, by
      have : 4 * (u * (u + 1)) = (u + 1) * (4 * u) := by
        rw [Nat.mul_comm u (u + 1), Nat.mul_left_comm 4 (u + 1) u]
      omega⟩
    omega

private theorem balD_eq_one_iff (n3 n7 n9 : Nat) :
    balD n3 n7 n9 = 1 ↔ n3 = 0 ∧ n7 = 0 ∧ n9 = 0 := by
  constructor
  · intro hD1
    unfold balD at hD1
    have h15 : 15 ^ n3 ≥ 1 := Nat.one_le_pow n3 15 (by decide)
    have h35 : 35 ^ n7 ≥ 1 := Nat.one_le_pow n7 35 (by decide)
    have h9 : 9 ^ n9 ≥ 1 := Nat.one_le_pow n9 9 (by decide)
    have hn3 : n3 = 0 := by
      by_cases h0 : n3 = 0
      · exact h0
      · exfalso
        have hgt : 15 ^ n3 ≥ 15 := Nat.pow_le_pow_right (by decide : 0 < 15) (by omega : 1 ≤ n3)
        have : 15 ^ n3 * 35 ^ n7 * 9 ^ n9 ≥ 15 := by
          calc 15 ^ n3 * 35 ^ n7 * 9 ^ n9 ≥ 15 * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul hgt h35) h9
            _ = 15 := rfl
        omega
    have hn7 : n7 = 0 := by
      by_cases h0 : n7 = 0
      · exact h0
      · exfalso
        have hgt : 35 ^ n7 ≥ 35 := Nat.pow_le_pow_right (by decide : 0 < 35) (by omega : 1 ≤ n7)
        have : 15 ^ n3 * 35 ^ n7 * 9 ^ n9 ≥ 35 := by
          calc 15 ^ n3 * 35 ^ n7 * 9 ^ n9 ≥ 1 * 35 * 1 := Nat.mul_le_mul (Nat.mul_le_mul h15 hgt) h9
            _ = 35 := rfl
        omega
    have hn9 : n9 = 0 := by
      by_cases h0 : n9 = 0
      · exact h0
      · exfalso
        have hgt : 9 ^ n9 ≥ 9 := Nat.pow_le_pow_right (by decide : 0 < 9) (by omega : 1 ≤ n9)
        have : 15 ^ n3 * 35 ^ n7 * 9 ^ n9 ≥ 9 := by
          calc 15 ^ n3 * 35 ^ n7 * 9 ^ n9 ≥ 1 * 1 * 9 := Nat.mul_le_mul (Nat.mul_le_mul h15 h35) hgt
            _ = 9 := rfl
        omega
    exact ⟨hn3, hn7, hn9⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Paper Theorem 8 (Exact Balanced Decimal Unit-Gap Classification):
    For `S ≥ 1` and `D = balD n3 n7 n9 < 2^S`, `2^S - D = 1` holds if and only if
    `(S, n3, n7, n9) = (1, 0, 0, 0)` (loop `1`) or `(4, 1, 0, 0)` (loop `5 -> 13 -> 20 -> 10`). -/
public theorem decimal_unit_gap_classification (S n3 n7 n9 : Nat) (hS : S ≥ 1) :
    (balD n3 n7 n9 < 2 ^ S ∧ 2 ^ S - balD n3 n7 n9 = 1) ↔
      (S = 1 ∧ n3 = 0 ∧ n7 = 0 ∧ n9 = 0) ∨ (S = 4 ∧ n3 = 1 ∧ n7 = 0 ∧ n9 = 0) := by
  constructor
  · rintro ⟨hlt, hgap⟩
    have hEq : balD n3 n7 n9 + 1 = 2 ^ S := by omega
    by_cases hD1 : balD n3 n7 n9 = 1
    · have h2S : 2 ^ S = 2 := by omega
      have hS1 : S = 1 := by
        by_cases hs : S = 1
        · exact hs
        · exfalso
          have : 2 ^ S ≥ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ S)
          omega
      exact Or.inl ⟨hS1, (balD_eq_one_iff n3 n7 n9).mp hD1⟩
    · have hDge9 : balD n3 n7 n9 ≥ 9 := by
        unfold balD
        have h15 : 15 ^ n3 ≥ 1 := Nat.one_le_pow n3 15 (by decide)
        have h35 : 35 ^ n7 ≥ 1 := Nat.one_le_pow n7 35 (by decide)
        have h9 : 9 ^ n9 ≥ 1 := Nat.one_le_pow n9 9 (by decide)
        by_cases h3 : n3 ≥ 1
        · have hgt : 15 ^ n3 ≥ 15 := Nat.pow_le_pow_right (by decide : 0 < 15) h3
          have hle : 15 * 1 * 1 ≤ 15 ^ n3 * 35 ^ n7 * 9 ^ n9 :=
            Nat.mul_le_mul (Nat.mul_le_mul hgt h35) h9
          omega
        · by_cases h7 : n7 ≥ 1
          · have hgt : 35 ^ n7 ≥ 35 := Nat.pow_le_pow_right (by decide : 0 < 35) h7
            have hle : 1 * 35 * 1 ≤ 15 ^ n3 * 35 ^ n7 * 9 ^ n9 :=
              Nat.mul_le_mul (Nat.mul_le_mul h15 hgt) h9
            omega
          · by_cases h9p : n9 ≥ 1
            · have hgt : 9 ^ n9 ≥ 9 := Nat.pow_le_pow_right (by decide : 0 < 9) h9p
              have hle : 1 * 1 * 9 ≤ 15 ^ n3 * 35 ^ n7 * 9 ^ n9 :=
                Nat.mul_le_mul (Nat.mul_le_mul h15 h35) hgt
              omega
            · exfalso
              have := (balD_eq_one_iff n3 n7 n9).mpr ⟨by omega, by omega, by omega⟩
              exact hD1 this
      have hS4ge : S ≥ 4 := by
        by_cases hs : S ≥ 4
        · exact hs
        · exfalso
          have : S ≤ 3 := by omega
          have : 2 ^ S ≤ 8 := Nat.pow_le_pow_right (by decide) this
          omega
      have hDmod4 : balD n3 n7 n9 % 4 = 3 := by
        have h4dvd : 2 ^ S % 4 = 0 := by
          have : S = (S - 2) + 2 := by omega
          rw [this, Nat.pow_add]; omega
        omega
      have hn37 : n3 + n7 ≥ 1 := by
        by_cases h0 : n3 + n7 ≥ 1
        · exact h0
        · exfalso
          have hn3 : n3 = 0 := by omega
          have hn7 : n7 = 0 := by omega
          unfold balD at hDmod4
          rw [hn3, hn7] at hDmod4
          have := pow_mod_eq_one 9 n9 4 rfl (by decide)
          omega
      have h5D : balD n3 n7 n9 % 5 = 0 := five_dvd_balD n3 n7 n9 hn37
      have h2S5 : 2 ^ S % 5 = 1 := by omega
      have h4S : S % 4 = 0 := pow2_mod5_eq1_iff S h2S5
      let r := S / 4
      have hr : r ≥ 1 := by omega
      have hSr : S = 4 * r := by omega
      have hfac : (2 ^ (2 * r) - 1) * (2 ^ (2 * r) + 1) = balD n3 n7 n9 := by
        have hpow : 2 ^ S = 2 ^ (2 * r) * 2 ^ (2 * r) := by
          rw [hSr, show 4 * r = 2 * r + 2 * r by omega, Nat.pow_add]
        have hge1 : 2 ^ (2 * r) ≥ 1 := Nat.one_le_pow _ _ (by decide)
        have hdiff : (2 ^ (2 * r) - 1) * (2 ^ (2 * r) + 1) + 1 = 2 ^ (2 * r) * 2 ^ (2 * r) := by
          have hA : 2 ^ (2 * r) = (2 ^ (2 * r) - 1) + 1 := by omega
          have hA2 : 2 ^ (2 * r) + 1 = (2 ^ (2 * r) - 1) + 2 := by omega
          calc (2 ^ (2 * r) - 1) * (2 ^ (2 * r) + 1) + 1
              = (2 ^ (2 * r) - 1) * ((2 ^ (2 * r) - 1) + 2) + 1 := by rw [hA2]
            _ = (2 ^ (2 * r) - 1) * (2 ^ (2 * r) - 1) + (2 ^ (2 * r) - 1) * 2 + 1 := by rw [Nat.mul_add]
            _ = ((2 ^ (2 * r) - 1) + 1) * ((2 ^ (2 * r) - 1) + 1) := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
            _ = 2 ^ (2 * r) * 2 ^ (2 * r) := by rw [← hA]
        omega
      have hr1 : r = 1 := by
        by_cases hreq : r = 1
        · exact hreq
        · exfalso
          have hr2 : r ≥ 2 := by omega
          have hdvd_plus : (2 ^ (2 * r) + 1) ∣ balD n3 n7 n9 := ⟨2 ^ (2 * r) - 1, by
            rw [← hfac, Nat.mul_comm]⟩
          have h3ne : (2 ^ (2 * r) + 1) % 3 ≠ 0 := by
            have := pow2_even_mod3 r; omega
          have h7ne : (2 ^ (2 * r) + 1) % 7 ≠ 0 := by
            have := pow2_mod7_ne6 (2 * r); omega
          obtain ⟨e, he⟩ := dvd_balD_coprime_3_7_is_pow5 (2 ^ (2 * r) + 1) n3 n7 n9
            (Nat.succ_le_succ (Nat.zero_le _)) hdvd_plus h3ne h7ne
          have h8dvd : 2 ^ (2 * r) % 8 = 0 := by
            have : 2 * r = (2 * r - 3) + 3 := by omega
            rw [this, Nat.pow_add]; omega
          have h5e8 : 5 ^ e % 8 = 1 := by rw [← he]; omega
          have he_ev : e % 2 = 0 := pow5_mod8_eq1_even e h5e8
          let b := e / 2
          have heb : e = 2 * b := by omega
          have hb1 : b ≥ 1 := by
            by_cases hb0 : b = 0
            · exfalso
              have : e = 0 := by omega
              rw [this] at he
              have : 2 ^ (2 * r) ≥ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ 2 * r)
              omega
            · omega
          have h5b : 5 ^ b ≥ 5 := Nat.pow_le_pow_right (by decide : 0 < 5) hb1
          have hprod : (5 ^ b - 1) * (5 ^ b + 1) = 2 ^ (2 * r) := by
            have hsq : 5 ^ e = 5 ^ b * 5 ^ b := by
              rw [heb, show 2 * b = b + b by omega, Nat.pow_add]
            have hX : 5 ^ b = (5 ^ b - 1) + 1 := by omega
            have hX2 : 5 ^ b + 1 = (5 ^ b - 1) + 2 := by omega
            have h1 : (5 ^ b - 1) * (5 ^ b + 1) + 1 = 5 ^ b * 5 ^ b := by
              calc (5 ^ b - 1) * (5 ^ b + 1) + 1
                  = (5 ^ b - 1) * ((5 ^ b - 1) + 2) + 1 := by rw [hX2]
                _ = (5 ^ b - 1) * (5 ^ b - 1) + (5 ^ b - 1) * 2 + 1 := by rw [Nat.mul_add]
                _ = ((5 ^ b - 1) + 1) * ((5 ^ b - 1) + 1) := by
                    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
                _ = 5 ^ b * 5 ^ b := by rw [← hX]
            omega
          exact no_pow2_gap2_ge4 (5 ^ b - 1) (2 * r) (by omega) (by
            have : (5 ^ b - 1) + 2 = 5 ^ b + 1 := by omega
            rw [this]; exact hprod)
      have hS4 : S = 4 := by omega
      have hD15 : balD n3 n7 n9 = 15 := by rw [hS4] at hEq; omega
      unfold balD at hD15
      have h15 : 15 ^ n3 ≥ 1 := Nat.one_le_pow n3 15 (by decide)
      have h35 : 35 ^ n7 ≥ 1 := Nat.one_le_pow n7 35 (by decide)
      have h9 : 9 ^ n9 ≥ 1 := Nat.one_le_pow n9 9 (by decide)
      have hn7 : n7 = 0 := by
        by_cases h0 : n7 = 0
        · exact h0
        · exfalso
          have hgt : 35 ^ n7 ≥ 35 := Nat.pow_le_pow_right (by decide : 0 < 35) (by omega : 1 ≤ n7)
          have : 15 ^ n3 * 35 ^ n7 * 9 ^ n9 ≥ 35 := by
            calc 15 ^ n3 * 35 ^ n7 * 9 ^ n9 ≥ 1 * 35 * 1 := Nat.mul_le_mul (Nat.mul_le_mul h15 hgt) h9
              _ = 35 := rfl
          omega
      have hn9 : n9 = 0 := by
        by_cases h0 : n9 = 0
        · exact h0
        · exfalso
          have h9' : n9 = (n9 - 1) + 1 := by omega
          have h9m : 9 ^ n9 % 9 = 0 := by rw [h9', Nat.pow_succ, Nat.mul_mod]; simp
          have : (15 ^ n3 * 35 ^ n7 * 9 ^ n9) % 9 = 0 := by rw [Nat.mul_mod, h9m]; simp
          omega
      have hn3 : n3 = 1 := by
        rw [hn7, hn9] at hD15
        have h15eq : 15 ^ n3 = 15 := by omega
        by_cases h0 : n3 = 0
        · rw [h0] at h15eq; omega
        · by_cases h1 : n3 = 1
          · exact h1
          · exfalso
            have : 15 ^ n3 ≥ 225 := Nat.pow_le_pow_right (by decide : 0 < 15) (by omega : 2 ≤ n3)
            omega
      exact Or.inr ⟨hS4, hn3, hn7, hn9⟩
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> decide

/-- Act V companion result (`Q ≥ 7` Gap Floor): for every balanced decimal spectrum with
    `D = balD n3 n7 n9 > 1` and `2^S - D > 1`, the gap satisfies `Q = 2^S - D ≥ 7`. -/
public theorem decimal_gap_ge_7 (S n3 n7 n9 : Nat)
    (hD : balD n3 n7 n9 > 1) (hQ : 2 ^ S - balD n3 n7 n9 > 1) :
    2 ^ S - balD n3 n7 n9 ≥ 7 := by
  have hS1 : S ≥ 1 := by
    by_cases h0 : S = 0
    · rw [h0] at hQ; omega
    · omega
  have h2S_ev : 2 ^ S % 2 = 0 := by
    have hS' : S = (S - 1) + 1 := by omega
    rw [hS', Nat.pow_succ]; omega
  have hD_odd : balD n3 n7 n9 % 2 = 1 := balD_odd n3 n7 n9
  have hQ_odd : (2 ^ S - balD n3 n7 n9) % 2 = 1 := by omega
  have hne3 : 2 ^ S - balD n3 n7 n9 ≠ 3 := by
    intro h3
    by_cases h39 : n3 + n9 ≥ 1
    · have h3D := three_dvd_balD n3 n7 n9 h39
      have h3_2S := pow2_mod3_ne0 S
      omega
    · have hn3 : n3 = 0 := by omega
      have hn9 : n9 = 0 := by omega
      have hn7 : n7 ≥ 1 := by
        by_cases h0 : n7 = 0
        · exfalso; have := (balD_eq_one_iff n3 n7 n9).mpr ⟨hn3, h0, hn9⟩; omega
        · omega
      have hD35 : balD n3 n7 n9 = 35 ^ n7 := by unfold balD; rw [hn3, hn9]; omega
      have h35ge : 35 ^ n7 ≥ 35 := Nat.pow_le_pow_right (by decide : 0 < 35) hn7
      have hS6 : S ≥ 6 := by
        by_cases hs : S ≥ 6
        · exact hs
        · exfalso
          have : 2 ^ S ≤ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : S ≤ 5)
          omega
      have h8dvd : 2 ^ S % 8 = 0 := by
        have : S = (S - 3) + 3 := by omega
        rw [this, Nat.pow_add]; omega
      have h35mod8 : ∀ k, (35 ^ k) % 8 = 1 ∨ (35 ^ k) % 8 = 3 := by
        intro k
        induction k with
        | zero => left; decide
        | succ k ih =>
          rw [Nat.pow_succ, Nat.mul_mod]
          rcases ih with h | h <;> rw [h] <;> decide
      rcases h35mod8 n7 with hm | hm <;> omega
  have hne5 : 2 ^ S - balD n3 n7 n9 ≠ 5 := by
    intro h5
    by_cases h37 : n3 + n7 ≥ 1
    · have h5D := five_dvd_balD n3 n7 n9 h37
      have h5_2S := pow2_mod5_ne0 S
      omega
    · have hn3 : n3 = 0 := by omega
      have hn7 : n7 = 0 := by omega
      have hn9 : n9 ≥ 1 := by
        by_cases h0 : n9 = 0
        · exfalso; have := (balD_eq_one_iff n3 n7 n9).mpr ⟨hn3, hn7, h0⟩; omega
        · omega
      have hD9 : balD n3 n7 n9 = 9 ^ n9 := by unfold balD; rw [hn3, hn7]; omega
      have h9ge : 9 ^ n9 ≥ 9 := Nat.pow_le_pow_right (by decide : 0 < 9) hn9
      have hS4 : S ≥ 4 := by
        by_cases hs : S ≥ 4
        · exact hs
        · exfalso
          have : 2 ^ S ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : S ≤ 3)
          omega
      have h8dvd : 2 ^ S % 8 = 0 := by
        have : S = (S - 3) + 3 := by omega
        rw [this, Nat.pow_add]; omega
      have := pow_mod_eq_one 9 n9 8 rfl (by decide)
      omega
  omega

private def noHitCtrl (f : Nat → Nat) (target : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, cur => (cur != target) && noHitCtrl f target rem (f cur)

private theorem noHitCtrl_sound (f : Nat → Nat) (iter : Nat → Nat → Nat)
    (h0 : ∀ x, iter 0 x = x) (hs : ∀ k x, iter (k + 1) x = iter k (f x))
    (target : Nat) :
    ∀ rem cur : Nat, noHitCtrl f target rem cur = true →
      ∀ j : Nat, j < rem → iter j cur ≠ target
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | rem + 1, cur, hok, 0, _ => by
    unfold noHitCtrl at hok
    have h1 : (cur != target) = true := (Bool.and_eq_true _ _ ▸ hok).1
    intro heq
    rw [h0] at heq
    rw [heq] at h1
    simp at h1
  | rem + 1, cur, hok, j + 1, hj => by
    unfold noHitCtrl at hok
    have h2 : noHitCtrl f target rem (f cur) = true := (Bool.and_eq_true _ _ ▸ hok).2
    rw [hs]
    exact noHitCtrl_sound f iter h0 hs target rem (f cur) h2 j (Nat.lt_of_succ_lt_succ hj)

private theorem minimal_period_of_check (f : Nat → Nat) (iter : Nat → Nat → Nat)
    (h0 : ∀ x, iter 0 x = x) (hs : ∀ k x, iter (k + 1) x = iter k (f x))
    (p x : Nat) (hp : p ≥ 1)
    (hclose : iter p x = x)
    (hmin : noHitCtrl f x (p - 1) (f x) = true) :
    iter p x = x ∧ ∀ k : Nat, 0 < k → k < p → iter k x ≠ x := by
  refine ⟨hclose, ?_⟩
  intro k hk0 hkp
  cases k with
  | zero => omega
  | succ j =>
    rw [hs]
    exact noHitCtrl_sound f iter h0 hs x (p - 1) (f x) hmin j (by omega)

/-- Act V companion result (Five Test (a) Positive Controls with kernel-proved minimal shortcut periods):
    exact minimal shortcut periodic orbits on `3x - 1` (`5`, shortcut period 3), `3x + 5` (`23`, shortcut period 5),
    `T_391` (`119`, shortcut period 5), `T_11` (`95`, shortcut period 17), and `T_161` (`5299`, shortcut period 11). -/
public theorem five_test_a_controls :
    (T3m1Iter 3 5 = 5 ∧ ∀ k, 0 < k → k < 3 → T3m1Iter k 5 ≠ 5) ∧
    (T3cIter 5 5 23 = 23 ∧ ∀ k, 0 < k → k < 5 → T3cIter 5 k 23 ≠ 23) ∧
    (T10cIter 391 5 119 = 119 ∧ ∀ k, 0 < k → k < 5 → T10cIter 391 k 119 ≠ 119) ∧
    (T10cIter 11 17 95 = 95 ∧ ∀ k, 0 < k → k < 17 → T10cIter 11 k 95 ≠ 95) ∧
    (T10cIter 161 11 5299 = 5299 ∧ ∀ k, 0 < k → k < 11 → T10cIter 161 k 5299 ≠ 5299) :=
  ⟨minimal_period_of_check T3m1 T3m1Iter (fun _ => rfl) (fun _ _ => rfl) 3 5
     (by decide) (by decide) (by decide),
   minimal_period_of_check (T3c 5) (T3cIter 5) (fun _ => rfl) (fun _ _ => rfl) 5 23
     (by decide) (by decide) (by decide),
   minimal_period_of_check (T10c 391) (T10cIter 391) (fun _ => rfl) (fun _ _ => rfl) 5 119
     (by decide) (by decide) (by decide),
   minimal_period_of_check (T10c 11) (T10cIter 11) (fun _ => rfl) (fun _ _ => rfl) 17 95
     (by decide) (by decide) (by decide),
   minimal_period_of_check (T10c 161) (T10cIter 161) (fun _ => rfl) (fun _ _ => rfl) 11 5299
     (by decide) (by decide) (by decide)⟩

private theorem collatz_affine_step (k x : Nat) :
    2 ^ k * collatzIter k x = collatzCycleD k x * x + collatzCycleB k x := by
  induction k generalizing x with
  | zero => simp [collatzIter, collatzCycleD, collatzCycleB]
  | succ k ih =>
    have hih := ih (collatzShortcut x)
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    simp only [collatzIter, collatzCycleD, collatzCycleB]
    by_cases hev : x % 2 = 0
    · simp only [hev, ↓reduceIte]
      have h2 : 2 * collatzShortcut x = x := by
        unfold collatzShortcut; simp only [hev, ↓reduceIte]; omega
      calc 2 ^ (k + 1) * collatzIter k (collatzShortcut x)
          = 2 * (2 ^ k * collatzIter k (collatzShortcut x)) := by
              rw [hpow, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        _ = 2 * (collatzCycleD k (collatzShortcut x) * collatzShortcut x +
              collatzCycleB k (collatzShortcut x)) := by rw [hih]
        _ = collatzCycleD k (collatzShortcut x) * (2 * collatzShortcut x) +
              2 * collatzCycleB k (collatzShortcut x) := by
              rw [Nat.mul_add, ← Nat.mul_assoc,
                Nat.mul_comm 2 (collatzCycleD k (collatzShortcut x)), Nat.mul_assoc]
        _ = 1 * collatzCycleD k (collatzShortcut x) * x +
              (0 + 2 * collatzCycleB k (collatzShortcut x)) := by
              rw [h2, Nat.one_mul, Nat.zero_add]
    · simp only [hev, ↓reduceIte]
      have h2 : 2 * collatzShortcut x = 3 * x + 1 := by
        unfold collatzShortcut; simp only [hev, ↓reduceIte]; omega
      calc 2 ^ (k + 1) * collatzIter k (collatzShortcut x)
          = 2 * (2 ^ k * collatzIter k (collatzShortcut x)) := by
              rw [hpow, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        _ = 2 * (collatzCycleD k (collatzShortcut x) * collatzShortcut x +
              collatzCycleB k (collatzShortcut x)) := by rw [hih]
        _ = collatzCycleD k (collatzShortcut x) * (2 * collatzShortcut x) +
              2 * collatzCycleB k (collatzShortcut x) := by
              rw [Nat.mul_add, ← Nat.mul_assoc,
                Nat.mul_comm 2 (collatzCycleD k (collatzShortcut x)), Nat.mul_assoc]
        _ = collatzCycleD k (collatzShortcut x) * (3 * x + 1) +
              2 * collatzCycleB k (collatzShortcut x) := by rw [h2]
        _ = 3 * collatzCycleD k (collatzShortcut x) * x +
              (collatzCycleD k (collatzShortcut x) +
                2 * collatzCycleB k (collatzShortcut x)) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, ← Nat.mul_assoc,
                Nat.mul_comm (collatzCycleD k (collatzShortcut x)) 3]

private theorem T10_affine_step (k x : Nat) :
    2 ^ k * T10Iter k x = T10CycleD k x * x + T10CycleB k x := by
  induction k generalizing x with
  | zero => simp [T10Iter, T10CycleD, T10CycleB]
  | succ k ih =>
    have hih := ih (T10 x)
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    simp only [T10Iter, T10CycleD, T10CycleB]
    by_cases hev : x % 2 = 0
    · simp only [hev, ↓reduceIte]
      have h2 : 2 * T10 x = x := by
        unfold T10; simp only [hev, ↓reduceIte]; omega
      calc 2 ^ (k + 1) * T10Iter k (T10 x)
          = 2 * (2 ^ k * T10Iter k (T10 x)) := by
              rw [hpow, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        _ = 2 * (T10CycleD k (T10 x) * T10 x + T10CycleB k (T10 x)) := by rw [hih]
        _ = T10CycleD k (T10 x) * (2 * T10 x) + 2 * T10CycleB k (T10 x) := by
              rw [Nat.mul_add, ← Nat.mul_assoc,
                Nat.mul_comm 2 (T10CycleD k (T10 x)), Nat.mul_assoc]
        _ = 1 * T10CycleD k (T10 x) * x + (0 + 2 * T10CycleB k (T10 x)) := by
              rw [h2, Nat.one_mul, Nat.zero_add]
    · simp only [hev, ↓reduceIte]
      have hodd : x % 2 = 1 := by omega
      have hd_odd : (x % 10) % 2 = 1 := by omega
      have hmul_odd : ((x % 10) * x) % 2 = 1 := by rw [Nat.mul_mod, hd_odd, hodd]
      have h2 : 2 * T10 x = (x % 10) * x + 1 := by
        unfold T10; simp only [hev, ↓reduceIte]; omega
      calc 2 ^ (k + 1) * T10Iter k (T10 x)
          = 2 * (2 ^ k * T10Iter k (T10 x)) := by
              rw [hpow, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        _ = 2 * (T10CycleD k (T10 x) * T10 x + T10CycleB k (T10 x)) := by rw [hih]
        _ = T10CycleD k (T10 x) * (2 * T10 x) + 2 * T10CycleB k (T10 x) := by
              rw [Nat.mul_add, ← Nat.mul_assoc,
                Nat.mul_comm 2 (T10CycleD k (T10 x)), Nat.mul_assoc]
        _ = T10CycleD k (T10 x) * ((x % 10) * x + 1) + 2 * T10CycleB k (T10 x) := by rw [h2]
        _ = (x % 10) * T10CycleD k (T10 x) * x +
              (T10CycleD k (T10 x) + 2 * T10CycleB k (T10 x)) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, ← Nat.mul_assoc,
                Nat.mul_comm (T10CycleD k (T10 x)) (x % 10)]

/-- Act V companion result (Exact Linear Cycle Balance for `T_C` and `T_{10}`):
    every `k`-step orbit satisfies `2^k T^k(x) = D_k(x) x + B_k(x)`, and hence
    every positive periodic orbit `T^k(x) = x` (`x ≥ 1`) satisfies `D_k(x) ≤ 2^k`
    and the exact Diophantine cycle balance `(2^k - D_k(x)) * x = B_k(x)`. -/
public theorem cycle_linear_balance_exact :
    (∀ k x : Nat, 2 ^ k * collatzIter k x = collatzCycleD k x * x + collatzCycleB k x) ∧
    (∀ k x : Nat, 2 ^ k * T10Iter k x = T10CycleD k x * x + T10CycleB k x) ∧
    (∀ k x : Nat, x ≥ 1 → collatzIter k x = x →
      collatzCycleD k x ≤ 2 ^ k ∧ (2 ^ k - collatzCycleD k x) * x = collatzCycleB k x) ∧
    (∀ k x : Nat, x ≥ 1 → T10Iter k x = x →
      T10CycleD k x ≤ 2 ^ k ∧ (2 ^ k - T10CycleD k x) * x = T10CycleB k x) := by
  refine ⟨collatz_affine_step, T10_affine_step, ?_, ?_⟩
  · intro k x hx hcyc
    have h := collatz_affine_step k x
    rw [hcyc] at h
    have hle : collatzCycleD k x ≤ 2 ^ k := by
      have hm : collatzCycleD k x * x ≤ 2 ^ k * x := by omega
      exact Nat.le_of_mul_le_mul_right hm (by omega)
    refine ⟨hle, ?_⟩
    rw [Nat.sub_mul]
    omega
  · intro k x hx hcyc
    have h := T10_affine_step k x
    rw [hcyc] at h
    have hle : T10CycleD k x ≤ 2 ^ k := by
      have hm : T10CycleD k x * x ≤ 2 ^ k * x := by omega
      exact Nat.le_of_mul_le_mul_right hm (by omega)
    refine ⟨hle, ?_⟩
    rw [Nat.sub_mul]
    omega

private theorem T10Iter_add_local (j k x : Nat) :
    T10Iter (j + k) x = T10Iter k (T10Iter j x) := by
  induction j generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ j ih => rw [Nat.succ_add]; exact ih (T10 x)

private theorem T10Iter_succ_right (i x : Nat) :
    T10Iter (i + 1) x = T10 (T10Iter i x) := by
  rw [T10Iter_add_local i 1 x]; rfl

private theorem orbitSum_shift (g : Nat → Nat) :
    ∀ S x : Nat,
      sumNat S (fun i => g (T10Iter i x)) + g (T10Iter S x) =
      g x + sumNat S (fun i => g (T10Iter i (T10 x)))
  | 0, x => by simp [sumNat, T10Iter]
  | S + 1, x => by
    simp only [sumNat]
    have hprev := orbitSum_shift g S x
    have hS : T10Iter (S + 1) x = T10Iter S (T10 x) := rfl
    rw [hS]
    omega

private theorem orbitDigitCount_eq_sumNat (d : Nat) :
    ∀ S x : Nat, orbitDigitCount d S x = sumNat S (fun i => if T10Iter i x % 10 = d then 1 else 0)
  | 0, _ => rfl
  | S + 1, x => by
    simp only [orbitDigitCount]
    rw [orbitDigitCount_eq_sumNat d S (T10 x)]
    have hsh := orbitSum_shift (fun y => if y % 10 = d then 1 else 0) S x
    simp only [sumNat]
    omega

private theorem sumNat_add_local (S : Nat) (f g : Nat → Nat) :
    sumNat S (fun i => f i + g i) = sumNat S f + sumNat S g := by
  induction S with
  | zero => rfl
  | succ S ih => simp only [sumNat, ih]; omega

private theorem sumNat_congr_local (S : Nat) (f g : Nat → Nat) (h : ∀ i, f i = g i) :
    sumNat S f = sumNat S g := by
  induction S with
  | zero => rfl
  | succ S ih => simp only [sumNat, ih, h S]

private theorem T10_mod5_zero_cases (y : Nat) :
    (if T10 y % 5 = 0 then 1 else 0) =
      (if y % 10 = 0 then 1 else 0) + (if y % 10 = 3 then 1 else 0) +
      (if y % 10 = 7 then 1 else 0) := by
  have hm : y % 10 = 0 ∨ y % 10 = 1 ∨ y % 10 = 2 ∨ y % 10 = 3 ∨ y % 10 = 4 ∨
            y % 10 = 5 ∨ y % 10 = 6 ∨ y % 10 = 7 ∨ y % 10 = 8 ∨ y % 10 = 9 := by omega
  unfold T10
  rcases hm with h | h | h | h | h | h | h | h | h | h
  · have hev : y % 2 = 0 := by omega
    have h5 : y / 2 % 5 = 0 := by omega
    simp [hev, h, h5]
  · have hodd : y % 2 ≠ 0 := by omega
    have h5 : (y + 1) / 2 % 5 ≠ 0 := by omega
    simp [hodd, h, h5]
  · have hev : y % 2 = 0 := by omega
    have h5 : y / 2 % 5 ≠ 0 := by omega
    simp [hev, h, h5]
  · have hodd : y % 2 ≠ 0 := by omega
    have h5 : (3 * y + 1) / 2 % 5 = 0 := by omega
    simp [hodd, h, h5]
  · have hev : y % 2 = 0 := by omega
    have h5 : y / 2 % 5 ≠ 0 := by omega
    simp [hev, h, h5]
  · have hodd : y % 2 ≠ 0 := by omega
    have h5 : (5 * y + 1) / 2 % 5 ≠ 0 := by omega
    simp [hodd, h, h5]
  · have hev : y % 2 = 0 := by omega
    have h5 : y / 2 % 5 ≠ 0 := by omega
    simp [hev, h, h5]
  · have hodd : y % 2 ≠ 0 := by omega
    have h5 : (7 * y + 1) / 2 % 5 = 0 := by omega
    simp [hodd, h, h5]
  · have hev : y % 2 = 0 := by omega
    have h5 : y / 2 % 5 ≠ 0 := by omega
    simp [hev, h, h5]
  · have hodd : y % 2 ≠ 0 := by omega
    have h5 : (9 * y + 1) / 2 % 5 ≠ 0 := by omega
    simp [hodd, h, h5]

private theorem T10CycleD_eq_pow_prod (S : Nat) :
    ∀ x : Nat,
      T10CycleD S x =
        3 ^ orbitDigitCount 3 S x * 5 ^ orbitDigitCount 5 S x *
        7 ^ orbitDigitCount 7 S x * 9 ^ orbitDigitCount 9 S x := by
  induction S with
  | zero => intro _; rfl
  | succ S ih =>
    intro x
    simp only [T10CycleD, orbitDigitCount]
    rw [ih (T10 x)]
    have hm : x % 10 = 0 ∨ x % 10 = 1 ∨ x % 10 = 2 ∨ x % 10 = 3 ∨ x % 10 = 4 ∨
              x % 10 = 5 ∨ x % 10 = 6 ∨ x % 10 = 7 ∨ x % 10 = 8 ∨ x % 10 = 9 := by omega
    rcases hm with h | h | h | h | h | h | h | h | h | h
    · have hev : x % 2 = 0 := by omega
      simp [hev, h]
    · have hodd : x % 2 ≠ 0 := by omega
      simp [hodd, h]
    · have hev : x % 2 = 0 := by omega
      simp [hev, h]
    · have hodd : x % 2 ≠ 0 := by omega
      simp [hodd, h, Nat.add_comm 1, Nat.pow_succ]; ac_rfl
    · have hev : x % 2 = 0 := by omega
      simp [hev, h]
    · have hodd : x % 2 ≠ 0 := by omega
      simp [hodd, h, Nat.add_comm 1, Nat.pow_succ]; ac_rfl
    · have hev : x % 2 = 0 := by omega
      simp [hev, h]
    · have hodd : x % 2 ≠ 0 := by omega
      simp [hodd, h, Nat.add_comm 1, Nat.pow_succ]; ac_rfl
    · have hev : x % 2 = 0 := by omega
      simp [hev, h]
    · have hodd : x % 2 ≠ 0 := by omega
      simp [hodd, h, Nat.add_comm 1, Nat.pow_succ]; ac_rfl

/-- Act V companion result (Exact Mod-5 Flow Conservation on Every Periodic `T_10` Orbit):
    on ANY periodic `T_10` orbit `T10Iter S x = x`, the count of last-digit-`5` steps equals
    the sum of last-digit-`3` and last-digit-`7` steps, and hence
    `T10CycleD S x = balD (orbitDigitCount 3 S x) (orbitDigitCount 7 S x) (orbitDigitCount 9 S x)`. -/
public theorem periodic_K5_eq (x S : Nat) (hper : T10Iter S x = x) :
    orbitDigitCount 5 S x = orbitDigitCount 3 S x + orbitDigitCount 7 S x ∧
    T10CycleD S x = balD (orbitDigitCount 3 S x) (orbitDigitCount 7 S x) (orbitDigitCount 9 S x) := by
  have hsh := orbitSum_shift (fun y => if y % 5 = 0 then 1 else 0) S x
  rw [hper] at hsh
  have hstep : ∀ i, T10Iter i (T10 x) = T10 (T10Iter i x) := by
    intro i
    have h1 : T10Iter (i + 1) x = T10Iter i (T10 x) := rfl
    rw [← h1, T10Iter_succ_right i x]
  have hcongr :
      sumNat S (fun i => if T10Iter i (T10 x) % 5 = 0 then 1 else 0) =
      sumNat S (fun i => if T10 (T10Iter i x) % 5 = 0 then 1 else 0) :=
    sumNat_congr_local S _ _ (fun i => by rw [hstep i])
  have heq :
      sumNat S (fun i => if T10Iter i x % 5 = 0 then 1 else 0) =
      sumNat S (fun i => if T10 (T10Iter i x) % 5 = 0 then 1 else 0) := by
    rw [hcongr] at hsh
    omega
  have hlhs :
      sumNat S (fun i => if T10Iter i x % 5 = 0 then 1 else 0) =
      orbitDigitCount 0 S x + orbitDigitCount 5 S x := by
    rw [orbitDigitCount_eq_sumNat 0, orbitDigitCount_eq_sumNat 5, ← sumNat_add_local]
    apply sumNat_congr_local
    intro i
    by_cases h0 : T10Iter i x % 10 = 0
    · have h5 : T10Iter i x % 5 = 0 := by omega
      simp [h0, h5]
    · by_cases h5d : T10Iter i x % 10 = 5
      · have h5 : T10Iter i x % 5 = 0 := by omega
        simp [h5, h5d]
      · have hne5 : T10Iter i x % 5 ≠ 0 := by omega
        simp [h0, h5d, hne5]
  have hrhs :
      sumNat S (fun i => if T10 (T10Iter i x) % 5 = 0 then 1 else 0) =
      orbitDigitCount 0 S x + orbitDigitCount 3 S x + orbitDigitCount 7 S x := by
    rw [orbitDigitCount_eq_sumNat 0, orbitDigitCount_eq_sumNat 3, orbitDigitCount_eq_sumNat 7,
        ← sumNat_add_local, ← sumNat_add_local]
    apply sumNat_congr_local
    intro i; exact T10_mod5_zero_cases (T10Iter i x)
  have hK5 : orbitDigitCount 5 S x = orbitDigitCount 3 S x + orbitDigitCount 7 S x := by omega
  refine ⟨hK5, ?_⟩
  rw [T10CycleD_eq_pow_prod S x, hK5]
  unfold balD
  have h15 : (15 : Nat) = 3 * 5 := by decide
  have h35 : (35 : Nat) = 5 * 7 := by decide
  rw [h15, h35, Nat.mul_pow, Nat.mul_pow, Nat.pow_add]
  ac_rfl

private theorem T10CycleD_odd_local (k x : Nat) : T10CycleD k x % 2 = 1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [T10CycleD]
    by_cases hev : x % 2 = 0
    · simp only [hev, ↓reduceIte, Nat.one_mul]; exact ih (T10 x)
    · simp only [hev, ↓reduceIte]
      have hd : (x % 10) % 2 = 1 := by omega
      rw [Nat.mul_mod, hd, ih (T10 x)]

private theorem mul_eq_one_local {a b : Nat} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  cases a with
  | zero => simp at h
  | succ a' =>
    cases a' with
    | zero => exact ⟨rfl, by simpa using h⟩
    | succ a'' =>
      cases b with
      | zero => simp at h
      | succ b' =>
        rw [Nat.mul_succ] at h
        omega

private theorem T10Iter_strict_dec_of_D_eq_one (k : Nat) :
    ∀ y : Nat, k ≥ 1 → y ≥ 2 → T10CycleD k y = 1 → T10Iter k y < y := by
  induction k with
  | zero => intro _ hk; omega
  | succ k ih =>
    intro y _ hy hD
    simp only [T10CycleD] at hD
    have hm1 : (if y % 2 = 0 then 1 else y % 10) = 1 ∧ T10CycleD k (T10 y) = 1 :=
      mul_eq_one_local hD
    have hstep_lt : T10 y < y ∧ 1 ≤ T10 y := by
      unfold T10
      cases h2 : y % 2 with
      | zero =>
        simp only [↓reduceIte]; exact ⟨by omega, by omega⟩
      | succ r =>
        have hne : r + 1 ≠ 0 := Nat.succ_ne_zero r
        rw [h2] at hm1
        simp only [hne, ↓reduceIte] at hm1 ⊢
        rw [hm1.1]; exact ⟨by omega, by omega⟩
    cases k with
    | zero => exact hstep_lt.1
    | succ k' =>
      cases hTy : T10 y with
      | zero => omega
      | succ m =>
        cases m with
        | zero =>
          have hfix : ∀ n, T10Iter n 1 = 1 := by
            intro n; induction n with
            | zero => rfl
            | succ n ihn =>
              have : T10 1 = 1 := rfl
              simp only [T10Iter, this]; exact ihn
          have hstep1 : T10Iter (k' + 2) y = T10Iter (k' + 1) (T10 y) := rfl
          rw [hstep1, hTy, hfix (k' + 1)]; omega
        | succ m' =>
          have hlt := ih (T10 y) (by omega) (by omega) hm1.2
          have hstep1 : T10Iter (k' + 2) y = T10Iter (k' + 1) (T10 y) := rfl
          rw [hstep1]; omega

private theorem T10CycleD_step_le (k x : Nat) : T10CycleD k (T10 x) ≤ T10CycleD (k + 1) x := by
  simp only [T10CycleD]
  have hm : 1 ≤ (if x % 2 = 0 then 1 else x % 10) := by
    by_cases hev : x % 2 = 0
    · simp [hev]
    · simp [hev]; omega
  calc T10CycleD k (T10 x) = 1 * T10CycleD k (T10 x) := (Nat.one_mul _).symm
    _ ≤ (if x % 2 = 0 then 1 else x % 10) * T10CycleD k (T10 x) := Nat.mul_le_mul_right _ hm

private theorem T10CycleB_le_bound (k : Nat) :
    ∀ x M : Nat, T10CycleD k x ≤ M → T10CycleB k x ≤ (2 ^ k - 1) * M := by
  induction k with
  | zero => intro _ _ _; simp [T10CycleB]
  | succ k ih =>
    intro x M hM
    simp only [T10CycleB]
    have hsub : T10CycleD k (T10 x) ≤ M := Nat.le_trans (T10CycleD_step_le k x) hM
    have hih := ih (T10 x) M hsub
    have hfst : (if x % 2 = 0 then 0 else T10CycleD k (T10 x)) ≤ M := by
      by_cases hev : x % 2 = 0
      · simp [hev]
      · simp [hev]; exact hsub
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ (k + 1) - 1 = 1 + 2 * (2 ^ k - 1) := by rw [Nat.pow_succ]; omega
    rw [h2, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    exact Nat.add_le_add hfst (Nat.mul_le_mul_left 2 hih)

private def s4Ok (x : Nat) : Bool :=
  !(2 <= x && T10Iter 4 x == x && T10CycleD 4 x == 15) ||
    (x == 5 || x == 13 || x == 20 || x == 10)

private def checkS4Span (lo : Nat) : Nat → Bool
  | 0 => true
  | len + 1 => s4Ok (lo + len) && checkS4Span lo len

private theorem checkS4Span_sound (lo : Nat) :
    ∀ len : Nat, checkS4Span lo len = true → ∀ x : Nat, lo ≤ x → x < lo + len → s4Ok x = true
  | 0, _, _, hx1, hx2 => by omega
  | len + 1, hok, x, hx1, hx2 => by
    unfold checkS4Span at hok
    have h1 : s4Ok (lo + len) = true := (Bool.and_eq_true _ _ ▸ hok).1
    have h2 : checkS4Span lo len = true := (Bool.and_eq_true _ _ ▸ hok).2
    by_cases hlt : x < lo + len
    · exact checkS4Span_sound lo len h2 x hx1 hlt
    · have heq : x = lo + len := by omega
      rw [heq]; exact h1

private theorem unit_gap_S4_c0 : checkS4Span 0 60 = true := by decide
private theorem unit_gap_S4_c1 : checkS4Span 60 60 = true := by decide
private theorem unit_gap_S4_c2 : checkS4Span 120 60 = true := by decide
private theorem unit_gap_S4_c3 : checkS4Span 180 46 = true := by decide

private theorem unit_gap_S4_finite_check (x : Nat) (hlt : x < 226)
    (hx : 2 ≤ x) (hper : T10Iter 4 x = x) (hD15 : T10CycleD 4 x = 15) :
    x = 5 ∨ x = 13 ∨ x = 20 ∨ x = 10 := by
  have hok : s4Ok x = true := by
    by_cases h1 : x < 60
    · exact checkS4Span_sound 0 60 unit_gap_S4_c0 x (Nat.zero_le x) h1
    · by_cases h2 : x < 120
      · exact checkS4Span_sound 60 60 unit_gap_S4_c1 x (by omega) h2
      · by_cases h3 : x < 180
        · exact checkS4Span_sound 120 60 unit_gap_S4_c2 x (by omega) h3
        · exact checkS4Span_sound 180 46 unit_gap_S4_c3 x (by omega) hlt
  unfold s4Ok at hok
  have hcond : (2 <= x && T10Iter 4 x == x && T10CycleD 4 x == 15) = true := by
    simp [hx, hper, hD15]
  rw [hcond] at hok
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hok
  rcases hok with ((h5 | h13) | h20) | h10
  · exact Or.inl h5
  · exact Or.inr (Or.inl h13)
  · exact Or.inr (Or.inr (Or.inl h20))
  · exact Or.inr (Or.inr (Or.inr h10))

/-- Act V companion result (Complete Unconditional Decimal Shortcut Periodic-Orbit Gap Dichotomy):
    for EVERY positive periodic `T_10` shortcut orbit `T10Iter S x = x` with `x ≥ 2` and `S ≥ 1`,
    EITHER it is a single traversal (`S = 4`) of the unit-gap 4-step `T_10` cycle `{5, 13, 20, 10}`
    (corresponding to a 6-step raw `fBase 10` cycle) with `2^S - T10CycleD S x = 1`, OR its cycle
    denominator strictly satisfies `T10CycleD S x < 2^S` and `7 ≤ 2^S - T10CycleD S x`. -/
public theorem periodic_orbit_gap_dichotomy (x S : Nat) (hx : 2 ≤ x) (hS : 1 ≤ S)
    (hper : T10Iter S x = x) :
    (S = 4 ∧ (x = 5 ∨ x = 13 ∨ x = 20 ∨ x = 10) ∧ 2 ^ S - T10CycleD S x = 1) ∨
    (T10CycleD S x < 2 ^ S ∧ 7 ≤ 2 ^ S - T10CycleD S x) := by
  have hbal := (cycle_linear_balance_exact.2.2.2 S x (by omega) hper)
  have hD_le : T10CycleD S x ≤ 2 ^ S := hbal.1
  have hD_lt : T10CycleD S x < 2 ^ S := by
    have hodd := T10CycleD_odd_local S x
    have hev : 2 ^ S % 2 = 0 := by
      have hS' : S = (S - 1) + 1 := by omega
      rw [hS', Nat.pow_succ]; omega
    omega
  have hD_gt1 : T10CycleD S x > 1 := by
    have hodd := T10CycleD_odd_local S x
    by_cases h1 : T10CycleD S x = 1
    · exfalso
      have hlt := T10Iter_strict_dec_of_D_eq_one S x hS hx h1
      omega
    · omega
  have hK := (periodic_K5_eq x S hper).2
  by_cases hQ1 : 2 ^ S - T10CycleD S x = 1
  · left
    have hclass := (decimal_unit_gap_classification S
      (orbitDigitCount 3 S x) (orbitDigitCount 7 S x) (orbitDigitCount 9 S x) hS).mp
      ⟨hK ▸ hD_lt, hK ▸ hQ1⟩
    rcases hclass with ⟨hS1, hk3, hk7, hk9⟩ | ⟨hS4, hk3, hk7, hk9⟩
    · exfalso
      rw [hk3, hk7, hk9] at hK
      have hD1 : balD 0 0 0 = 1 := rfl
      omega
    · subst hS4
      have hD15 : T10CycleD 4 x = 15 := by rw [hK, hk3, hk7, hk9]; decide
      have hx_eq_B : x = T10CycleB 4 x := by
        have hb := hbal.2
        rw [hQ1, Nat.one_mul] at hb
        exact hb
      have hx_le : x ≤ 225 := by
        have hB := T10CycleB_le_bound 4 x 15 (by omega)
        have h225 : (2 ^ 4 - 1) * 15 = 225 := by decide
        omega
      have hx_mem := unit_gap_S4_finite_check x (by omega) hx hper hD15
      exact ⟨rfl, hx_mem, hQ1⟩
  · right
    refine ⟨hD_lt, ?_⟩
    have hQgt1 : 2 ^ S - balD (orbitDigitCount 3 S x) (orbitDigitCount 7 S x) (orbitDigitCount 9 S x) > 1 := by
      rw [← hK]; omega
    have hDgt1' : balD (orbitDigitCount 3 S x) (orbitDigitCount 7 S x) (orbitDigitCount 9 S x) > 1 := by
      rw [← hK]; exact hD_gt1
    have h7 := decimal_gap_ge_7 S
      (orbitDigitCount 3 S x) (orbitDigitCount 7 S x) (orbitDigitCount 9 S x) hDgt1' hQgt1
    rw [← hK] at h7
    exact h7

end OuroborosCollatz
