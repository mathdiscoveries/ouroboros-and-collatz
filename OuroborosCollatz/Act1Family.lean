/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosCollatz.Defs

/-!
# Act I: One Rule, Bases 4 and 10 (`Act1Family`)

Pure-kernel, zero-Mathlib Lean 4.35.0 proofs unifying the base-`b`
last-digit Collatz family:

1. `base4_iter_eq_collatz`: exact conjugacy `f_4^(2k)(2y+1) = 2 T_C^k(y) + 1`.
2. `base4_attracts_1_3_iff_collatz`: Base-4 `{1,3}`-attraction equals the
   classical Collatz Conjecture.
3. `base2_universal` & `base5_universal`: complete global attraction to `1`
   in bases `2` and `5`.
4. `mod4_single_halving`: for every `4 ∣ b` and odd `n`, `f_b(n) ≡ 2 (mod 4)`
   (single halving only, explaining the even-base drift jump at `b = 4m ≥ 8`).
5. `odd_base_trapdoor`: for every odd base `b` and odd `m`, `f_b(b * m) = 1`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace OuroborosCollatz

/-- Composition law for `fBaseIter`. -/
private theorem fBaseIter_add (b j k n : Nat) :
    fBaseIter b (j + k) n = fBaseIter b k (fBaseIter b j n) := by
  induction j generalizing n with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ j ih =>
    rw [Nat.succ_add]
    exact ih (fBase b n)

/-- Single two-step conjugacy between `f_4` on odd integers `2y + 1` and `T_C`. -/
private theorem base4_two_steps (y : Nat) :
    fBase 4 (fBase 4 (2 * y + 1)) = 2 * collatzShortcut y + 1 := by
  unfold fBase collatzShortcut
  by_cases hy : y % 2 = 0
  · have hodd : (2 * y + 1) % 2 ≠ 0 := by omega
    have hmod4 : (2 * y + 1) % 4 = 1 := by omega
    have hev : (1 * (2 * y + 1) + 1) % 2 = 0 := by omega
    simp only [hodd, hmod4, hev, hy, ↓reduceIte]
    omega
  · have hodd : (2 * y + 1) % 2 ≠ 0 := by omega
    have hmod4 : (2 * y + 1) % 4 = 3 := by omega
    have hev : (3 * (2 * y + 1) + 1) % 2 = 0 := by omega
    simp only [hodd, hmod4, hev, hy, ↓reduceIte]
    omega

/-- Paper Theorem 1 (Base-4 / Collatz conjugacy): `f_4^(2k)(2y+1) = 2 T_C^k(y) + 1`. -/
public theorem base4_iter_eq_collatz (k y : Nat) :
    fBaseIter 4 (2 * k) (2 * y + 1) = 2 * collatzIter k y + 1 := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    have hstep : fBaseIter 4 (2 * (k + 1)) (2 * y + 1) =
        fBaseIter 4 (2 * k) (fBase 4 (fBase 4 (2 * y + 1))) := by
      have heq : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [heq, fBaseIter_add]
      rfl
    rw [hstep, base4_two_steps]
    exact ih (collatzShortcut y)

/-- `collatzShortcut` preserves positivity (`y ≥ 1 → T_C(y) ≥ 1`). -/
private theorem collatzShortcut_pos (y : Nat) (hy : y ≥ 1) :
    collatzShortcut y ≥ 1 := by
  unfold collatzShortcut
  split <;> omega

/-- `collatzIter` preserves positivity. -/
private theorem collatzIter_pos (k y : Nat) (hy : y ≥ 1) :
    collatzIter k y ≥ 1 := by
  induction k generalizing y with
  | zero => exact hy
  | succ k ih => exact ih (collatzShortcut y) (collatzShortcut_pos y hy)

/-- Under `f_4`, every odd start `2y + 1` with `y ≥ 1` has odd `f_4^(2k)(2y+1) ≥ 3`
    and even `f_4^(2k+1)(2y+1) ≥ 4`, so it NEVER visits `1`. -/
public theorem base4_no_odd_gt1_reaches_one (k y : Nat) (hy : y ≥ 1) :
    fBaseIter 4 k (2 * y + 1) ≠ 1 := by
  have hk : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
  rcases hk with hev | hodd
  · rw [hev, base4_iter_eq_collatz]
    have hpos := collatzIter_pos (k / 2) y hy
    omega
  · rw [hodd, fBaseIter_add, base4_iter_eq_collatz]
    let z := collatzIter (k / 2) y
    have hz : z ≥ 1 := collatzIter_pos (k / 2) y hy
    show fBase 4 (2 * z + 1) ≠ 1
    unfold fBase
    have ho : (2 * z + 1) % 2 ≠ 0 := by omega
    have hm : (2 * z + 1) % 4 = 1 ∨ (2 * z + 1) % 4 = 3 := by omega
    simp only [ho, ↓reduceIte]
    rcases hm with h1 | h3
    · rw [h1]; omega
    · rw [h3]; omega

/-- Every positive integer `n` halves under `fBase b` in finitely many steps to an odd `2y + 1`. -/
private theorem halve_to_odd (b : Nat) :
    ∀ n : Nat, n ≥ 1 → ∃ j y : Nat, fBaseIter b j n = 2 * y + 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hev : n % 2 = 0
    · have hlt : n / 2 < n := by omega
      have hpos : n / 2 ≥ 1 := by omega
      obtain ⟨j, y, hj⟩ := ih (n / 2) hlt hpos
      refine ⟨j + 1, y, ?_⟩
      have h1 : fBase b n = n / 2 := by
        unfold fBase
        simp [hev]
      show fBaseIter b j (fBase b n) = 2 * y + 1
      rw [h1]
      exact hj
    · refine ⟨0, n / 2, ?_⟩
      show n = 2 * (n / 2) + 1
      omega

/-- Act I companion result (Theorem 1): Base-4 `{1,3}`-attraction is logically equivalent to the
    classical Collatz Conjecture. -/
public theorem base4_attracts_1_3_iff_collatz :
    Base4AttractionConjecture ↔ CollatzConjecture := by
  constructor
  · intro h4 y hy
    obtain ⟨k, hk⟩ := h4 (2 * y + 1) (by omega)
    have hne1 : fBaseIter 4 k (2 * y + 1) ≠ 1 := base4_no_odd_gt1_reaches_one k y hy
    have h3 : fBaseIter 4 k (2 * y + 1) = 3 := by
      rcases hk with h1 | h3
      · exact absurd h1 hne1
      · exact h3
    have hke : k % 2 = 0 := by
      cases hk2 : k % 2 with
      | zero => rfl
      | succ m =>
        exfalso
        have hk1 : k = 2 * (k / 2) + 1 := by omega
        rw [hk1, fBaseIter_add, base4_iter_eq_collatz] at h3
        let z := collatzIter (k / 2) y
        have hf : fBase 4 (2 * z + 1) = 3 := h3
        unfold fBase at hf
        have ho : (2 * z + 1) % 2 ≠ 0 := by omega
        have hm : (2 * z + 1) % 4 = 1 ∨ (2 * z + 1) % 4 = 3 := by omega
        simp only [ho, ↓reduceIte] at hf
        rcases hm with h1 | h3'
        · rw [h1] at hf; omega
        · rw [h3'] at hf; omega
    have hk2 : k = 2 * (k / 2) := by omega
    rw [hk2, base4_iter_eq_collatz] at h3
    exact ⟨k / 2, by omega⟩
  · intro hC n hn
    obtain ⟨j, y, hj⟩ := halve_to_odd 4 n hn
    by_cases hy0 : y = 0
    · refine ⟨j, Or.inl ?_⟩
      rw [hj, hy0]
    · obtain ⟨k, hk⟩ := hC y (by omega)
      refine ⟨j + 2 * k, Or.inr ?_⟩
      rw [fBaseIter_add, hj, base4_iter_eq_collatz, hk]

/-- Act I companion result (Base 2 universal attraction): every positive integer reaches `1` under `f_2`. -/
public theorem base2_universal : ∀ n : Nat, n ≥ 1 → ∃ k : Nat, fBaseIter 2 k n = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    · by_cases hev : n % 2 = 0
      · obtain ⟨k, hk⟩ := ih (n / 2) (by omega) (by omega)
        refine ⟨k + 1, ?_⟩
        show fBaseIter 2 k (fBase 2 n) = 1
        have hf : fBase 2 n = n / 2 := by unfold fBase; simp [hev]
        rw [hf]; exact hk
      · have h2step : fBase 2 (fBase 2 n) = (n + 1) / 2 := by
          have hm : n % 2 = 1 := by omega
          have hf1 : fBase 2 n = n + 1 := by
            unfold fBase
            simp [hm]
          rw [hf1]
          unfold fBase
          have hev2 : (n + 1) % 2 = 0 := by omega
          simp only [hev2, ↓reduceIte]
        obtain ⟨k, hk⟩ := ih ((n + 1) / 2) (by omega) (by omega)
        refine ⟨k + 2, ?_⟩
        have hstep : fBaseIter 2 (k + 2) n = fBaseIter 2 k (fBase 2 (fBase 2 n)) := by
          have heq : k + 2 = 2 + k := by omega
          rw [heq, fBaseIter_add]; rfl
        rw [hstep, h2step]; exact hk

/-- Act I companion result (Base 5 universal attraction): every positive integer reaches `1` under `f_5`. -/
public theorem base5_universal : ∀ n : Nat, n ≥ 1 → ∃ k : Nat, fBaseIter 5 k n = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    · by_cases hev : n % 2 = 0
      · obtain ⟨k, hk⟩ := ih (n / 2) (by omega) (by omega)
        refine ⟨k + 1, ?_⟩
        show fBaseIter 5 k (fBase 5 n) = 1
        have hf : fBase 5 n = n / 2 := by unfold fBase; simp [hev]
        rw [hf]; exact hk
      · have hm : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
        rcases hm with h0 | h1m | h2m | h3m | h4m
        · -- Odd multiple of 5: jumps straight to 1 in 1 step!
          refine ⟨1, ?_⟩
          show fBase 5 n = 1
          unfold fBase
          simp [hev, h0]
        · -- n ≡ 1 (mod 5), odd: 1*n + 1 even -> (n+1)/2 < n
          have h2step : fBase 5 (fBase 5 n) = (n + 1) / 2 := by
            unfold fBase
            have hev2 : (1 * n + 1) % 2 = 0 := by omega
            simp only [hev, h1m, hev2, ↓reduceIte]; omega
          obtain ⟨k, hk⟩ := ih ((n + 1) / 2) (by omega) (by omega)
          refine ⟨k + 2, ?_⟩
          have hs : fBaseIter 5 (k + 2) n = fBaseIter 5 k (fBase 5 (fBase 5 n)) := by
            have heq : k + 2 = 2 + k := by omega
            rw [heq, fBaseIter_add]; rfl
          rw [hs, h2step]; exact hk
        · -- n ≡ 2 (mod 5), odd -> 2n+1 ≡ 0 (mod 5) and odd -> jumps to 1 in 2 steps!
          refine ⟨2, ?_⟩
          show fBase 5 (fBase 5 n) = 1
          unfold fBase
          have hodd2 : (2 * n + 1) % 2 ≠ 0 := by omega
          have hm2 : (2 * n + 1) % 5 = 0 := by omega
          simp only [hev, h2m, hodd2, hm2, ↓reduceIte]; omega
        · -- n ≡ 3 (mod 5), odd -> 3n+1 ≡ 0 (mod 10) -> /2 gives (3n+1)/2 ≡ 0 (mod 5):
          -- either odd (jumps to 1 in 1 step) or even (divides by 4 to (3n+1)/4 < n)!
          have hf1 : fBase 5 n = 3 * n + 1 := by unfold fBase; simp [hev, h3m]
          have hf2 : fBase 5 (3 * n + 1) = (3 * n + 1) / 2 := by
            unfold fBase
            have h2e : (3 * n + 1) % 2 = 0 := by omega
            simp [h2e]
          by_cases h4e : ((3 * n + 1) / 2) % 2 = 0
          · have hf3 : fBase 5 ((3 * n + 1) / 2) = (3 * n + 1) / 4 := by
              unfold fBase; simp [h4e]; omega
            obtain ⟨k, hk⟩ := ih ((3 * n + 1) / 4) (by omega) (by omega)
            refine ⟨k + 3, ?_⟩
            have hs : fBaseIter 5 (k + 3) n = fBaseIter 5 k (fBase 5 (fBase 5 (fBase 5 n))) := by
              have heq : k + 3 = 3 + k := by omega
              rw [heq, fBaseIter_add]; rfl
            rw [hs, hf1, hf2, hf3]; exact hk
          · refine ⟨3, ?_⟩
            show fBase 5 (fBase 5 (fBase 5 n)) = 1
            rw [hf1, hf2]
            unfold fBase
            have hm5 : ((3 * n + 1) / 2) % 5 = 0 := by omega
            simp [h4e, hm5]
        · -- n ≡ 4 (mod 5), odd -> 4n+1 ≡ 2 (mod 5) and odd -> 2(4n+1)+1 ≡ 0 (mod 5) and odd -> 1 in 3 steps!
          refine ⟨3, ?_⟩
          show fBase 5 (fBase 5 (fBase 5 n)) = 1
          have hf1 : fBase 5 n = 4 * n + 1 := by unfold fBase; simp [hev, h4m]
          have hodd1 : (4 * n + 1) % 2 ≠ 0 := by omega
          have hm1 : (4 * n + 1) % 5 = 2 := by omega
          have hf2 : fBase 5 (4 * n + 1) = 2 * (4 * n + 1) + 1 := by
            unfold fBase; simp [hodd1, hm1]
          have hodd2 : (2 * (4 * n + 1) + 1) % 2 ≠ 0 := by omega
          have hm2 : (2 * (4 * n + 1) + 1) % 5 = 0 := by omega
          rw [hf1, hf2]
          unfold fBase; simp [hm2]

/-- Act I companion result (Even-base single-halving obstruction): whenever `4 ∣ b` and `n` is odd,
    `f_b(n) ≡ 2 (mod 4)` (taking at most one halving before returning to odd). -/
public theorem mod4_single_halving (b n : Nat) (hb : b % 4 = 0) (hn : n % 2 = 1) :
    fBase b n % 4 = 2 := by
  unfold fBase
  have hne : n % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hd : (n % b) % 4 = n % 4 := by
    have h1 : n = b * (n / b) + n % b := (Nat.div_add_mod n b).symm
    have h2 : b = 4 * (b / 4) := by omega
    have h3 : n = 4 * ((b / 4) * (n / b)) + n % b := by
      calc n = b * (n / b) + n % b := h1
        _ = (4 * (b / 4)) * (n / b) + n % b := by rw [← h2]
        _ = 4 * ((b / 4) * (n / b)) + n % b := by rw [Nat.mul_assoc]
    omega
  have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  have hmul : ((n % b) * n) % 4 = ((n % b) % 4 * (n % 4)) % 4 := Nat.mul_mod (n % b) n 4
  rw [hd] at hmul
  rcases hn4 with h1 | h3
  · rw [h1] at hmul; omega
  · rw [h3] at hmul; omega

/-- Act I companion result (Odd-base prime/multiple trapdoor): for any odd base `b` and odd `m`,
    `f_b(b * m) = 1`. -/
public theorem odd_base_trapdoor (b m : Nat) (hb : b % 2 = 1) (hm : m % 2 = 1) :
    fBase b (b * m) = 1 := by
  unfold fBase
  have hodd : (b * m) % 2 = 1 := by
    rw [Nat.mul_mod, hb, hm]
  have hne : (b * m) % 2 ≠ 0 := by omega
  have hmod : (b * m) % b = 0 := Nat.mul_mod_right b m
  simp [hne, hmod]

private theorem oddProd_even_gt_pow2 (k : Nat) (hk : k ≥ 2) :
    oddProd (2 * k) > 2 ^ (2 * k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h2 : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1
      decide
    · have hk2 : k ≥ 2 := by omega
      have hprev := ih hk2
      have hstep : oddProd (2 * (k + 1)) = oddProd (2 * k) * ((4 * k + 1) * (4 * k + 3)) := by
        have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h1, oddProd, oddProd, Nat.mul_assoc]
        have ha : 2 * (2 * k) + 1 = 4 * k + 1 := by omega
        have hb : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by omega
        rw [ha, hb]
      have hpow : 2 ^ (2 * (k + 1)) = 2 ^ (2 * k) * 4 := by
        have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [h1, Nat.pow_add]
      have h41 : 4 ≤ 4 * k + 1 := by omega
      have h43 : 1 ≤ 4 * k + 3 := by omega
      have hfac : 4 ≤ (4 * k + 1) * (4 * k + 3) := by
        calc 4 = 4 * 1 := by omega
          _ ≤ (4 * k + 1) * (4 * k + 3) := Nat.mul_le_mul h41 h43
      rw [hstep, hpow]
      have hgt : 2 ^ (2 * k) * 4 < oddProd (2 * k) * 4 := Nat.mul_lt_mul_of_pos_right hprev (by decide)
      have hle : oddProd (2 * k) * 4 ≤ oddProd (2 * k) * ((4 * k + 1) * (4 * k + 3)) :=
        Nat.mul_le_mul_left _ hfac
      omega

private theorem oddProd_odd_gt_pow4 (k : Nat) (hk : k ≥ 3) :
    oddProd (2 * k + 1) > 4 ^ (2 * k + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h3 : k < 3
    · have hk2 : k = 2 := by omega
      subst hk2
      decide
    · have hk3 : k ≥ 3 := by omega
      have hprev := ih hk3
      have hstep : oddProd (2 * (k + 1) + 1) = oddProd (2 * k + 1) * ((4 * k + 3) * (4 * k + 5)) := by
        have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
        have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
        rw [h1, oddProd, h2, oddProd, Nat.mul_assoc]
        have ha : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by omega
        have hb : 2 * (2 * k + 1 + 1) + 1 = 4 * k + 5 := by omega
        rw [ha, hb]
      have hpow : 4 ^ (2 * (k + 1) + 1) = 4 ^ (2 * k + 1) * 16 := by
        have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [h1, Nat.pow_add]
      have h43 : 4 ≤ 4 * k + 3 := by omega
      have h45 : 4 ≤ 4 * k + 5 := by omega
      have hfac : 16 ≤ (4 * k + 3) * (4 * k + 5) := by
        calc 16 = 4 * 4 := by decide
          _ ≤ (4 * k + 3) * (4 * k + 5) := Nat.mul_le_mul h43 h45
      rw [hstep, hpow]
      have hgt : 4 ^ (2 * k + 1) * 16 < oddProd (2 * k + 1) * 16 :=
        Nat.mul_lt_mul_of_pos_right hprev (by decide)
      have hle : oddProd (2 * k + 1) * 16 ≤ oddProd (2 * k + 1) * ((4 * k + 3) * (4 * k + 5)) :=
        Nat.mul_le_mul_left _ hfac
      omega

private theorem prodRange_pos (m : Nat) (g : Nat → Nat)
    (hg : ∀ j, j < m → g j ≥ 1) : prodRange m g ≥ 1 := by
  induction m with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    simp only [prodRange]
    have h1 : prodRange m g ≥ 1 := ih (fun j hj => hg j (by omega))
    have h2 : g m ≥ 1 := hg m (by omega)
    have hmul : 1 * 1 ≤ prodRange m g * g m := Nat.mul_le_mul h1 h2
    omega

private theorem prodRange_const_mul (m c : Nat) (g : Nat → Nat) :
    prodRange m (fun j => c * g j) = c ^ m * prodRange m g := by
  induction m with
  | zero => simp [prodRange]
  | succ m ih =>
    simp only [prodRange]
    rw [ih, Nat.pow_succ]
    calc c ^ m * prodRange m g * (c * g m)
        = (c ^ m * prodRange m g) * c * g m := by rw [← Nat.mul_assoc]
      _ = (c ^ m * c) * prodRange m g * g m := by
          rw [Nat.mul_right_comm (c ^ m) (prodRange m g) c]
      _ = (c ^ m * c) * (prodRange m g * g m) := by rw [Nat.mul_assoc]

private theorem prodRange_mul (m : Nat) (a b : Nat → Nat) :
    prodRange m (fun j => a j * b j) = prodRange m a * prodRange m b := by
  induction m with
  | zero => simp [prodRange]
  | succ m ih =>
    simp only [prodRange]
    rw [ih]
    calc prodRange m a * prodRange m b * (a m * b m)
        = prodRange m a * (prodRange m b * (a m * b m)) := Nat.mul_assoc _ _ _
      _ = prodRange m a * (a m * (prodRange m b * b m)) := by
          rw [Nat.mul_left_comm (prodRange m b) (a m) (b m)]
      _ = prodRange m a * a m * (prodRange m b * b m) := (Nat.mul_assoc _ _ _).symm

private theorem prodRange_le_of_le (m : Nat) (a b : Nat → Nat)
    (hle : ∀ j, j < m → a j ≤ b j) : prodRange m a ≤ prodRange m b := by
  induction m with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    simp only [prodRange]
    exact Nat.mul_le_mul (ih (fun j hj => hle j (by omega))) (hle m (by omega))

private theorem prodRange_odd (m : Nat) :
    prodRange m (fun j => 2 * j + 1) = oddProd m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [prodRange, oddProd, ih]

private theorem even_base_mod4_double_step_ge (k j x : Nat)
    (hxmod : x % (4 * k) = 2 * j + 1) :
    (2 * j + 1) * x ≤ 2 * fBaseIter (4 * k) 2 x := by
  have hdiv : x = 2 * (2 * k * (x / (4 * k))) + (2 * j + 1) := by
    have h1 := (Nat.div_add_mod x (4 * k)).symm
    rw [hxmod] at h1
    have h2 : 4 * k * (x / (4 * k)) = 2 * (2 * k * (x / (4 * k))) := by
      have : 4 * k = 2 * (2 * k) := by omega
      rw [this, Nat.mul_assoc]
    omega
  have hodd : x % 2 = 1 := by omega
  have hne : x % 2 ≠ 0 := by omega
  have hf1 : fBase (4 * k) x = (2 * j + 1) * x + 1 := by
    unfold fBase
    simp only [hne, hxmod, ↓reduceIte]
  have hf1_ev : ((2 * j + 1) * x + 1) % 2 = 0 := by
    have hm : ((2 * j + 1) * x) % 2 = 1 := by
      rw [Nat.mul_mod, hodd]
      have : (2 * j + 1) % 2 = 1 := by omega
      rw [this]
    omega
  have hf2 : fBaseIter (4 * k) 2 x = ((2 * j + 1) * x + 1) / 2 := by
    show fBase (4 * k) (fBase (4 * k) x) = ((2 * j + 1) * x + 1) / 2
    rw [hf1]
    unfold fBase
    simp only [hf1_ev, ↓reduceIte]
  rw [hf2]
  omega

private theorem even_base_mod2_odd_step_ge (k j x : Nat)
    (hxmod : x % (4 * k + 2) = 2 * j + 1) :
    (2 * j + 1) * x ≤ fBase (4 * k + 2) x := by
  have hdiv : x = 2 * ((2 * k + 1) * (x / (4 * k + 2))) + (2 * j + 1) := by
    have h1 := (Nat.div_add_mod x (4 * k + 2)).symm
    rw [hxmod] at h1
    have h2 : (4 * k + 2) * (x / (4 * k + 2)) = 2 * ((2 * k + 1) * (x / (4 * k + 2))) := by
      have : 4 * k + 2 = 2 * (2 * k + 1) := by omega
      rw [this, Nat.mul_assoc]
    omega
  have hne : x % 2 ≠ 0 := by omega
  have hf1 : fBase (4 * k + 2) x = (2 * j + 1) * x + 1 := by
    unfold fBase
    simp only [hne, hxmod, ↓reduceIte]
  rw [hf1]
  omega

/-- Paper Theorem 2 (Uniform odd-digit product drift for even bases):
    under uniform weights over one positive representative `x_j ≡ 2j+1 (mod b)`
    per odd residue class modulo `b`, every even base `b = 4k ≥ 8` satisfies
    `oddProd (2*k) > 2^(2*k)` and `∏_{j < 2k} f_{4k}^2(x_j) > ∏_{j < 2k} x_j`
    (each odd step followed by its forced single halving); every even base
    `b = 4k+2 ≥ 14` satisfies `oddProd (2*k+1) > 4^(2*k+1)` and
    `∏_{j < 2k+1} f_{4k+2}(x_j) > 4^(2*k+1) * ∏ x_j` (exceeding the uniform
    two-halving factor `4` per odd digit). This is a uniform-weight step model
    bound, not an orbit divergence theorem. -/
public theorem even_base_uniform_drift_positive (k : Nat) :
    (k ≥ 2 →
      oddProd (2 * k) > 2 ^ (2 * k) ∧
      ∀ x : Nat → Nat, (∀ j, j < 2 * k → x j ≥ 1 ∧ x j % (4 * k) = 2 * j + 1) →
        prodRange (2 * k) (fun j => fBaseIter (4 * k) 2 (x j)) > prodRange (2 * k) x) ∧
    (k ≥ 3 →
      oddProd (2 * k + 1) > 4 ^ (2 * k + 1) ∧
      ∀ x : Nat → Nat, (∀ j, j < 2 * k + 1 → x j ≥ 1 ∧ x j % (4 * k + 2) = 2 * j + 1) →
        prodRange (2 * k + 1) (fun j => fBase (4 * k + 2) (x j)) >
          4 ^ (2 * k + 1) * prodRange (2 * k + 1) x) := by
  constructor
  · intro hk
    have hprod := oddProd_even_gt_pow2 k hk
    refine ⟨hprod, ?_⟩
    intro x hx
    have hpx : prodRange (2 * k) x ≥ 1 :=
      prodRange_pos (2 * k) x (fun j hj => (hx j hj).1)
    have hge : prodRange (2 * k) (fun j => (2 * j + 1) * x j) ≤
        prodRange (2 * k) (fun j => 2 * fBaseIter (4 * k) 2 (x j)) :=
      prodRange_le_of_le (2 * k) _ _ (fun j hj => even_base_mod4_double_step_ge k j (x j) (hx j hj).2)
    rw [prodRange_mul, prodRange_odd, prodRange_const_mul] at hge
    have hgt : 2 ^ (2 * k) * prodRange (2 * k) x < oddProd (2 * k) * prodRange (2 * k) x :=
      Nat.mul_lt_mul_of_pos_right hprod hpx
    have hmul_lt : 2 ^ (2 * k) * prodRange (2 * k) x <
        2 ^ (2 * k) * prodRange (2 * k) (fun j => fBaseIter (4 * k) 2 (x j)) :=
      Nat.lt_of_lt_of_le hgt hge
    rcases Nat.lt_or_ge (prodRange (2 * k) x)
        (prodRange (2 * k) (fun j => fBaseIter (4 * k) 2 (x j))) with hlt | hge'
    · exact hlt
    · exfalso
      have hle := Nat.mul_le_mul_left (2 ^ (2 * k)) hge'
      omega
  · intro hk
    have hprod := oddProd_odd_gt_pow4 k hk
    refine ⟨hprod, ?_⟩
    intro x hx
    have hpx : prodRange (2 * k + 1) x ≥ 1 :=
      prodRange_pos (2 * k + 1) x (fun j hj => (hx j hj).1)
    have hge : prodRange (2 * k + 1) (fun j => (2 * j + 1) * x j) ≤
        prodRange (2 * k + 1) (fun j => fBase (4 * k + 2) (x j)) :=
      prodRange_le_of_le (2 * k + 1) _ _ (fun j hj => even_base_mod2_odd_step_ge k j (x j) (hx j hj).2)
    rw [prodRange_mul, prodRange_odd] at hge
    have hgt : 4 ^ (2 * k + 1) * prodRange (2 * k + 1) x <
        oddProd (2 * k + 1) * prodRange (2 * k + 1) x :=
      Nat.mul_lt_mul_of_pos_right hprod hpx
    exact Nat.lt_of_lt_of_le hgt hge

end OuroborosCollatz
