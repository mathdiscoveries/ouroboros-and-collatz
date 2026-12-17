/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosCollatz.Defs
public import OuroborosCollatz.Act1Family

/-!
# Act II: Competing Basins, Mod-15 Invariance, and Two-Chart Skeleton (`Act2Basins`)

Pure-kernel, zero-Mathlib Lean 4.35.0 proofs for Act II:

1. `loops_close_exact`: exact closure of both Base-4 loops (`1 <-> 2`,
   `3 -> 10 -> 5 -> 6 -> 3`) and both Base-10 loops (`1 <-> 2`,
   `5 -> 26 -> 13 -> 40 -> 20 -> 10 -> 5`).
2. `base10_infinite_odd_in_B1`: for every `k ≥ 1`, the odd integer
   `2^(4k+1) - 1` reaches `1` under `f_10` in `4k + 2` steps (directly
   contrasting `base4_no_odd_gt1_reaches_one`).
3. `bipartite_entry_le3`: every `n ≥ 1` enters `C_1 ⊔ 5ℤ` (`n % 5 ∈ {0, 1}`)
   within `≤ 3` steps of `T_10`.
4. `T10_active_invariant` & `active_never_reaches_one`: active mod-15 classes
   `G` are strictly forward-invariant under `T_10`, so no active start ever
   reaches `1`.
5. `digit9_landing_and_exit_door_195` & `unique_minimal_exit_door_195`: every `n ≡ 9 (mod 10)` maps under
   `T_10` to `5(9k + 9) - 4` (`9 ∣ w`), and `195 ∈ 5ℤ` reaches `1` in `10`
   shortcut steps (`T10^10(195) = 1`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace OuroborosCollatz

/-- Act II companion result: Exact closure of the two Base-4 loops and two Base-10 loops. -/
public theorem loops_close_exact :
    fBaseIter 4 2 1 = 1 ∧
    fBaseIter 4 4 3 = 3 ∧
    fBaseIter 10 2 1 = 1 ∧
    fBaseIter 10 6 5 = 5 ∧
    T10Iter 1 1 = 1 ∧
    T10Iter 4 5 = 5 := by
  decide

/-- Helper: `2^(4k+1) % 10 = 2` for every `k ≥ 0`. -/
private theorem pow2_4k1_mod10 (k : Nat) : (2 ^ (4 * k + 1)) % 10 = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (4 * (k + 1) + 1) = 16 * 2 ^ (4 * k + 1) := by
      have heq : 4 * (k + 1) + 1 = (4 * k + 1) + 4 := by omega
      rw [heq, Nat.pow_add]
      have h16 : 2 ^ 4 = 16 := rfl
      rw [h16, Nat.mul_comm]
    rw [hpow, Nat.mul_mod, ih]

/-- Helper: `fBaseIter 10 m (2^m) = 1` for all `m`. -/
private theorem f10_pow2_to_one (m : Nat) : fBaseIter 10 m (2 ^ m) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show fBaseIter 10 m (fBase 10 (2 ^ (m + 1))) = 1
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hev : (2 ^ (m + 1)) % 2 = 0 := by rw [hpow]; omega
    have hf : fBase 10 (2 ^ (m + 1)) = 2 ^ m := by
      unfold fBase
      simp only [hev, ↓reduceIte]
      rw [hpow]
      omega
    rw [hf]
    exact ih

/-- Paper Theorem 3 (Infinite odd `1`-basin family in Base 10): for every `k ≥ 1`,
    the odd integer `n = 2^(4k+1) - 1 > 1` satisfies `f_10^(4k+2)(n) = 1`,
    contrasting Base 4 (`base4_no_odd_gt1_reaches_one`). -/
public theorem base10_infinite_odd_in_B1 (k : Nat) (hk : k ≥ 1) :
    (2 ^ (4 * k + 1) - 1) % 2 = 1 ∧
    2 ^ (4 * k + 1) - 1 > 1 ∧
    fBaseIter 10 (4 * k + 2) (2 ^ (4 * k + 1) - 1) = 1 := by
  have hge : 2 ^ (4 * k + 1) ≥ 32 := by
    have h5 : 4 * k + 1 ≥ 5 := by omega
    calc 2 ^ (4 * k + 1) ≥ 2 ^ 5 := Nat.pow_le_pow_right (by omega) h5
      _ = 32 := rfl
  have hm10 : (2 ^ (4 * k + 1)) % 10 = 2 := pow2_4k1_mod10 k
  have hmod10 : (2 ^ (4 * k + 1) - 1) % 10 = 1 := by omega
  have hodd : (2 ^ (4 * k + 1) - 1) % 2 = 1 := by omega
  refine ⟨hodd, by omega, ?_⟩
  have hstep1 : fBase 10 (2 ^ (4 * k + 1) - 1) = 2 ^ (4 * k + 1) := by
    unfold fBase
    have hne : (2 ^ (4 * k + 1) - 1) % 2 ≠ 0 := by omega
    simp only [hne, hmod10, ↓reduceIte]
    omega
  show fBaseIter 10 (4 * k + 1) (fBase 10 (2 ^ (4 * k + 1) - 1)) = 1
  rw [hstep1]
  exact f10_pow2_to_one (4 * k + 1)

/-- `T10 x % 15` depends only on `x % 30`. -/
public theorem T10_mod15_eq_mod30 (x : Nat) : T10 x % 15 = T10 (x % 30) % 15 := by
  unfold T10
  have h2 : x % 2 = (x % 30) % 2 := by omega
  have h10 : x % 10 = (x % 30) % 10 := by omega
  by_cases hev : x % 2 = 0
  · have hev' : (x % 30) % 2 = 0 := by omega
    simp [hev, hev']; omega
  · have hev' : (x % 30) % 2 ≠ 0 := by omega
    simp only [hev, hev', ↓reduceIte]
    have hq : x = 30 * (x / 30) + x % 30 := (Nat.div_add_mod x 30).symm
    have hmul : (x % 10) * x + 1 =
        30 * ((x % 10) * (x / 30)) + ((x % 10) * (x % 30) + 1) := by
      calc (x % 10) * x + 1
          = (x % 10) * (30 * (x / 30) + x % 30) + 1 := by rw [← hq]
        _ = (x % 10) * (30 * (x / 30)) + (x % 10) * (x % 30) + 1 := by rw [Nat.mul_add]
        _ = 30 * ((x % 10) * (x / 30)) + ((x % 10) * (x % 30) + 1) := by
            rw [Nat.mul_left_comm, Nat.add_assoc]
    rw [hmul, h10]; omega

private theorem T10_active_mod30 :
    ∀ r : Fin 30, isActiveMod15 r.val = true → isActiveMod15 (T10 r.val) = true := by
  decide

/-- Act II companion result (Mod-15 active invariance): `G = {3,5,6,7,9,10,11,12,13,14} mod 15`
    is strictly forward-invariant under `T_10`. -/
public theorem T10_active_invariant (x : Nat) (h : isActiveMod15 x = true) :
    isActiveMod15 (T10 x) = true := by
  have hr : isActiveMod15 (x % 30) = true := by
    unfold isActiveMod15 at h ⊢
    have hmod : (x % 30) % 15 = x % 15 := by omega
    rw [hmod]; exact h
  have hstep := T10_active_mod30 ⟨x % 30, Nat.mod_lt x (by decide)⟩ hr
  unfold isActiveMod15 at hstep ⊢
  rw [T10_mod15_eq_mod30 x]
  exact hstep

/-- Iterated mod-15 active invariance. -/
public theorem T10Iter_active_invariant (k x : Nat) (h : isActiveMod15 x = true) :
    isActiveMod15 (T10Iter k x) = true := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih => exact ih (T10 x) (T10_active_invariant x h)

/-- Act II companion result (Target-1 control): no active start ever reaches `1` under `T_10`. -/
public theorem active_never_reaches_one (k x : Nat) (h : T10Iter k x = 1) :
    isActiveMod15 x = false := by
  cases hx : isActiveMod15 x with
  | false => rfl
  | true =>
    have h1 := T10Iter_active_invariant k x hx
    rw [h] at h1
    exact absurd h1 (by decide)

/-- Helper: `T10 x % m = T10 (x % (2*m)) % m` for `m ∈ {5, 10, 20}`. -/
private theorem T10_mod_5k (k x : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 4) :
    T10 x % (5 * k) = T10 (x % (10 * k)) % (5 * k) := by
  have h10 : ∀ m : Nat, (m = 5 ∨ m = 10 ∨ m = 20) → T10 x % m = T10 (x % (2 * m)) % m := by
    intro m hm
    rcases hm with rfl | rfl | rfl
    · change T10 x % 5 = T10 (x % 10) % 5
      unfold T10
      have h2 : x % 2 = (x % 10) % 2 := by omega
      have hd : x % 10 = (x % 10) % 10 := by omega
      by_cases hev : x % 2 = 0
      · have hev' : (x % 10) % 2 = 0 := by omega
        simp only [hev, hev', ↓reduceIte]; omega
      · have hev' : (x % 10) % 2 ≠ 0 := by omega
        simp only [hev, hev', ↓reduceIte]
        have hq : x = 10 * (x / 10) + x % 10 := (Nat.div_add_mod x 10).symm
        have hmul : (x % 10) * x + 1 =
            10 * ((x % 10) * (x / 10)) + ((x % 10) * (x % 10) + 1) := by
          calc (x % 10) * x + 1
              = (x % 10) * (10 * (x / 10) + x % 10) + 1 := by rw [← hq]
            _ = (x % 10) * (10 * (x / 10)) + (x % 10) * (x % 10) + 1 := by rw [Nat.mul_add]
            _ = 10 * ((x % 10) * (x / 10)) + ((x % 10) * (x % 10) + 1) := by
                rw [Nat.mul_left_comm, Nat.add_assoc]
        rw [hmul, ← hd]; omega
    · change T10 x % 10 = T10 (x % 20) % 10
      unfold T10
      have h2 : x % 2 = (x % 20) % 2 := by omega
      have hd : x % 10 = (x % 20) % 10 := by omega
      by_cases hev : x % 2 = 0
      · have hev' : (x % 20) % 2 = 0 := by omega
        simp only [hev, hev', ↓reduceIte]; omega
      · have hev' : (x % 20) % 2 ≠ 0 := by omega
        simp only [hev, hev', ↓reduceIte]
        have hq : x = 20 * (x / 20) + x % 20 := (Nat.div_add_mod x 20).symm
        have hmul : (x % 10) * x + 1 =
            20 * ((x % 10) * (x / 20)) + ((x % 10) * (x % 20) + 1) := by
          calc (x % 10) * x + 1
              = (x % 10) * (20 * (x / 20) + x % 20) + 1 := by rw [← hq]
            _ = (x % 10) * (20 * (x / 20)) + (x % 10) * (x % 20) + 1 := by rw [Nat.mul_add]
            _ = 20 * ((x % 10) * (x / 20)) + ((x % 10) * (x % 20) + 1) := by
                rw [Nat.mul_left_comm, Nat.add_assoc]
        rw [hmul, hd]; omega
    · change T10 x % 20 = T10 (x % 40) % 20
      unfold T10
      have h2 : x % 2 = (x % 40) % 2 := by omega
      have hd : x % 10 = (x % 40) % 10 := by omega
      by_cases hev : x % 2 = 0
      · have hev' : (x % 40) % 2 = 0 := by omega
        simp only [hev, hev', ↓reduceIte]; omega
      · have hev' : (x % 40) % 2 ≠ 0 := by omega
        simp only [hev, hev', ↓reduceIte]
        have hq : x = 40 * (x / 40) + x % 40 := (Nat.div_add_mod x 40).symm
        have hmul : (x % 10) * x + 1 =
            40 * ((x % 10) * (x / 40)) + ((x % 10) * (x % 40) + 1) := by
          calc (x % 10) * x + 1
              = (x % 10) * (40 * (x / 40) + x % 40) + 1 := by rw [← hq]
            _ = (x % 10) * (40 * (x / 40)) + (x % 10) * (x % 40) + 1 := by rw [Nat.mul_add]
            _ = 40 * ((x % 10) * (x / 40)) + ((x % 10) * (x % 40) + 1) := by
                rw [Nat.mul_left_comm, Nat.add_assoc]
        rw [hmul, hd]; omega
  rcases hk with rfl | rfl | rfl
  · exact h10 5 (Or.inl rfl)
  · exact h10 10 (Or.inr (Or.inl rfl))
  · exact h10 20 (Or.inr (Or.inr rfl))

private theorem bipartite_entry_mod40 :
    ∀ r : Fin 40,
      inBipartiteSkeleton r.val = true ∨
      inBipartiteSkeleton (T10 r.val) = true ∨
      inBipartiteSkeleton (T10 (T10 r.val)) = true ∨
      inBipartiteSkeleton (T10 (T10 (T10 r.val))) = true := by
  decide

/-- Act II companion result (Two-chart bipartite entry in `≤ 3` steps): every natural number
    hits `C_1 ⊔ 5ℤ` (`n % 5 ∈ {0, 1}`) within at most `3` steps of `T_10`. -/
public theorem bipartite_entry_le3 (x : Nat) :
    ∃ k : Nat, k ≤ 3 ∧ inBipartiteSkeleton (T10Iter k x) = true := by
  have h1 : T10 x % 20 = T10 (x % 40) % 20 := T10_mod_5k 4 x (Or.inr (Or.inr rfl))
  have h2 : T10 (T10 x) % 10 = T10 (T10 (x % 40)) % 10 := by
    calc T10 (T10 x) % 10
        = T10 (T10 x % 20) % 10 := T10_mod_5k 2 (T10 x) (Or.inr (Or.inl rfl))
      _ = T10 (T10 (x % 40) % 20) % 10 := by rw [h1]
      _ = T10 (T10 (x % 40)) % 10 := (T10_mod_5k 2 (T10 (x % 40)) (Or.inr (Or.inl rfl))).symm
  have h3 : T10 (T10 (T10 x)) % 5 = T10 (T10 (T10 (x % 40))) % 5 := by
    calc T10 (T10 (T10 x)) % 5
        = T10 (T10 (T10 x) % 10) % 5 := T10_mod_5k 1 (T10 (T10 x)) (Or.inl rfl)
      _ = T10 (T10 (T10 (x % 40)) % 10) % 5 := by rw [h2]
      _ = T10 (T10 (T10 (x % 40))) % 5 := (T10_mod_5k 1 (T10 (T10 (x % 40))) (Or.inl rfl)).symm
  have h0m : x % 5 = (x % 40) % 5 := by omega
  have h1m : T10 x % 5 = T10 (x % 40) % 5 := by omega
  have h2m : T10 (T10 x) % 5 = T10 (T10 (x % 40)) % 5 := by omega
  rcases bipartite_entry_mod40 ⟨x % 40, Nat.mod_lt x (by decide)⟩ with c0 | c1 | c2 | c3
  · refine ⟨0, by decide, ?_⟩; show inBipartiteSkeleton x = true
    unfold inBipartiteSkeleton at c0 ⊢; rw [h0m]; exact c0
  · refine ⟨1, by decide, ?_⟩; show inBipartiteSkeleton (T10 x) = true
    unfold inBipartiteSkeleton at c1 ⊢; rw [h1m]; exact c1
  · refine ⟨2, by decide, ?_⟩; show inBipartiteSkeleton (T10 (T10 x)) = true
    unfold inBipartiteSkeleton at c2 ⊢; rw [h2m]; exact c2
  · refine ⟨3, by decide, ?_⟩; show inBipartiteSkeleton (T10 (T10 (T10 x))) = true
    unfold inBipartiteSkeleton at c3 ⊢; rw [h3]; exact c3

/-- Act II companion result (Digit-9 landing law and exit door `195`): every `n = 10k + 9`
    lands on `5 * (9k + 9) - 4` (divisible by `9` in `C_1`-coordinate `w`), and
    `195 = 5 * 39` exits `5ℤ` to `1` in `10` shortcut steps. -/
public theorem digit9_landing_and_exit_door_195 (k : Nat) :
    T10 (10 * k + 9) = 5 * (9 * (k + 1)) - 4 ∧
    195 % 5 = 0 ∧
    T10Iter 10 195 = 1 := by
  refine ⟨?_, by decide, by decide⟩
  unfold T10
  have hodd : (10 * k + 9) % 2 ≠ 0 := by omega
  have hm10 : (10 * k + 9) % 10 = 9 := by omega
  simp only [hodd, hm10, ↓reduceIte]
  omega

private theorem chartReturnF_preserves_not_one_mod3 {w w' : Nat}
    (hmod : w % 3 ≠ 1) (hF : chartReturnF w = some w') :
    w' % 3 ≠ 1 := by
  unfold chartReturnF at hF
  by_cases h1 : w % 2 = 1
  · simp only [h1, ↓reduceIte, Option.some.injEq] at hF; omega
  · by_cases h2 : w % 8 = 0
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hF; omega
    · by_cases h3 : w % 16 = 4
      · simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at hF; omega
      · simp only [h1, h2, h3, ↓reduceIte] at hF
        simp at hF

/-- Act II companion result (Mod-3 Sterility on `C_1`): if `w % 3 ≠ 1` (in particular, after any
    digit-9 step `w ≡ 0 mod 9`), no iterate of `chartReturnF` can ever reach `1` inside `C_1`. -/
public theorem chartReturnF_mod3_sterile (k w : Nat) (hmod : w % 3 ≠ 1) :
    chartReturnFIter k w ≠ some 1 := by
  induction k generalizing w with
  | zero =>
    simp only [chartReturnFIter, ne_eq, Option.some.injEq]
    omega
  | succ k ih =>
    simp only [chartReturnFIter]
    cases hF : chartReturnF w with
    | none => simp
    | some w' => exact ih w' (chartReturnF_preserves_not_one_mod3 hmod hF)

private theorem inW1_pos_and_mod3 {w : Nat} (hw : InW1 w) : 1 ≤ w ∧ w % 3 = 1 := by
  induction hw with
  | one => exact ⟨Nat.le_refl 1, rfl⟩
  | oddLift _ ih => exact ⟨by omega, by omega⟩
  | evenLift _ ih => exact ⟨by omega, by omega⟩

private theorem inW1_reaches_one {w : Nat} (hw : InW1 w) :
    ∃ k : Nat, chartReturnFIter k w = some 1 := by
  induction hw with
  | one => exact ⟨0, rfl⟩
  | @oddLift u hu ih =>
    have hpos := (inW1_pos_and_mod3 hu).1
    rcases ih with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    simp only [chartReturnFIter]
    have hF : chartReturnF (2 * u - 1) = some u := by
      unfold chartReturnF
      have hodd : (2 * u - 1) % 2 = 1 := by omega
      simp only [hodd, ↓reduceIte, Option.some.injEq]
      omega
    rw [hF]; exact hk
  | @evenLift u hu ih =>
    have hpos := (inW1_pos_and_mod3 hu).1
    rcases ih with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    simp only [chartReturnFIter]
    have hF : chartReturnF (16 * u - 12) = some u := by
      unfold chartReturnF
      have h1 : (16 * u - 12) % 2 ≠ 1 := by omega
      have h2 : (16 * u - 12) % 8 ≠ 0 := by omega
      have h3 : (16 * u - 12) % 16 = 4 := by omega
      simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq]
      omega
    rw [hF]; exact hk

private theorem reaches_one_imp_inW1 (k : Nat) {w : Nat} (hw : 1 ≤ w)
    (hreach : chartReturnFIter k w = some 1) : InW1 w := by
  induction k generalizing w with
  | zero =>
    simp only [chartReturnFIter, Option.some.injEq] at hreach
    subst hreach
    exact InW1.one
  | succ k ih =>
    simp only [chartReturnFIter] at hreach
    cases hF : chartReturnF w with
    | none => rw [hF] at hreach; simp at hreach
    | some w' =>
      rw [hF] at hreach
      unfold chartReturnF at hF
      by_cases h1 : w % 2 = 1
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hF
        have hw' : 1 ≤ w' := by omega
        have hu := ih hw' hreach
        have heq : w = 2 * w' - 1 := by omega
        rw [heq]; exact InW1.oddLift hu
      · by_cases h2 : w % 8 = 0
        · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hF
          exfalso
          exact chartReturnF_mod3_sterile k w' (by omega) hreach
        · by_cases h3 : w % 16 = 4
          · simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at hF
            have hw' : 1 ≤ w' := by omega
            have hu := ih hw' hreach
            have heq : w = 16 * w' - 12 := by omega
            rw [heq]; exact InW1.evenLift hu
          · simp only [h1, h2, h3, ↓reduceIte] at hF
            simp at hF

/-- Act II companion result: `chartReturnF` is the partial `C_1` first-return map of `T_10`
    with respect to the bipartite skeleton `C_1 ⊔ 5ℤ`: for every `w ≥ 1`, starting at
    `5 * w - 4 ∈ C_1`, if `chartReturnF w = some w'` then `T10Iter k (5 * w - 4) = 5 * w' - 4`
    for an exact first-return time `1 ≤ k ≤ 4` (with all intermediate iterates strictly outside
    `C_1 ⊔ 5ℤ`), and if `chartReturnF w = none` then `T10Iter k (5 * w - 4) % 5 = 0` at the
    exact first hitting time `1 ≤ k ≤ 4` of `5ℤ` (leaving the landing multiple of `5`
    unspecified). -/
public theorem chartReturnF_is_T10_first_return (w : Nat) (hw : 1 ≤ w) :
    match chartReturnF w with
    | some w' =>
        ∃ k : Nat, 1 ≤ k ∧ k ≤ 4 ∧
          (∀ j : Nat, 1 ≤ j → j < k → inBipartiteSkeleton (T10Iter j (5 * w - 4)) = false) ∧
          T10Iter k (5 * w - 4) = 5 * w' - 4
    | none =>
        ∃ k : Nat, 1 ≤ k ∧ k ≤ 4 ∧
          (∀ j : Nat, 1 ≤ j → j < k → inBipartiteSkeleton (T10Iter j (5 * w - 4)) = false) ∧
          T10Iter k (5 * w - 4) % 5 = 0 := by
  unfold chartReturnF
  by_cases h1 : w % 2 = 1
  · simp only [h1, ↓reduceIte]
    refine ⟨1, by decide, by decide, ?_, ?_⟩
    · intro j hj1 hj2; omega
    · simp only [T10Iter, T10]
      have hodd : (5 * w - 4) % 2 ≠ 0 := by omega
      have hd : (5 * w - 4) % 10 = 1 := by omega
      simp only [hodd, hd, ↓reduceIte]
      omega
  · by_cases h2 : w % 8 = 0
    · simp only [h1, h2, ↓reduceIte]
      have hs1 : T10 (5 * w - 4) = (5 * w - 4) / 2 := by
        unfold T10; have hev : (5 * w - 4) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte]
      have hs2 : T10 ((5 * w - 4) / 2) = (5 * w - 4) / 4 := by
        unfold T10; have hev : ((5 * w - 4) / 2) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte]; omega
      have hs3 : T10 ((5 * w - 4) / 4) = 5 * (9 * w / 8) - 4 := by
        unfold T10
        have hodd : ((5 * w - 4) / 4) % 2 ≠ 0 := by omega
        have hd : ((5 * w - 4) / 4) % 10 = 9 := by omega
        simp only [hodd, hd, ↓reduceIte]; omega
      refine ⟨3, by decide, by decide, ?_, ?_⟩
      · intro j hj1 hj2
        have hcases : j = 1 ∨ j = 2 := by omega
        rcases hcases with rfl | rfl
        · simp only [T10Iter, hs1, inBipartiteSkeleton, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; constructor <;> omega
        · simp only [T10Iter, hs1, hs2, inBipartiteSkeleton, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; constructor <;> omega
      · simp only [T10Iter, hs1, hs2, hs3]
    · by_cases h3 : w % 16 = 4
      · simp only [h1, h2, h3, ↓reduceIte]
        have hs1 : T10 (5 * w - 4) = (5 * w - 4) / 2 := by
          unfold T10; have hev : (5 * w - 4) % 2 = 0 := by omega
          simp only [hev, ↓reduceIte]
        have hs2 : T10 ((5 * w - 4) / 2) = (5 * w - 4) / 4 := by
          unfold T10; have hev : ((5 * w - 4) / 2) % 2 = 0 := by omega
          simp only [hev, ↓reduceIte]; omega
        have hs3 : T10 ((5 * w - 4) / 4) = (5 * w - 4) / 8 := by
          unfold T10; have hev : ((5 * w - 4) / 4) % 2 = 0 := by omega
          simp only [hev, ↓reduceIte]; omega
        have hs4 : T10 ((5 * w - 4) / 8) = 5 * ((w + 12) / 16) - 4 := by
          unfold T10; have hev : ((5 * w - 4) / 8) % 2 = 0 := by omega
          simp only [hev, ↓reduceIte]; omega
        refine ⟨4, by decide, by decide, ?_, ?_⟩
        · intro j hj1 hj2
          have hcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases hcases with rfl | rfl | rfl
          · simp only [T10Iter, hs1, inBipartiteSkeleton, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; constructor <;> omega
          · simp only [T10Iter, hs1, hs2, inBipartiteSkeleton, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; constructor <;> omega
          · simp only [T10Iter, hs1, hs2, hs3, inBipartiteSkeleton, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; constructor <;> omega
        · simp only [T10Iter, hs1, hs2, hs3, hs4]
      · simp only [h1, h2, h3, ↓reduceIte]
        by_cases h4 : w % 4 = 2
        · have hs1 : T10 (5 * w - 4) = (5 * w - 4) / 2 := by
            unfold T10; have hev : (5 * w - 4) % 2 = 0 := by omega
            simp only [hev, ↓reduceIte]
          have hs2 : T10 ((5 * w - 4) / 2) % 5 = 0 := by
            unfold T10
            have hodd : ((5 * w - 4) / 2) % 2 ≠ 0 := by omega
            have hd : ((5 * w - 4) / 2) % 10 = 3 := by omega
            simp only [hodd, hd, ↓reduceIte]; omega
          refine ⟨2, by decide, by decide, ?_, ?_⟩
          · intro j hj1 hj2
            have hj : j = 1 := by omega
            subst hj
            simp only [T10Iter, hs1, inBipartiteSkeleton, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; constructor <;> omega
          · simp only [T10Iter, hs1]; exact hs2
        · have h12 : w % 16 = 12 := by omega
          have hs1 : T10 (5 * w - 4) = (5 * w - 4) / 2 := by
            unfold T10; have hev : (5 * w - 4) % 2 = 0 := by omega
            simp only [hev, ↓reduceIte]
          have hs2 : T10 ((5 * w - 4) / 2) = (5 * w - 4) / 4 := by
            unfold T10; have hev : ((5 * w - 4) / 2) % 2 = 0 := by omega
            simp only [hev, ↓reduceIte]; omega
          have hs3 : T10 ((5 * w - 4) / 4) = (5 * w - 4) / 8 := by
            unfold T10; have hev : ((5 * w - 4) / 4) % 2 = 0 := by omega
            simp only [hev, ↓reduceIte]; omega
          have hs4 : T10 ((5 * w - 4) / 8) % 5 = 0 := by
            unfold T10
            have hodd : ((5 * w - 4) / 8) % 2 ≠ 0 := by omega
            have hd : ((5 * w - 4) / 8) % 10 = 7 := by omega
            simp only [hodd, hd, ↓reduceIte]; omega
          refine ⟨4, by decide, by decide, ?_, ?_⟩
          · intro j hj1 hj2
            have hcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
            rcases hcases with rfl | rfl | rfl
            · simp only [T10Iter, hs1, inBipartiteSkeleton, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; constructor <;> omega
            · simp only [T10Iter, hs1, hs2, inBipartiteSkeleton, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; constructor <;> omega
            · simp only [T10Iter, hs1, hs2, hs3, inBipartiteSkeleton, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; constructor <;> omega
          · simp only [T10Iter, hs1, hs2, hs3]; exact hs4

/-- Act II companion result: `W_1` is the exact set of `C_1`-coordinates `w ≥ 1` reaching `1`
    under the avoid-five first-return map `chartReturnF`. -/
public theorem inW1_iff_reaches_one (w : Nat) (hw : 1 ≤ w) :
    InW1 w ↔ ∃ k : Nat, chartReturnFIter k w = some 1 :=
  ⟨inW1_reaches_one, fun ⟨k, hk⟩ => reaches_one_imp_inW1 k hw hk⟩

/-- Paper Theorem 5 (Unique Minimal Last-Five Exit Door `195`):
    `13 ∈ W_1`, `m = 39` (`5m = 195`) exits to `w = 13` and reaches `1` in `10` shortcut steps,
    every `w ∈ W_1` with `w ≡ 3 (mod 5)` satisfies `w ≥ 13`, and every `m ≡ 7 (mod 16)` whose
    exit `(5m + 13) / 16` lies in `W_1` satisfies `m ≥ 39` (`5m ≥ 195`). -/
public theorem unique_minimal_exit_door_195 :
    InW1 13 ∧
    (39 % 16 = 7 ∧ (5 * 39 + 13) / 16 = 13 ∧ 5 * 39 = 195) ∧
    (T10Iter 4 195 = 61 ∧ T10Iter 10 195 = 1) ∧
    (∀ w : Nat, InW1 w → w % 5 = 3 → 13 ≤ w) ∧
    (∀ m : Nat, m % 16 = 7 → InW1 ((5 * m + 13) / 16) → 39 ≤ m ∧ 195 ≤ 5 * m) := by
  have h13 : InW1 13 := by
    have h4 : InW1 4 := by
      have := InW1.evenLift InW1.one
      exact this
    have h7 : InW1 7 := by
      have := InW1.oddLift h4
      exact this
    exact InW1.oddLift h7
  have h195 : T10Iter 4 195 = 61 ∧ T10Iter 10 195 = 1 := by decide
  have hw_min : ∀ w : Nat, InW1 w → w % 5 = 3 → 13 ≤ w := by
    intro w hw h5
    have h3 := (inW1_pos_and_mod3 hw).2
    omega
  refine ⟨h13, by decide, h195, hw_min, ?_⟩
  intro m hm16 hw
  have h5 : ((5 * m + 13) / 16) % 5 = 3 := by omega
  have hge := hw_min _ hw h5
  exact ⟨by omega, by omega⟩

private theorem fBase10_odd_even (n : Nat) (h : n % 2 = 1) :
    fBase 10 n % 2 = 0 := by
  unfold fBase
  have hne : n % 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hd : (n % 10) % 2 = 1 := by omega
  have hmul : ((n % 10) * n) % 2 = 1 := by
    rw [Nat.mul_mod, hd, h]
  omega

private theorem fBase_even (b m : Nat) (h : m % 2 = 0) : fBase b m = m / 2 := by
  unfold fBase; simp only [h, ↓reduceIte]

private theorem fBase10_two_eq_T10 (n : Nat) (h : n % 2 = 1) :
    fBase 10 (fBase 10 n) = T10 n := by
  have hev : fBase 10 n % 2 = 0 := fBase10_odd_even n h
  have hne : n % 2 ≠ 0 := by omega
  have h1 : fBase 10 n = (n % 10) * n + 1 := by
    unfold fBase; simp only [hne, ↓reduceIte]
  rw [fBase_even 10 (fBase 10 n) hev, h1]
  unfold T10; simp only [hne, ↓reduceIte]

private theorem T10Iter_to_fBaseIter10 :
    ∀ k n : Nat, ∃ m : Nat, fBaseIter 10 m n = T10Iter k n
  | 0, n => ⟨0, rfl⟩
  | k + 1, n => by
      rcases T10Iter_to_fBaseIter10 k (T10 n) with ⟨m, hm⟩
      cases Nat.mod_two_eq_zero_or_one n with
      | inl hev =>
          refine ⟨m + 1, ?_⟩
          show fBaseIter 10 m (fBase 10 n) = T10Iter k (T10 n)
          have h1 : fBase 10 n = T10 n := by unfold fBase T10; simp only [hev, ↓reduceIte]
          rw [h1]; exact hm
      | inr hodd =>
          refine ⟨m + 2, ?_⟩
          show fBaseIter 10 m (fBase 10 (fBase 10 n)) = T10Iter k (T10 n)
          rw [fBase10_two_eq_T10 n hodd]; exact hm

private theorem fBaseIter10_reaches_1_5_to_T10_le :
    ∀ B m n : Nat, m ≤ B → (fBaseIter 10 m n = 1 ∨ fBaseIter 10 m n = 5) →
      ∃ k : Nat, T10Iter k n = 1 ∨ T10Iter k n = 5
  | 0, m, n, hm, h => by
      have hm0 : m = 0 := by omega
      subst hm0
      exact ⟨0, h⟩
  | B + 1, 0, n, _, h => ⟨0, h⟩
  | B + 1, 1, n, _, h => by
      cases Nat.mod_two_eq_zero_or_one n with
      | inl hev =>
          refine ⟨1, ?_⟩
          have h1 : fBase 10 n = T10 n := by unfold fBase T10; simp only [hev, ↓reduceIte]
          simpa [fBaseIter, T10Iter, h1] using h
      | inr hodd =>
          have hf_ev := fBase10_odd_even n hodd
          simp only [fBaseIter] at h
          have hbot : False := by rcases h with h1 | h5 <;> omega
          exact hbot.elim
  | B + 1, m + 2, n, hm, h => by
      cases Nat.mod_two_eq_zero_or_one n with
      | inl hev =>
          have h1 : fBase 10 n = T10 n := by unfold fBase T10; simp only [hev, ↓reduceIte]
          have h' : fBaseIter 10 (m + 1) (T10 n) = 1 ∨ fBaseIter 10 (m + 1) (T10 n) = 5 := by
            simpa [fBaseIter, h1] using h
          rcases fBaseIter10_reaches_1_5_to_T10_le B (m + 1) (T10 n) (by omega) h' with ⟨k, hk⟩
          exact ⟨k + 1, hk⟩
      | inr hodd =>
          have h2 := fBase10_two_eq_T10 n hodd
          have h' : fBaseIter 10 m (T10 n) = 1 ∨ fBaseIter 10 m (T10 n) = 5 := by
            simpa [fBaseIter, h2] using h
          rcases fBaseIter10_reaches_1_5_to_T10_le B m (T10 n) (by omega) h' with ⟨k, hk⟩
          exact ⟨k + 1, hk⟩

/-- Act II companion result: the raw base-10 Ouroboros conjecture (`f_10` attraction
    to `{1, 5}`) is equivalent to shortcut `T_10` attraction to `{1, 5}`. -/
public theorem ouroboros_conjecture_iff_T10_attracts_1_5 :
    OuroborosConjecture ↔
      ∀ n : Nat, n ≥ 1 → ∃ k : Nat, T10Iter k n = 1 ∨ T10Iter k n = 5 := by
  constructor
  · intro hO n hn
    rcases hO n hn with ⟨m, hm⟩
    exact fBaseIter10_reaches_1_5_to_T10_le m m n (Nat.le_refl m) hm
  · intro hT n hn
    rcases hT n hn with ⟨k, hk⟩
    rcases T10Iter_to_fBaseIter10 k n with ⟨m, hm⟩
    exact ⟨m, by rw [hm]; exact hk⟩

end OuroborosCollatz
