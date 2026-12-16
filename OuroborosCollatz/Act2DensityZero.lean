/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosCollatz.Defs
public import OuroborosCollatz.Act2Basins

/-!
# Act II (Asymptotic Core): Unconditional Natural Density Zero of `ConfinedMod15` and `P(1)`

Pure-kernel, zero-Mathlib, zero-`Classical.choice` Lean 4.35.0 proof that both the
inactive-confined set `ConfinedMod15` and the full predecessor basin `P(1)` of Target `1`
under `T_10` have unconditional natural density `0`:

1. `confinedMod15_iff_oddIteratesIn012`: a positive orbit avoids the active mod-15 basin `G`
   if and only if every odd iterate lies in `{0, 1, 2} mod 15`.
2. `decimal_density_zero_P1_and_confined`: exact mod-`15 * 2^m` lifting recurrence with
   explicit positive super-eigenvector `u = (10, 10, 11, 6, 4)` (`12 * (2A u) ≤ 22 * u`,
   contraction factor `11 / 12 < 1`), yielding unconditional `HasDensityZero ConfinedMod15`
   and `HasDensityZero ReachesOneT10`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace OuroborosCollatz

private theorem T10Iter_add (j k x : Nat) :
    T10Iter (j + k) x = T10Iter k (T10Iter j x) := by
  induction j generalizing x with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ j ih =>
    rw [Nat.succ_add]
    exact ih (T10 x)

private theorem T10_pos (x : Nat) (hx : 0 < x) : 0 < T10 x := by
  unfold T10
  by_cases hev : x % 2 = 0
  · simp only [hev, ↓reduceIte]; omega
  · simp only [hev, ↓reduceIte]
    have hd : x % 10 = 1 ∨ x % 10 = 3 ∨ x % 10 = 5 ∨ x % 10 = 7 ∨ x % 10 = 9 := by omega
    rcases hd with h | h | h | h | h <;> (rw [h]; omega)

private theorem T10Iter_pos (k x : Nat) (hx : 0 < x) : 0 < T10Iter k x := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (T10 x) (T10_pos x hx)

private theorem exists_odd_T10_iterate (y : Nat) (hy : 0 < y) :
    ∃ j : Nat, T10Iter j y % 2 = 1 := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases hodd : y % 2 = 1
    · exact ⟨0, hodd⟩
    · have hev : y % 2 = 0 := by omega
      have hT : T10 y = y / 2 := by unfold T10; simp [hev]
      have hlt : y / 2 < y := Nat.div_lt_self hy (by decide)
      have hpos : 0 < y / 2 := by omega
      rcases ih (y / 2) hlt hpos with ⟨j, hj⟩
      refine ⟨j + 1, ?_⟩
      simp only [T10Iter, hT]
      exact hj

private theorem inactive_mod15_cases :
    ∀ r : Fin 15, isActiveMod15 r.val = false →
      r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 4 ∨ r.val = 8 := by
  decide

private theorem inactive_4_8_mod30 :
    ∀ r : Fin 30, r.val % 2 = 1 → (r.val % 15 = 4 ∨ r.val % 15 = 8) →
      isActiveMod15 (T10 r.val) = true := by
  decide

private theorem inactive_4_8_enter_active (x : Nat) (hodd : x % 2 = 1)
    (h48 : x % 15 = 4 ∨ x % 15 = 8) :
    isActiveMod15 (T10 x) = true := by
  have hodd30 : (x % 30) % 2 = 1 := by omega
  have h48_30 : (x % 30) % 15 = 4 ∨ (x % 30) % 15 = 8 := by omega
  have hstep := inactive_4_8_mod30 ⟨x % 30, Nat.mod_lt x (by decide)⟩ hodd30 h48_30
  unfold isActiveMod15 at hstep ⊢
  rw [T10_mod15_eq_mod30 x]
  exact hstep

/-- Act II companion result (Orbit Confinement Equivalence): a positive orbit avoids the active
    basin `G` under `T_10` if and only if every odd iterate lies in `{0, 1, 2} mod 15`. -/
public theorem confinedMod15_iff_oddIteratesIn012 (x : Nat) (hx : 0 < x) :
    ConfinedMod15 x ↔ OddIteratesIn012 x := by
  constructor
  · intro hconf k hodd
    have hinact : isActiveMod15 (T10Iter k x % 15) = false := by
      have h := hconf k
      unfold isActiveMod15 at h ⊢
      rw [Nat.mod_mod]
      exact h
    have hcases := inactive_mod15_cases ⟨T10Iter k x % 15, Nat.mod_lt _ (by decide)⟩ hinact
    rcases hcases with h0 | h1 | h2 | h4 | h8
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
    · have hact : isActiveMod15 (T10 (T10Iter k x)) = true :=
        inactive_4_8_enter_active (T10Iter k x) hodd (Or.inl h4)
      have hnext : T10Iter (k + 1) x = T10 (T10Iter k x) := by rw [T10Iter_add k 1 x]; rfl
      have hno := hconf (k + 1)
      rw [hnext, hact] at hno
      exact Bool.noConfusion hno
    · have hact : isActiveMod15 (T10 (T10Iter k x)) = true :=
        inactive_4_8_enter_active (T10Iter k x) hodd (Or.inr h8)
      have hnext : T10Iter (k + 1) x = T10 (T10Iter k x) := by rw [T10Iter_add k 1 x]; rfl
      have hno := hconf (k + 1)
      rw [hnext, hact] at hno
      exact Bool.noConfusion hno
  · intro hodd012 k
    cases hact : isActiveMod15 (T10Iter k x) with
    | false => rfl
    | true =>
      have hy_pos : 0 < T10Iter k x := T10Iter_pos k x hx
      rcases exists_odd_T10_iterate (T10Iter k x) hy_pos with ⟨j, hj_odd⟩
      have hadd : T10Iter (k + j) x = T10Iter j (T10Iter k x) := T10Iter_add k j x
      have hj_odd' : T10Iter (k + j) x % 2 = 1 := by rw [hadd]; exact hj_odd
      have hact' : isActiveMod15 (T10Iter (k + j) x) = true := by
        rw [hadd]
        exact T10Iter_active_invariant j (T10Iter k x) hact
      rcases hodd012 (k + j) hj_odd' with h0 | h1 | h2
      · unfold isActiveMod15 at hact'; rw [h0] at hact'; exact Bool.noConfusion hact'
      · unfold isActiveMod15 at hact'; rw [h1] at hact'; exact Bool.noConfusion hact'
      · unfold isActiveMod15 at hact'; rw [h2] at hact'; exact Bool.noConfusion hact'

private def survives : Nat → Nat → Bool
  | 0, y => !isActiveMod15 y
  | m + 1, y => !isActiveMod15 y && survives m (T10 y)

private theorem survives_of_confined (y : Nat) (h : ConfinedMod15 y) :
    ∀ m : Nat, survives m y = true := by
  intro m
  induction m generalizing y with
  | zero =>
    simp only [survives]
    have h0 := h 0
    simp only [T10Iter] at h0
    rw [h0]
    rfl
  | succ m ih =>
    simp only [survives]
    have h0 := h 0
    simp only [T10Iter] at h0
    rw [h0]
    have hnext : ConfinedMod15 (T10 y) := fun k => h (k + 1)
    rw [ih (T10 y) hnext]
    rfl

private theorem survives_succ_right (m : Nat) :
    ∀ y : Nat, survives (m + 1) y = (survives m y && !isActiveMod15 (T10Iter (m + 1) y)) := by
  induction m with
  | zero =>
    intro y
    simp only [survives, T10Iter]
  | succ m ih =>
    intro y
    change (!isActiveMod15 y && survives (m + 1) (T10 y)) =
      ((!isActiveMod15 y && survives m (T10 y)) && !isActiveMod15 (T10Iter (m + 1) (T10 y)))
    rw [ih (T10 y)]
    cases isActiveMod15 y <;> cases survives m (T10 y) <;> cases isActiveMod15 (T10Iter (m + 1) (T10 y)) <;> rfl

private theorem pow2_eq_mul_pred (k : Nat) (hk : 1 ≤ k) :
    2 ^ k = 2 * 2 ^ (k - 1) := by
  cases k with
  | zero => omega
  | succ k' =>
    have hsub : k' + 1 - 1 = k' := by omega
    rw [hsub, Nat.pow_succ, Nat.mul_comm]

private theorem T10_add_15_mul_two_pow (k y q : Nat) (hk : 1 ≤ k) :
    ∃ q' : Nat, q' % 2 = q % 2 ∧ T10 (y + 15 * 2 ^ k * q) = T10 y + 15 * 2 ^ (k - 1) * q' := by
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := pow2_eq_mul_pred k hk
  have hmul2 : 15 * 2 ^ k * q = 2 * (15 * 2 ^ (k - 1) * q) := by rw [h2k]; ac_rfl
  have hmul10 : 15 * 2 ^ k * q = 10 * (3 * 2 ^ (k - 1) * q) := by
    rw [h2k]
    have h30 : (15 : Nat) * 2 = 10 * 3 := by decide
    calc 15 * (2 * 2 ^ (k - 1)) * q
        = (15 * 2) * (2 ^ (k - 1) * q) := by ac_rfl
      _ = (10 * 3) * (2 ^ (k - 1) * q) := by rw [h30]
      _ = 10 * (3 * 2 ^ (k - 1) * q) := by ac_rfl
  by_cases hev : y % 2 = 0
  · refine ⟨q, rfl, ?_⟩
    have hev' : (y + 15 * 2 ^ k * q) % 2 = 0 := by rw [hmul2]; omega
    unfold T10
    simp only [hev, hev', ↓reduceIte]
    rw [hmul2]
    omega
  · refine ⟨(y % 10) * q, ?_, ?_⟩
    · have hdodd : (y % 10) % 2 = 1 := by omega
      rw [Nat.mul_mod, hdodd, Nat.one_mul, Nat.mod_mod]
    · have hodd' : (y + 15 * 2 ^ k * q) % 2 ≠ 0 := by rw [hmul2]; omega
      have hd : (y + 15 * 2 ^ k * q) % 10 = y % 10 := by rw [hmul10]; omega
      unfold T10
      simp only [hev, hodd', hd, ↓reduceIte]
      have hnum :
          (y % 10) * (y + 15 * 2 ^ k * q) + 1 =
            ((y % 10) * y + 1) + 2 * (15 * 2 ^ (k - 1) * ((y % 10) * q)) := by
        rw [Nat.mul_add, hmul2]
        calc (y % 10) * y + (y % 10) * (2 * (15 * 2 ^ (k - 1) * q)) + 1
            = ((y % 10) * y + 1) + (y % 10) * (2 * (15 * 2 ^ (k - 1) * q)) := by omega
          _ = ((y % 10) * y + 1) + 2 * (15 * 2 ^ (k - 1) * ((y % 10) * q)) := by
              congr 1; ac_rfl
      rw [hnum]
      omega

private theorem T10Iter_add_15_mul_two_pow (m : Nat) :
    ∀ y q : Nat, ∃ q' : Nat, q' % 2 = q % 2 ∧
      T10Iter m (y + 15 * 2 ^ m * q) = T10Iter m y + 15 * q' := by
  induction m with
  | zero =>
    intro y q
    exact ⟨q, rfl, by simp [T10Iter]⟩
  | succ m ih =>
    intro y q
    rcases T10_add_15_mul_two_pow (m + 1) y q (by omega) with ⟨q1, hq1, hT⟩
    have hsub : (m + 1) - 1 = m := by omega
    rw [hsub] at hT
    rcases ih (T10 y) q1 with ⟨q', hq', hiter⟩
    exact ⟨q', hq'.trans hq1, by simp only [T10Iter]; rw [hT, hiter]⟩

private theorem survives_period (m : Nat) :
    ∀ y q : Nat, survives m (y + 15 * 2 ^ m * q) = survives m y := by
  induction m with
  | zero =>
    intro y q
    simp only [survives]
    unfold isActiveMod15
    have hm : (y + 15 * 2 ^ 0 * q) % 15 = y % 15 := by omega
    rw [hm]
  | succ m ih =>
    intro y q
    simp only [survives]
    have h15 : 15 * 2 ^ (m + 1) * q = 15 * (2 ^ (m + 1) * q) := by ac_rfl
    have hact : isActiveMod15 (y + 15 * 2 ^ (m + 1) * q) = isActiveMod15 y := by
      unfold isActiveMod15
      rw [h15]
      have hm : (y + 15 * (2 ^ (m + 1) * q)) % 15 = y % 15 := by omega
      rw [hm]
    rcases T10_add_15_mul_two_pow (m + 1) y q (by omega) with ⟨q1, _, hT⟩
    have hsub : (m + 1) - 1 = m := by omega
    rw [hsub] at hT
    rw [hact, hT, ih (T10 y) q1]

private theorem survives_mod (m y : Nat) :
    survives m (y % (15 * 2 ^ m)) = survives m y := by
  have hdiv : y = y % (15 * 2 ^ m) + 15 * 2 ^ m * (y / (15 * 2 ^ m)) := by
    have h := (Nat.div_add_mod y (15 * 2 ^ m)).symm
    omega
  conv => rhs; rw [hdiv]
  exact (survives_period m (y % (15 * 2 ^ m)) (y / (15 * 2 ^ m))).symm

private def uInact (r : Nat) : Nat :=
  match r % 15 with
  | 0 => 10
  | 1 => 10
  | 2 => 11
  | 4 => 6
  | 8 => 4
  | _ => 0

private theorem uInact_of_active :
    ∀ r : Fin 15, isActiveMod15 r.val = true → uInact r.val = 0 := by
  decide

private theorem uInact_ge4_of_inactive :
    ∀ r : Fin 15, isActiveMod15 r.val = false → 4 ≤ uInact r.val := by
  decide

private theorem uInact_pair_mod30 :
    ∀ r : Fin 30, 12 * (uInact (T10 r.val) + uInact (T10 ((r.val + 15) % 30))) ≤ 22 * uInact r.val := by
  decide

private theorem uInact_mod15 (x : Nat) : uInact (x % 15) = uInact x := by
  unfold uInact
  rw [Nat.mod_mod]

private theorem uInact_pair_step (z q' : Nat) (hq' : q' % 2 = 1) :
    12 * (uInact (T10 z) + uInact (T10 (z + 15 * q'))) ≤ 22 * uInact z := by
  have h1 : uInact (T10 z) = uInact (T10 (z % 30)) := by
    rw [← uInact_mod15 (T10 z), T10_mod15_eq_mod30 z, uInact_mod15]
  have hmod30 : (z + 15 * q') % 30 = (z % 30 + 15) % 30 := by omega
  have h2 : uInact (T10 (z + 15 * q')) = uInact (T10 ((z % 30 + 15) % 30)) := by
    rw [← uInact_mod15 (T10 (z + 15 * q')), T10_mod15_eq_mod30 (z + 15 * q'), hmod30, uInact_mod15]
  have h3 : uInact z = uInact (z % 30) := by
    unfold uInact
    have : (z % 30) % 15 = z % 15 := by omega
    rw [this]
  rw [h1, h2, h3]
  exact uInact_pair_mod30 ⟨z % 30, Nat.mod_lt z (by decide)⟩

private def phiWeight (m : Nat) : Nat :=
  (List.range (15 * 2 ^ m)).foldl
    (fun acc y => acc + if survives m y then uInact (T10Iter m y) else 0) 0

private def survCount (m : Nat) : Nat :=
  ((List.range (15 * 2 ^ m)).filter (survives m)).length

private theorem foldl_shift_local {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a), Nat.add_assoc]

private theorem foldl_distrib_local {α : Type} (l : List α) (f g : α → Nat) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
    l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_shift_local t (fun x => f x + g x), foldl_shift_local t f, foldl_shift_local t g, ih]
    omega

private theorem foldl_mul_left_local {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    c * l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + c * f x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_shift_local t f, foldl_shift_local t (fun x => c * f x), Nat.mul_add, ih]

private theorem foldl_mono_local {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    l.foldl (fun acc x => acc + f x) 0 ≤ l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_shift_local t f, foldl_shift_local t g]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem foldl_range_add (a b : Nat) (f : Nat → Nat) :
    (List.range (a + b)).foldl (fun acc y => acc + f y) 0 =
    (List.range a).foldl (fun acc y => acc + f y) 0 +
    (List.range b).foldl (fun acc y => acc + f (y + a)) 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hadd : a + (b + 1) = (a + b) + 1 := by omega
    rw [hadd, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hba : b + a = a + b := Nat.add_comm b a
    rw [hba]
    omega

private theorem phiWeight_step (m : Nat) :
    12 * phiWeight (m + 1) ≤ 22 * phiWeight m := by
  unfold phiWeight
  have h2 : 15 * 2 ^ (m + 1) = 15 * 2 ^ m + 15 * 2 ^ m := by
    rw [Nat.pow_succ]; omega
  rw [h2, foldl_range_add, ← foldl_distrib_local, foldl_mul_left_local, foldl_mul_left_local]
  apply foldl_mono_local
  intro y _
  have hterm1 :
      (if survives (m + 1) y then uInact (T10Iter (m + 1) y) else 0) =
      (if survives m y then uInact (T10 (T10Iter m y)) else 0) := by
    rw [survives_succ_right m y]
    have hnext : T10Iter (m + 1) y = T10 (T10Iter m y) := by rw [T10Iter_add m 1 y]; rfl
    rw [hnext]
    cases survives m y with
    | false => rfl
    | true =>
      cases hact : isActiveMod15 (T10 (T10Iter m y)) with
      | false => rfl
      | true =>
        have hact15 : isActiveMod15 (T10 (T10Iter m y) % 15) = true := by
          unfold isActiveMod15 at hact ⊢; rw [Nat.mod_mod]; exact hact
        have hu0 := uInact_of_active ⟨T10 (T10Iter m y) % 15, Nat.mod_lt _ (by decide)⟩ hact15
        dsimp only at hu0
        rw [uInact_mod15] at hu0
        simp [hu0]
  have hy_shift : y + 15 * 2 ^ m = y + 15 * 2 ^ m * 1 := by simp
  have hsurv_shift : survives m (y + 15 * 2 ^ m) = survives m y := by
    rw [hy_shift]; exact survives_period m y 1
  rcases T10Iter_add_15_mul_two_pow m y 1 with ⟨q', hq'odd, hiter_shift⟩
  rw [← hy_shift] at hiter_shift
  have hterm2 :
      (if survives (m + 1) (y + 15 * 2 ^ m) then uInact (T10Iter (m + 1) (y + 15 * 2 ^ m)) else 0) =
      (if survives m y then uInact (T10 (T10Iter m y + 15 * q')) else 0) := by
    rw [survives_succ_right m (y + 15 * 2 ^ m), hsurv_shift]
    have hnext : T10Iter (m + 1) (y + 15 * 2 ^ m) = T10 (T10Iter m y + 15 * q') := by
      rw [T10Iter_add m 1, hiter_shift]; rfl
    rw [hnext]
    cases survives m y with
    | false => rfl
    | true =>
      cases hact : isActiveMod15 (T10 (T10Iter m y + 15 * q')) with
      | false => rfl
      | true =>
        have hact15 : isActiveMod15 (T10 (T10Iter m y + 15 * q') % 15) = true := by
          unfold isActiveMod15 at hact ⊢; rw [Nat.mod_mod]; exact hact
        have hu0 := uInact_of_active ⟨T10 (T10Iter m y + 15 * q') % 15, Nat.mod_lt _ (by decide)⟩ hact15
        dsimp only at hu0
        rw [uInact_mod15] at hu0
        simp [hu0]
  rw [hterm1, hterm2]
  cases survives m y with
  | false => simp
  | true => exact uInact_pair_step (T10Iter m y) q' hq'odd

private theorem phiWeight_bound (m : Nat) :
    12 ^ m * phiWeight m ≤ 22 ^ m * 41 := by
  induction m with
  | zero =>
    have h0 : phiWeight 0 = 41 := by decide
    rw [h0]
    decide
  | succ m ih =>
    have hstep := phiWeight_step m
    calc 12 ^ (m + 1) * phiWeight (m + 1)
        = 12 ^ m * (12 * phiWeight (m + 1)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ 12 ^ m * (22 * phiWeight m) := Nat.mul_le_mul_left _ hstep
      _ = 22 * (12 ^ m * phiWeight m) := by rw [Nat.mul_left_comm]
      _ ≤ 22 * (22 ^ m * 41) := Nat.mul_le_mul_left 22 ih
      _ = 22 ^ (m + 1) * 41 := by rw [Nat.pow_succ]; ac_rfl

private theorem filter_length_eq_foldl {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = l.foldl (fun acc x => acc + if p x then 1 else 0) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases hpa : p a with
    | false =>
      have hf : (a :: t).filter p = t.filter p := by simp [hpa]
      rw [hf]
      simp only [List.foldl_cons, Nat.zero_add, hpa, Bool.false_eq_true, ↓reduceIte]
      exact ih
    | true =>
      have hf : (a :: t).filter p = a :: t.filter p := by simp [hpa]
      rw [hf, List.length_cons]
      simp only [List.foldl_cons, Nat.zero_add, hpa, ↓reduceIte]
      rw [foldl_shift_local t (fun x => if p x then 1 else 0) 1, ← ih]
      omega

private theorem survives_implies_last_inactive (m : Nat) :
    ∀ y : Nat, survives m y = true → isActiveMod15 (T10Iter m y) = false := by
  induction m with
  | zero =>
    intro y h
    simp only [survives, T10Iter] at h ⊢
    cases hact : isActiveMod15 y with
    | false => rfl
    | true => rw [hact] at h; exact Bool.noConfusion h
  | succ m ih =>
    intro y h
    simp only [survives] at h
    cases hact : isActiveMod15 y with
    | true => rw [hact] at h; exact Bool.noConfusion h
    | false =>
      simp [hact] at h
      exact ih (T10 y) h

private theorem four_mul_survCount_le_phiWeight (m : Nat) :
    4 * survCount m ≤ phiWeight m := by
  unfold survCount phiWeight
  rw [filter_length_eq_foldl, foldl_mul_left_local]
  apply foldl_mono_local
  intro y _
  cases hs : survives m y with
  | false => simp
  | true =>
    simp only [↓reduceIte, Nat.mul_one]
    have hinact := survives_implies_last_inactive m y hs
    have hinact15 : isActiveMod15 (T10Iter m y % 15) = false := by
      unfold isActiveMod15 at hinact ⊢; rw [Nat.mod_mod]; exact hinact
    have hge4 := uInact_ge4_of_inactive ⟨T10Iter m y % 15, Nat.mod_lt _ (by decide)⟩ hinact15
    dsimp only at hge4
    rw [uInact_mod15] at hge4
    exact hge4

private theorem linear_growth_12_over_11 (k : Nat) :
    (11 + k) * 11 ^ k ≤ 11 * 12 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 11 * 12 ^ (k + 1) = 12 * (11 * 12 ^ k) := by rw [Nat.pow_succ]; ac_rfl
    have h2 : 12 * ((11 + k) * 11 ^ k) ≤ 12 * (11 * 12 ^ k) := Nat.mul_le_mul_left 12 ih
    have h3 : (11 + (k + 1)) * 11 ^ (k + 1) ≤ 12 * ((11 + k) * 11 ^ k) := by
      rw [Nat.pow_succ]
      have hcoef : (11 + (k + 1)) * 11 ≤ 12 * (11 + k) := by omega
      calc (11 + (k + 1)) * (11 ^ k * 11)
          = ((11 + (k + 1)) * 11) * 11 ^ k := by ac_rfl
        _ ≤ (12 * (11 + k)) * 11 ^ k := Nat.mul_le_mul_right _ hcoef
        _ = 12 * ((11 + k) * 11 ^ k) := by ac_rfl
    rw [h1]
    exact Nat.le_trans h3 h2

private theorem filter_split_length (L : List Nat) (p : Nat → Bool) :
    L.length = (L.filter p).length + (L.filter (fun x => !p x)).length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    cases hpa : p a with
    | false =>
      have h1 : (a :: t).filter p = t.filter p := by simp [hpa]
      have h2 : (a :: t).filter (fun x => !p x) = a :: t.filter (fun x => !p x) := by simp [hpa]
      rw [h1, h2, List.length_cons, List.length_cons]
      omega
    | true =>
      have h1 : (a :: t).filter p = a :: t.filter p := by simp [hpa]
      have h2 : (a :: t).filter (fun x => !p x) = t.filter (fun x => !p x) := by simp [hpa]
      rw [h1, h2, List.length_cons, List.length_cons]
      omega

private theorem length_range_local (n : Nat) : (List.range n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.length_append, ih]
    rfl

private theorem eq_of_add_mod_eq {A M rx ry : Nat}
    (hrx : rx < M) (hry : ry < M) (hmod : (A + rx) % M = (A + ry) % M) :
    rx = ry := by
  have haux : ∀ u v : Nat, u ≤ v → u < M → v < M → (A + u) % M = (A + v) % M → u = v := by
    intro u v huv hu hv hmeq
    have hd1 := Nat.div_add_mod (A + u) M
    have hd2 := Nat.div_add_mod (A + v) M
    have hqle : (A + u) / M ≤ (A + v) / M := Nat.div_le_div_right (by omega)
    have hdiff : v - u = M * ((A + v) / M - (A + u) / M) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    cases hq : (A + v) / M - (A + u) / M with
    | zero =>
      rw [hq, Nat.mul_zero] at hdiff
      omega
    | succ k =>
      rw [hq, Nat.mul_succ] at hdiff
      omega
  by_cases hle : rx ≤ ry
  · exact haux rx ry hle hrx hry hmod
  · exact (haux ry rx (by omega) hry hrx hmod.symm).symm

private theorem nodup_map_of_inj_on {α β : Type} (f : α → β) :
    ∀ (xs : List α), xs.Nodup →
      (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) →
      (xs.map f).Nodup := by
  intro xs
  induction xs with
  | nil =>
    intro _ _
    simp
  | cons a rest ih =>
    intro hnd hinj
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hnotmem, hnd_rest⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd_rest (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have hba : b = a := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb
    rw [hba] at hb
    exact hnotmem hb

private theorem nodup_range_le_length :
    ∀ (X : Nat) (L : List Nat), L.Nodup → (∀ x ∈ L, 1 ≤ x ∧ x ≤ X) → L.length ≤ X := by
  intro X
  induction X with
  | zero =>
    intro L _ hmem
    cases L with
    | nil => exact Nat.le_refl 0
    | cons a _ =>
      have := hmem a (List.mem_cons_self ..)
      omega
  | succ X ih =>
    intro L hnodup hmem
    let p : Nat → Bool := fun x => decide (x ≠ X + 1)
    let L' := L.filter p
    have hnodup' : L'.Nodup := List.Pairwise.filter p hnodup
    have hmem' : ∀ x ∈ L', 1 ≤ x ∧ x ≤ X := by
      intro x hx
      have hfx := List.mem_filter.mp hx
      have hbx := hmem x hfx.1
      have hne : x ≠ X + 1 := of_decide_eq_true hfx.2
      exact ⟨hbx.1, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hbx.2 hne)⟩
    have hlen' : L'.length ≤ X := ih L' hnodup' hmem'
    have hdrop : ∀ (M : List Nat), M.Nodup →
        M.length ≤ (M.filter p).length + 1 := by
      intro M hM
      induction M with
      | nil => simp
      | cons a rest ihM =>
        rw [List.nodup_cons] at hM
        rcases hM with ⟨hnotmem, hnodup_r⟩
        cases hpa : p a with
        | false =>
          have ha : a = X + 1 := Decidable.byContradiction (of_decide_eq_false hpa)
          have hfilt_eq : rest.filter p = rest := by
            apply List.filter_eq_self.mpr
            intro x hx
            have hne : x ≠ X + 1 := fun hxeq => hnotmem (by rw [ha, ← hxeq]; exact hx)
            simp [p, hne]
          simp [hpa, hfilt_eq]
        | true =>
          have hcons : (a :: rest).filter p = a :: rest.filter p := by simp [hpa]
          rw [hcons, List.length_cons, List.length_cons]
          exact Nat.succ_le_succ (ihM hnodup_r)
    have hstep : L.length ≤ L'.length + 1 := hdrop L hnodup
    exact Nat.le_trans hstep (Nat.succ_le_succ hlen')

private theorem interval_residue_bucket_count_le
    (A L M r : Nat) (hM : 1 ≤ M) (xs : List Nat)
    (hnd : xs.Nodup)
    (hmem : ∀ x ∈ xs, A ≤ x ∧ x ≤ A + L ∧ x % M = r % M) :
    xs.length ≤ L / M + 1 := by
  let tag : Nat → Nat := fun x => (x - A) / M + 1
  have hinj : ∀ x ∈ xs, ∀ y ∈ xs, tag x = tag y → x = y := by
    intro x hx y hy htag
    have hbx := hmem x hx
    have hby := hmem y hy
    have hq : (x - A) / M = (y - A) / M := by dsimp [tag] at htag; omega
    have hdx := Nat.div_add_mod (x - A) M
    have hdy := Nat.div_add_mod (y - A) M
    have hrx_lt : (x - A) % M < M := Nat.mod_lt (x - A) hM
    have hry_lt : (y - A) % M < M := Nat.mod_lt (y - A) hM
    have hx_eq : x = M * ((x - A) / M) + (A + (x - A) % M) := by omega
    have hy_eq : y = M * ((y - A) / M) + (A + (y - A) % M) := by omega
    have hmx : x % M = (A + (x - A) % M) % M :=
      Eq.trans (congrArg (· % M) hx_eq) (Nat.mul_add_mod M ((x - A) / M) (A + (x - A) % M))
    have hmy : y % M = (A + (y - A) % M) % M :=
      Eq.trans (congrArg (· % M) hy_eq) (Nat.mul_add_mod M ((y - A) / M) (A + (y - A) % M))
    have hmod_eq : (A + (x - A) % M) % M = (A + (y - A) % M) % M := by
      rw [← hmx, ← hmy, hbx.2.2, hby.2.2]
    have hrem : (x - A) % M = (y - A) % M := eq_of_add_mod_eq hrx_lt hry_lt hmod_eq
    have hsub_eq : x - A = y - A := by rw [← hdx, ← hdy, hq, hrem]
    omega
  have hnd_map : (xs.map tag).Nodup := nodup_map_of_inj_on tag xs hnd hinj
  have hrange : ∀ z ∈ xs.map tag, 1 ≤ z ∧ z ≤ L / M + 1 := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    have hbx := hmem x hx
    have hsub : x - A ≤ L := by omega
    have hdiv : (x - A) / M ≤ L / M := Nat.div_le_div_right hsub
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ hdiv⟩
  have hlen := nodup_range_le_length (L / M + 1) (xs.map tag) hnd_map hrange
  rw [List.length_map] at hlen
  exact hlen

private theorem nodup_length_le_of_mod_in (X M : Nat) (hM : 1 ≤ M) :
    ∀ (S L : List Nat), (∀ r ∈ S, r < M) → L.Nodup →
      (∀ x ∈ L, 1 ≤ x ∧ x ≤ X ∧ x % M ∈ S) →
      L.length ≤ S.length * (X / M + 1) := by
  intro S
  induction S with
  | nil =>
    intro L _ _ hmem
    cases L with
    | nil => simp
    | cons a _ => exact absurd (hmem a (List.mem_cons_self ..)).2.2 (by simp)
  | cons r rest ih =>
    intro L hS hnd hmem
    let p : Nat → Bool := fun x => decide (x % M = r)
    let Lr := L.filter p
    let Lrest := L.filter (fun x => !p x)
    have hsplit : L.length = Lr.length + Lrest.length := filter_split_length L p
    have hrM : r < M := hS r (List.mem_cons_self ..)
    have hLr_len : Lr.length ≤ X / M + 1 := by
      have hnd_r : Lr.Nodup := List.Pairwise.filter p hnd
      have hmem_r : ∀ x ∈ Lr, 0 ≤ x ∧ x ≤ 0 + X ∧ x % M = r % M := by
        intro x hx
        have hfx := List.mem_filter.mp hx
        have hbx := hmem x hfx.1
        have heq : x % M = r := of_decide_eq_true hfx.2
        exact ⟨Nat.zero_le x, by omega, by rw [heq, Nat.mod_eq_of_lt hrM]⟩
      exact interval_residue_bucket_count_le 0 X M r hM Lr hnd_r hmem_r
    have hLrest_len : Lrest.length ≤ rest.length * (X / M + 1) := by
      have hnd_rest : Lrest.Nodup := List.Pairwise.filter (fun x => !p x) hnd
      have hmem_rest : ∀ x ∈ Lrest, 1 ≤ x ∧ x ≤ X ∧ x % M ∈ rest := by
        intro x hx
        have hfx := List.mem_filter.mp hx
        have hbx := hmem x hfx.1
        have hne : x % M ≠ r := by
          have hpfalse : p x = false := by
            cases hp : p x with
            | false => rfl
            | true =>
              have := hfx.2
              rw [hp] at this
              exact Bool.noConfusion this
          exact of_decide_eq_false hpfalse
        have hin : x % M ∈ rest := by
          cases hbx.2.2 with
          | head => exact absurd rfl hne
          | tail _ hin => exact hin
        exact ⟨hbx.1, hbx.2.1, hin⟩
      exact ih Lrest (fun r' hr' => hS r' (List.mem_cons_of_mem r hr')) hnd_rest hmem_rest
    simp only [List.length_cons]
    have hmul : (rest.length + 1) * (X / M + 1) = rest.length * (X / M + 1) + (X / M + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem confined_hasDensityZero : HasDensityZero ConfinedMod15 := by
  intro num den hnum _
  let m := 41 * den * 11
  let M := 15 * 2 ^ m
  have hM_pos : 1 ≤ M := by
    have h2pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    dsimp only [M]; omega
  refine ⟨2 * den * M, ?_⟩
  intro X hX Lcnt ⟨L, hnd, hmem, hleL⟩
  have h11_12 : 41 * den * 11 ^ m ≤ 12 ^ m := by
    have hlin := linear_growth_12_over_11 m
    have hcoef : 11 * (41 * den) ≤ 11 + m := by dsimp only [m]; omega
    have hprod : 11 * (41 * den * 11 ^ m) ≤ 11 * 12 ^ m := by
      calc 11 * (41 * den * 11 ^ m)
          = (11 * (41 * den)) * 11 ^ m := by ac_rfl
        _ ≤ (11 + m) * 11 ^ m := Nat.mul_le_mul_right _ hcoef
        _ ≤ 11 * 12 ^ m := hlin
    exact Nat.le_of_mul_le_mul_left hprod (by decide : 0 < 11)
  have hsurv_bound : 2 * den * survCount m ≤ num * M := by
    have hphi := phiWeight_bound m
    have h4 := four_mul_survCount_le_phiWeight m
    have hcomb : 4 * 12 ^ m * survCount m ≤ 41 * 22 ^ m := by
      calc 4 * 12 ^ m * survCount m
          = 12 ^ m * (4 * survCount m) := by ac_rfl
        _ ≤ 12 ^ m * phiWeight m := Nat.mul_le_mul_left _ h4
        _ ≤ 22 ^ m * 41 := hphi
        _ = 41 * 22 ^ m := Nat.mul_comm _ _
    have h22 : 22 ^ m = 2 ^ m * 11 ^ m := by
      have : (22 : Nat) = 2 * 11 := by decide
      rw [this, Nat.mul_pow]
    have hmul_den : 12 ^ m * (4 * den * survCount m) ≤ 12 ^ m * (2 ^ m) := by
      calc 12 ^ m * (4 * den * survCount m)
          = den * (4 * 12 ^ m * survCount m) := by ac_rfl
        _ ≤ den * (41 * 22 ^ m) := Nat.mul_le_mul_left den hcomb
        _ = (41 * den * 11 ^ m) * 2 ^ m := by rw [h22]; ac_rfl
        _ ≤ 12 ^ m * 2 ^ m := Nat.mul_le_mul_right _ h11_12
    have h12_pos : 0 < 12 ^ m := Nat.pow_pos (by decide)
    have h4den : 4 * den * survCount m ≤ 2 ^ m := Nat.le_of_mul_le_mul_left hmul_den h12_pos
    have h2M : 2 ^ m ≤ num * M := by
      dsimp only [M]
      have h1 : 2 ^ m ≤ 15 * 2 ^ m := by omega
      have h2 : 1 * (15 * 2 ^ m) ≤ num * (15 * 2 ^ m) := Nat.mul_le_mul_right _ hnum
      omega
    have h2le4 : 2 * den * survCount m ≤ 4 * den * survCount m := by
      have h24 : 2 * den ≤ 4 * den := by omega
      exact Nat.mul_le_mul_right (survCount m) h24
    exact Nat.le_trans h2le4 (Nat.le_trans h4den h2M)
  let S := (List.range M).filter (survives m)
  have hS_lt : ∀ r ∈ S, r < M := fun r hr => List.mem_range.mp (List.mem_filter.mp hr).1
  have hL_in_S : ∀ x ∈ L, 1 ≤ x ∧ x ≤ X ∧ x % M ∈ S := by
    intro x hx
    have hbx := hmem x hx
    refine ⟨hbx.1, hbx.2.1, List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt x hM_pos), ?_⟩⟩
    rw [survives_mod m x]
    exact survives_of_confined x hbx.2.2 m
  have hL_le : L.length ≤ survCount m * (X / M + 1) :=
    nodup_length_le_of_mod_in X M hM_pos S L hS_lt hnd hL_in_S
  have hsurv_le_M : survCount m ≤ M := by
    have hsp := filter_split_length (List.range M) (survives m)
    rw [length_range_local M] at hsp
    unfold survCount
    dsimp only [M] at hsp ⊢
    omega
  have h2den_L : 2 * den * L.length ≤ 2 * num * X := by
    have hdiv_le : M * (X / M) ≤ X := by
      have := Nat.div_add_mod X M; omega
    calc 2 * den * L.length
        ≤ 2 * den * (survCount m * (X / M + 1)) := Nat.mul_le_mul_left _ hL_le
      _ = (2 * den * survCount m) * (X / M) + 2 * den * survCount m := by
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, ← Nat.mul_assoc]
      _ ≤ (num * M) * (X / M) + 2 * den * M :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hsurv_bound) (Nat.mul_le_mul_left _ hsurv_le_M)
      _ = num * (M * (X / M)) + 2 * den * M := by rw [Nat.mul_assoc]
      _ ≤ num * X + X := Nat.add_le_add (Nat.mul_le_mul_left num hdiv_le) hX
      _ ≤ num * X + num * X :=
            Nat.add_le_add_left (Nat.le_trans (by omega : X ≤ 1 * X) (Nat.mul_le_mul_right X hnum)) _
      _ = 2 * num * X := by rw [Nat.mul_assoc]; omega
  have h2le : 2 * (den * L.length) ≤ 2 * (num * X) := by
    rw [← Nat.mul_assoc 2 den, ← Nat.mul_assoc 2 num]
    exact h2den_L
  have hden_L : den * L.length ≤ num * X := Nat.le_of_mul_le_mul_left h2le (by decide : 0 < 2)
  exact Nat.le_trans (Nat.mul_le_mul_left den hleL) hden_L

private theorem reaches_one_hasDensityZero : HasDensityZero ReachesOneT10 := by
  intro num den hnum hden
  rcases confined_hasDensityZero num den hnum hden with ⟨X0, hX0⟩
  refine ⟨X0, fun X hX m ⟨L, hnd, hmem, hle⟩ => ?_⟩
  apply hX0 X hX m
  refine ⟨L, hnd, ?_, hle⟩
  intro x hx
  rcases hmem x hx with ⟨hx1, hxX, ⟨k, hk⟩⟩
  refine ⟨hx1, hxX, ?_⟩
  intro j
  cases hact : isActiveMod15 (T10Iter j x) with
  | false => rfl
  | true =>
    have h1_fix : ∀ n : Nat, T10Iter n 1 = 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ihn =>
        have hT1 : T10 1 = 1 := by decide
        simp only [T10Iter, hT1]
        exact ihn
    rcases Nat.le_total j k with hjk | hkj
    · have h1act : isActiveMod15 1 = true := by
        have := T10Iter_active_invariant (k - j) (T10Iter j x) hact
        rw [← T10Iter_add j (k - j) x, Nat.add_sub_of_le hjk, hk] at this
        exact this
      exact absurd h1act (by decide)
    · have hj1 : T10Iter j x = 1 := by
        rw [← Nat.add_sub_of_le hkj, T10Iter_add k (j - k) x, hk, h1_fix]
      rw [hj1] at hact
      exact absurd hact (by decide)

/-- Paper Theorem 4 (Unconditional Natural Density Zero of `ConfinedMod15` and `P(1)`):
    pure-kernel, zero-`Classical.choice` proof that both the mod-15 inactive-confined set
    and the entire predecessor basin `P(1)` of Target `1` under `T_10` have natural density `0`. -/
public theorem decimal_density_zero_P1_and_confined :
    HasDensityZero ConfinedMod15 ∧ HasDensityZero ReachesOneT10 :=
  ⟨confined_hasDensityZero, reaches_one_hasDensityZero⟩

end OuroborosCollatz
