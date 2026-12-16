/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosCollatz.Defs

/-!
# Acts III & IV: Stationary Laws, Moment Contraction, Perron Symmetry, and Carry Coupling (`Act3MarkovCarry`)

Pure-kernel, zero-Mathlib Lean 4.35.0 proofs for Acts III & IV:

1. `pi5_stationary_exact` & `piG_stationary_exact`: exact stationary balance
   for the 5-state decimal reverse-kernel chain `π = (5, 3, 1, 4, 2) / 15`
   and the 10-state mod-15 active chain `π_G = (12,25,9,5,6,15,15,3,20,10)/120`.
2. `unified_moment_contraction_certs`: exact cleared-integer inequalities for
   classical Collatz and Syracuse drift alongside the rounded-up natural-number
   envelope `stage1Step` / `stage1Iter` and its all-`k` contraction bound with
   factor `996423/1000000` (the passage from these integer envelope inequalities
   to the real transfer operator `M_{11/100}`, its spectral radius, and
   exponential Terras tail decay is a paper-level deduction outside this Lean
   proof).
3. `perron_symmetry_exact`: full 10-residue mod-5 transition classification of
   `T_10`, all-`k` `T_c` scale conjugacy, and conditional integer row-balance
   identities `(w_o v_3) v_1 = (w_e v_3) v_0` and `(v_3 ≠ 0 → w_o v_1 = w_e v_0)`
   (real positive-eigenpair normalization `p_0 + p_1 = 1` and unit Hellinger
   affinity at chart pair `(0, 1)` are paper-level deductions outside this Lean
   proof).
4. `Tc_scale_conjugacy` & `Tc_extra_cycles`: for every `c ≡ 1 (mod 10)`,
   `T10c c (c * n) = c * T10 n`, plus exact positive periodic orbits of
   `T_{21}` and `T_{31}`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace OuroborosCollatz

/-- Odd multiplier for mod-5 chart `s` under `T_10`: `s ∈ {0,1,2,3,4} ↦ (5, 1, 7, 3, 9)`. -/
public def oddDig5 (s : Nat) : Nat :=
  match s % 5 with
  | 0 => 5
  | 1 => 1
  | 2 => 7
  | 3 => 3
  | _ => 9

/-- Numerators of the 5-state stationary law `π = (5, 3, 1, 4, 2) / 15`. -/
public def pi5Num (s : Nat) : Nat :=
  match s % 5 with
  | 0 => 5
  | 1 => 3
  | 2 => 1
  | 3 => 4
  | _ => 2

/-- Numerators of the mod-15 active stationary law `π_G` (sum `120`, zero on `{0,1,2,4,8}`). -/
public def pi15Num (r : Nat) : Nat :=
  let m := r % 15
  if m == 3 then 12
  else if m == 5 then 25
  else if m == 6 then 9
  else if m == 7 then 5
  else if m == 9 then 6
  else if m == 10 then 15
  else if m == 11 then 15
  else if m == 12 then 3
  else if m == 13 then 20
  else if m == 14 then 10
  else 0

/-- Act III companion result (Exact `T_10` mod-5 transition law): for every `n : Nat`,
    the live `T_10` orbit mod-5 transition matches the two branch targets of `stage1Step`
    exactly: `(n % 5 * 3) % 5` on the even branch, and `((oddDig5 (n % 5) * (n % 5) + 1) * 3) % 5`
    with `n % 10 = oddDig5 (n % 5)` on the odd branch. -/
public theorem T10_mod5_exact_index (n : Nat) :
    (n % 2 = 0 → T10 n % 5 = (n % 5 * 3) % 5) ∧
    (n % 2 = 1 → n % 10 = oddDig5 (n % 5) ∧
      T10 n % 5 = ((oddDig5 (n % 5) * (n % 5) + 1) * 3) % 5) := by
  constructor
  · intro hev
    unfold T10
    simp only [hev, ↓reduceIte]
    omega
  · intro hodd
    have hne : n % 2 ≠ 0 := by omega
    have hdig : n % 10 = oddDig5 (n % 5) := by
      unfold oddDig5
      have hmod : n % 5 < 5 := Nat.mod_lt n (by decide)
      have hcases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
      rcases hcases with h | h | h | h | h <;> simp [h] <;> omega
    refine ⟨hdig, ?_⟩
    unfold T10
    simp only [hne, ↓reduceIte, hdig]
    have hq : n = 10 * (n / 10) + n % 10 := (Nat.div_add_mod n 10).symm
    have hmul : oddDig5 (n % 5) * n + 1 =
        10 * (oddDig5 (n % 5) * (n / 10)) + (oddDig5 (n % 5) * (n % 10) + 1) := by
      calc oddDig5 (n % 5) * n + 1
          = oddDig5 (n % 5) * (10 * (n / 10) + n % 10) + 1 := by rw [← hq]
        _ = oddDig5 (n % 5) * (10 * (n / 10)) + oddDig5 (n % 5) * (n % 10) + 1 := by rw [Nat.mul_add]
        _ = 10 * (oddDig5 (n % 5) * (n / 10)) + (oddDig5 (n % 5) * (n % 10) + 1) := by
            rw [Nat.mul_left_comm, Nat.add_assoc]
    rw [hmul, hdig]
    unfold oddDig5
    have hcases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hcases with h | h | h | h | h <;> simp [h] <;> omega

/-- Act III companion result (Exact stationary laws): exact balance `2 π(s') = ∑_{s→s'} π(s)`
    on the 5-state decimal chain (`π = (5,3,1,4,2)/15`, sum `15`) and on the
    10-state active mod-15 chain (`π_G`, sum `120`). -/
public theorem stationary_laws_exact :
    (sumNat 5 pi5Num = 15) ∧
    (sumNat 15 pi15Num = 120) ∧
    (∀ s' : Fin 5,
      2 * pi5Num s'.val =
        ((List.range 5).foldl (fun acc s =>
          let w := pi5Num s
          let e1 := if (s * 3) % 5 = s'.val then w else 0
          let e2 := if ((oddDig5 s * s + 1) * 3) % 5 = s'.val then w else 0
          acc + e1 + e2) 0)) ∧
    (∀ r' : Fin 15,
      2 * pi15Num r'.val =
        ((List.range 15).foldl (fun acc r =>
          let w := pi15Num r
          let e1 := if (r * 8) % 15 = r'.val then w else 0
          let e2 := if ((oddDig5 r * r + 1) * 8) % 15 = r'.val then w else 0
          acc + e1 + e2) 0)) := by
  decide

/-- Exact Stage-1 positive super-eigenvector `u = (1000000, 837748, 965453, 964025, 944908)`. -/
public def stage1Vec (s : Nat) : Nat :=
  match s % 5 with
  | 0 => 1000000
  | 1 => 837748
  | 2 => 965453
  | 3 => 964025
  | _ => 944908

/-- Rational upper bounds `h_s / 10^8 ≥ (oddDig5 s / 2)^(11/100)` for `s ∈ Fin 5`
    (mapping `s = 0, 1, 2, 3, 4` to odd multipliers `d = 5, 1, 7, 3, 9`). -/
public def stage1H (s : Nat) : Nat :=
  match s % 5 with
  | 0 => 110604654
  | 1 => 92658807
  | 2 => 114775049
  | 3 => 104561075
  | _ => 117992222

/-- Certified rounded-up integer envelope of the `2 * 10^8`-scaled 5-state decimal
    tilted transfer operator `M_{11/100}` (upper-bounding `M_{11/100}` entrywise). -/
public def stage1Step (v : Fin 5 → Nat) (s : Fin 5) : Nat :=
  stage1H 1 * v ⟨(s.val * 3) % 5, Nat.mod_lt _ (Nat.succ_pos 4)⟩ +
    stage1H s.val * v ⟨((oddDig5 s.val * s.val + 1) * 3) % 5, Nat.mod_lt _ (Nat.succ_pos 4)⟩

/-- `k`-fold iterate of the 5-state decimal tilted transfer operator `stage1Step`. -/
public def stage1Iter : Nat → (Fin 5 → Nat) → (Fin 5 → Nat)
  | 0, v => v
  | k + 1, v => stage1Step (stage1Iter k v)

/-- Helper: proves `a < b ^ e` by factoring `e = e1 * e2` cleanly in pure kernel arithmetic. -/
private theorem lt_pow_of_mul_factor {a b e1 e2 e : Nat} (he : e = e1 * e2)
    (hlt : a < (b ^ e1) ^ e2) : a < b ^ e := by
  rw [he, Nat.pow_mul]
  exact hlt

private theorem stage1Step_mono (u v : Fin 5 → Nat) (h : ∀ s, u s ≤ v s) (s : Fin 5) :
    stage1Step u s ≤ stage1Step v s := by
  unfold stage1Step
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (h _)) (Nat.mul_le_mul_left _ (h _))

private theorem stage1Iter_mono (k : Nat) (u v : Fin 5 → Nat) (h : ∀ s, u s ≤ v s) :
    ∀ s, stage1Iter k u s ≤ stage1Iter k v s := by
  induction k with
  | zero => exact h
  | succ k ih => intro s; exact stage1Step_mono _ _ ih s

private theorem stage1Step_mul (c : Nat) (v : Fin 5 → Nat) (s : Fin 5) :
    stage1Step (fun i => c * v i) s = c * stage1Step v s := by
  unfold stage1Step
  rw [Nat.mul_left_comm (stage1H 1) c, Nat.mul_left_comm (stage1H s.val) c, ← Nat.mul_add]

private theorem stage1Step_mul_right (v : Fin 5 → Nat) (c : Nat) (s : Fin 5) :
    stage1Step (fun i => v i * c) s = stage1Step v s * c := by
  unfold stage1Step
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul]

private theorem stage1Iter_mul (k c : Nat) (v : Fin 5 → Nat) :
    ∀ s, stage1Iter k (fun i => c * v i) s = c * stage1Iter k v s := by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro s
    show stage1Step (stage1Iter k (fun i => c * v i)) s = c * stage1Step (stage1Iter k v) s
    have hfun : stage1Iter k (fun i => c * v i) = fun i => c * stage1Iter k v i := funext ih
    rw [hfun, stage1Step_mul]

private theorem stage1_row_bound :
    ∀ s : Fin 5,
      stage1Step (fun i => stage1Vec i.val) s * 1000000 <
        2 * 100000000 * 996423 * stage1Vec s.val := by
  decide

private theorem stage1_iter_super_bound (k : Nat) :
    ∀ s : Fin 5,
      stage1Iter k (fun i => stage1Vec i.val) s * 1000000 ^ k ≤
        (2 * 100000000 * 996423) ^ k * stage1Vec s.val := by
  induction k with
  | zero => intro s; simp [stage1Iter]
  | succ k ih =>
    intro s
    let C := 2 * 100000000 * 996423
    have hstep1 : stage1Step (fun i => stage1Vec i.val) s * 1000000 ≤ C * stage1Vec s.val :=
      Nat.le_of_lt (stage1_row_bound s)
    have hmul :
        stage1Step (stage1Iter k (fun i => stage1Vec i.val)) s * 1000000 ^ (k + 1) =
        stage1Step (fun i => stage1Iter k (fun j => stage1Vec j.val) i * 1000000 ^ k) s * 1000000 := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, ← stage1Step_mul_right]
    have hle1 :
        stage1Step (fun i => stage1Iter k (fun j => stage1Vec j.val) i * 1000000 ^ k) s * 1000000 ≤
        stage1Step (fun i => C ^ k * stage1Vec i.val) s * 1000000 :=
      Nat.mul_le_mul_right _ (stage1Step_mono _ _ ih s)
    have hpull :
        stage1Step (fun i => C ^ k * stage1Vec i.val) s * 1000000 =
        C ^ k * (stage1Step (fun i => stage1Vec i.val) s * 1000000) := by
      rw [stage1Step_mul, Nat.mul_assoc]
    have hle2 :
        C ^ k * (stage1Step (fun i => stage1Vec i.val) s * 1000000) ≤
        C ^ k * (C * stage1Vec s.val) :=
      Nat.mul_le_mul_left _ hstep1
    have hrhs : C ^ k * (C * stage1Vec s.val) = C ^ (k + 1) * stage1Vec s.val := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ]
    show stage1Step (stage1Iter k (fun i => stage1Vec i.val)) s * 1000000 ^ (k + 1) ≤
      C ^ (k + 1) * stage1Vec s.val
    rw [hmul]
    exact Nat.le_trans hle1 (by rw [hpull]; exact Nat.le_trans hle2 (by rw [hrhs]; exact Nat.le_refl _))

private theorem stage1_iter_ones_bound (k : Nat) (s : Fin 5) :
    837748 * stage1Iter k (fun _ => 1) s * 1000000 ^ k ≤
      (2 * 100000000 * 996423) ^ k * stage1Vec s.val := by
  have hmin : ∀ i : Fin 5, 837748 * (1 : Nat) ≤ stage1Vec i.val := by decide
  have hmono : stage1Iter k (fun i => 837748 * (1 : Nat)) s ≤
      stage1Iter k (fun i => stage1Vec i.val) s :=
    stage1Iter_mono k _ _ hmin s
  rw [stage1Iter_mul k 837748 (fun _ => 1) s] at hmono
  exact Nat.le_trans (Nat.mul_le_mul_right _ hmono) (stage1_iter_super_bound k s)

/-- Paper Theorem 6 (Cleared-Integer Moment and Stage-1 Envelope Contraction Certificates):
    1. Cleared-integer inequalities backing the classical Collatz (`t = 1/2`, `< 966/1000`)
       and decimal stationary / Syracuse drift (`(3^8 * 5^5 * 7)^20 < 2^543`) bounds.
    2. Exact 100th-power integer inequalities backing `(d/2)^(11/100) ≤ stage1H s / 10^8`
       for all 5 odd digits.
    3. Five-row integer super-eigenvector inequality for the rounded-up natural-number
       envelope `stage1Step` with factor `996423 / 1000000`.
    4. All-`k` exponential contraction of the iterated rounded-up integer envelope `stage1Iter`:
       for every `k : Nat` and `s : Fin 5`,
       `stage1Iter k stage1Vec s * 1000000^k ≤ (2 * 10^8 * 996423)^k * stage1Vec s` and
       `837748 * stage1Iter k (fun _ => 1) s * 1000000^k ≤ (2 * 10^8 * 996423)^k * stage1Vec s`.
    Note: The passage from these integer envelope inequalities to the real transfer operator
    `M_{11/100}`, its spectral radius, and exponential Terras tail bounds is a paper-level
    deduction outside this Lean proof (see `OuroborosCollatz/fidelity.json`). -/
public theorem unified_moment_contraction_certs :
    (4 * 1000000 < 8 * 966 * 966) ∧
    (3 * (2 * 1000000) ^ 2 < (8 * 966 * 966 - 4 * 1000000) ^ 2) ∧
    (2 * 3 ^ 8 * 5 ^ 5 * 7 < 2 ^ 30) ∧
    ((3 ^ 8 * 5 ^ 5 * 7) ^ 20 < 2 ^ 543) ∧
    (∀ s : Fin 5,
      (10 ^ 8 : Nat) ^ 100 * (oddDig5 s.val) ^ 11 ≤ 2 ^ 11 * (stage1H s.val) ^ 100) ∧
    (∀ s : Fin 5,
      stage1Step (fun i => stage1Vec i.val) s * 1000000 <
      2 * 100000000 * 996423 * stage1Vec s.val) ∧
    (∀ k : Nat, ∀ s : Fin 5,
      stage1Iter k (fun i => stage1Vec i.val) s * 1000000 ^ k ≤
      (2 * 100000000 * 996423) ^ k * stage1Vec s.val) ∧
    (∀ k : Nat, ∀ s : Fin 5,
      837748 * stage1Iter k (fun _ => 1) s * 1000000 ^ k ≤
      (2 * 100000000 * 996423) ^ k * stage1Vec s.val) := by
  refine ⟨by decide, by decide, by decide,
    lt_pow_of_mul_factor (a := (3 ^ 8 * 5 ^ 5 * 7) ^ 20) (b := 2) (e := 543) (e1 := 181) (e2 := 3)
      (by decide) (by decide),
    by decide, stage1_row_bound, stage1_iter_super_bound, stage1_iter_ones_bound⟩

/-- Act IV companion result (Odd-offset `T_c` scale conjugacy): for every `c ≡ 1 (mod 10)`
    and every `n : Nat`, `T10c c (c * n) = c * T10 n`. -/
public theorem Tc_scale_conjugacy (c n : Nat) (hc : c % 10 = 1) :
    T10c c (c * n) = c * T10 n := by
  unfold T10c T10
  have hc2 : c % 2 = 1 := by omega
  have hcn2 : (c * n) % 2 = n % 2 := by
    rw [Nat.mul_mod, hc2, Nat.one_mul, Nat.mod_mod]
  have hcn10 : (c * n) % 10 = n % 10 := by
    rw [Nat.mul_mod, hc, Nat.one_mul, Nat.mod_mod]
  by_cases hev : n % 2 = 0
  · have hev' : (c * n) % 2 = 0 := by omega
    simp only [hev, hev', ↓reduceIte]
    have hn2 : n = 2 * (n / 2) := by omega
    calc (c * n) / 2 = (c * (2 * (n / 2))) / 2 := by rw [← hn2]
      _ = (2 * (c * (n / 2))) / 2 := by rw [Nat.mul_left_comm]
      _ = c * (n / 2) := Nat.mul_div_right (c * (n / 2)) (by decide)
  · have hev' : (c * n) % 2 ≠ 0 := by omega
    simp only [hev, hev', ↓reduceIte, hcn10]
    have hmul : (n % 10) * (c * n) + c = c * ((n % 10) * n + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    rw [hmul]
    have hpar : ((n % 10) * n + 1) % 2 = 0 := by
      have ho : n % 2 = 1 := by omega
      have hd : (n % 10) % 2 = 1 := by omega
      have hm : ((n % 10) * n) % 2 = 1 := by rw [Nat.mul_mod, hd, ho]
      omega
    have hdiv : (n % 10) * n + 1 = 2 * (((n % 10) * n + 1) / 2) := by omega
    calc (c * ((n % 10) * n + 1)) / 2
        = (c * (2 * (((n % 10) * n + 1) / 2))) / 2 := by rw [← hdiv]
      _ = (2 * (c * (((n % 10) * n + 1) / 2))) / 2 := by rw [Nat.mul_left_comm]
      _ = c * (((n % 10) * n + 1) / 2) := Nat.mul_div_right _ (by decide)

/-- Paper Theorem 7 (Mod-5 `T_10` transitions, Perron ratio lock, and `T_c` scale conjugacy):
    1. Full 10-residue mod-5 transition classification of `T_10`: for every `m : Nat`,
       `T_10(10m+r) mod 5` equals `0,1,1,0,2,3,3,0,4,1` for `r = 0..9` and `oddDig5 1 = 1`
       (isolating chart `0` transitions in `{0,3}` and chart `1` transitions in `{1,3}`).
    2. All-`k` parametric scale conjugacy: for every `c ≡ 1 (mod 10)`, `n`, and `k`,
       `T10cIter c k (c * n) = c * T10Iter k n` (used at the paper level to transfer Act IV
       two-window carry bounds across the `T_c` family).
    3. Under the integer row-balance equations `w_e v_0 + w_o v_3 = ρ v_0` and
       `w_e v_3 + w_e v_1 = ρ v_1`: swap equality `(w_o v_3) v_1 = (w_e v_3) v_0` and,
       whenever `v_3 ≠ 0`, exact ratio lock `w_o v_1 = w_e v_0` (real positive-eigenpair
       normalization and unit Hellinger affinity are paper-level deductions outside Lean). -/
public theorem perron_symmetry_exact (v0 v1 v3 rho wEven wOdd0 : Int)
    (hrow0 : wEven * v0 + wOdd0 * v3 = rho * v0)
    (hrow1 : wEven * v3 + wEven * v1 = rho * v1) :
    (∀ m : Nat,
      T10 (10 * m) % 5 = 0 ∧
      T10 (10 * m + 5) % 5 = 3 ∧
      T10 (10 * m + 6) % 5 = 3 ∧
      T10 (10 * m + 1) % 5 = 1 ∧
      T10 (10 * m + 2) % 5 = 1 ∧
      T10 (10 * m + 7) % 5 = 0 ∧
      T10 (10 * m + 8) % 5 = 4 ∧
      T10 (10 * m + 3) % 5 = 0 ∧
      T10 (10 * m + 4) % 5 = 2 ∧
      T10 (10 * m + 9) % 5 = 1 ∧
      oddDig5 1 = 1) ∧
    (∀ c n k : Nat, c % 10 = 1 → T10cIter c k (c * n) = c * T10Iter k n) ∧
    (wOdd0 * v3) * v1 = (wEven * v3) * v0 ∧
    (v3 ≠ 0 → wOdd0 * v1 = wEven * v0) := by
  have hcharts : ∀ m : Nat,
      T10 (10 * m) % 5 = 0 ∧
      T10 (10 * m + 5) % 5 = 3 ∧
      T10 (10 * m + 6) % 5 = 3 ∧
      T10 (10 * m + 1) % 5 = 1 ∧
      T10 (10 * m + 2) % 5 = 1 ∧
      T10 (10 * m + 7) % 5 = 0 ∧
      T10 (10 * m + 8) % 5 = 4 ∧
      T10 (10 * m + 3) % 5 = 0 ∧
      T10 (10 * m + 4) % 5 = 2 ∧
      T10 (10 * m + 9) % 5 = 1 ∧
      oddDig5 1 = 1 := by
    intro m
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
    · unfold T10; have h : (10 * m) % 2 = 0 := by omega
      simp only [h, ↓reduceIte]; omega
    · unfold T10; have h : (10 * m + 5) % 2 ≠ 0 := by omega
      have hm : (10 * m + 5) % 10 = 5 := by omega
      simp only [h, hm, ↓reduceIte]; omega
    · unfold T10; have h : (10 * m + 6) % 2 = 0 := by omega
      simp only [h, ↓reduceIte]; omega
    · unfold T10; have h : (10 * m + 1) % 2 ≠ 0 := by omega
      have hm : (10 * m + 1) % 10 = 1 := by omega
      simp only [h, hm, ↓reduceIte]; omega
    · unfold T10; have h : (10 * m + 2) % 2 = 0 := by omega
      simp only [h, ↓reduceIte]; omega
    · unfold T10; have h : (10 * m + 7) % 2 ≠ 0 := by omega
      have hm : (10 * m + 7) % 10 = 7 := by omega
      simp only [h, hm, ↓reduceIte]; omega
    · unfold T10; have h : (10 * m + 8) % 2 = 0 := by omega
      simp only [h, ↓reduceIte]; omega
    · unfold T10; have h : (10 * m + 3) % 2 ≠ 0 := by omega
      have hm : (10 * m + 3) % 10 = 3 := by omega
      simp only [h, hm, ↓reduceIte]; omega
    · unfold T10; have h : (10 * m + 4) % 2 = 0 := by omega
      simp only [h, ↓reduceIte]; omega
    · unfold T10; have h : (10 * m + 9) % 2 ≠ 0 := by omega
      have hm : (10 * m + 9) % 10 = 9 := by omega
      simp only [h, hm, ↓reduceIte]; omega
  have hconj : ∀ c n k : Nat, c % 10 = 1 → T10cIter c k (c * n) = c * T10Iter k n := by
    intro c n k hc
    induction k generalizing n with
    | zero => rfl
    | succ k ih =>
      simp only [T10cIter, T10Iter]
      rw [Tc_scale_conjugacy c n hc, ih (T10 n)]
  have hsum1 : (wOdd0 * v3) * v1 + (wEven * v1) * v0 = rho * (v0 * v1) := by
    have h1 : wOdd0 * v3 = rho * v0 - wEven * v0 := by omega
    rw [h1]
    have a : (rho * v0 - wEven * v0) * v1 = rho * v0 * v1 - wEven * v0 * v1 := Int.sub_mul _ _ _
    have b : wEven * v1 * v0 = wEven * v0 * v1 := by
      rw [Int.mul_assoc, Int.mul_comm v1 v0, ← Int.mul_assoc]
    have c : rho * v0 * v1 = rho * (v0 * v1) := Int.mul_assoc _ _ _
    omega
  have hsum2 : (wEven * v0) * v1 + (wEven * v3) * v0 = rho * (v0 * v1) := by
    have h2 : wEven * v3 = rho * v1 - wEven * v1 := by omega
    rw [h2]
    have a : (rho * v1 - wEven * v1) * v0 = rho * v1 * v0 - wEven * v1 * v0 := Int.sub_mul _ _ _
    have b : wEven * v1 * v0 = wEven * v0 * v1 := by
      rw [Int.mul_assoc, Int.mul_comm v1 v0, ← Int.mul_assoc]
    have c : rho * v1 * v0 = rho * (v0 * v1) := by
      rw [Int.mul_assoc, Int.mul_comm v1 v0]
    omega
  have hswap : (wOdd0 * v3) * v1 = (wEven * v3) * v0 := by
    have b : wEven * v1 * v0 = wEven * v0 * v1 := by
      rw [Int.mul_assoc, Int.mul_comm v1 v0, ← Int.mul_assoc]
    omega
  refine ⟨hcharts, hconj, hswap, ?_⟩
  intro hv3
  have hl : v3 * (wOdd0 * v1) = (wOdd0 * v3) * v1 := by
    rw [Int.mul_left_comm, Int.mul_assoc]
  have hr : v3 * (wEven * v0) = (wEven * v3) * v0 := by
    rw [Int.mul_left_comm, Int.mul_assoc]
  have heq : v3 * (wOdd0 * v1) = v3 * (wEven * v0) := by rw [hl, hr, hswap]
  exact Int.eq_of_mul_eq_mul_left hv3 heq

private def noHitT10c (c target : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, cur => (cur != target) && noHitT10c c target rem (T10c c cur)

private theorem noHitT10c_sound (c target : Nat) :
    ∀ rem cur : Nat, noHitT10c c target rem cur = true →
      ∀ j : Nat, j < rem → T10cIter c j cur ≠ target
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | rem + 1, cur, hok, 0, _ => by
    unfold noHitT10c at hok
    have h1 : (cur != target) = true := (Bool.and_eq_true _ _ ▸ hok).1
    intro heq
    rw [show T10cIter c 0 cur = cur from rfl] at heq
    rw [heq] at h1
    simp at h1
  | rem + 1, cur, hok, j + 1, hj => by
    unfold noHitT10c at hok
    have h2 : noHitT10c c target rem (T10c c cur) = true := (Bool.and_eq_true _ _ ▸ hok).2
    exact noHitT10c_sound c target rem (T10c c cur) h2 j (Nat.lt_of_succ_lt_succ hj)

private theorem minimal_period_T10c (c p x : Nat) (hp : p ≥ 1)
    (hclose : T10cIter c p x = x)
    (hmin : noHitT10c c x (p - 1) (T10c c x) = true) :
    T10cIter c p x = x ∧ ∀ k : Nat, 0 < k → k < p → T10cIter c k x ≠ x := by
  refine ⟨hclose, ?_⟩
  intro k hk0 hkp
  cases k with
  | zero => omega
  | succ j =>
    exact noHitT10c_sound c x (p - 1) (T10c c x) hmin j (by omega)

/-- Act IV companion result (Explicit extra positive cycles of `T_21` and `T_31` with
    kernel-proved minimal periods `6, 4, 5, 7`, all outside the conjugate scaled sublattice
    `cℕ`; any broader two-window strategy interpretation belongs to the companion paper
    and its hypotheses rather than this finite witness theorem). -/
public theorem Tc_extra_cycles :
    (T10cIter 21 6 1 = 1 ∧ ∀ k, 0 < k → k < 6 → T10cIter 21 k 1 ≠ 1) ∧
    (T10cIter 21 4 9 = 9 ∧ ∀ k, 0 < k → k < 4 → T10cIter 21 k 9 ≠ 9) ∧
    (T10cIter 31 5 1 = 1 ∧ ∀ k, 0 < k → k < 5 → T10cIter 31 k 1 ≠ 1) ∧
    (T10cIter 31 7 5 = 5 ∧ ∀ k, 0 < k → k < 7 → T10cIter 31 k 5 ≠ 5) :=
  ⟨minimal_period_T10c 21 6 1 (by decide) (by decide) (by decide),
   minimal_period_T10c 21 4 9 (by decide) (by decide) (by decide),
   minimal_period_T10c 31 5 1 (by decide) (by decide) (by decide),
   minimal_period_T10c 31 7 5 (by decide) (by decide) (by decide)⟩

/-- Positive Collatz–Wielandt test vector `u` on inactive residues `{0, 1, 2, 4, 8} mod 15`
    (zero on active residues `G`). -/
public def cwVec (r : Nat) : Nat :=
  match r % 15 with
  | 0 => 2100
  | 1 => 10000
  | 2 => 3800
  | 4 => 1
  | 8 => 1
  | _ => 0

/-- Mod-15 Syracuse image `((oddDig5 r * r + 1) * 8^v) % 15` (since `2^-1 ≡ 8 mod 15`). -/
public def syracMod15 (r v : Nat) : Nat :=
  ((oddDig5 r * r + 1) * (8 ^ v)) % 15

/-- Exact `15 * (P_inact * u)_r` computed from the 4-periodic Syracuse valuations
    `v ∈ {1, 2, 3, 4}` with weights `8, 4, 2, 1`. -/
public def syracRow15 (r : Nat) : Nat :=
  8 * cwVec (syracMod15 r 1) +
  4 * cwVec (syracMod15 r 2) +
  2 * cwVec (syracMod15 r 3) +
  1 * cwVec (syracMod15 r 4)

/-- Act III companion result (Collatz–Wielandt Inactive Spectral Radius `< 56/100`):
    for every inactive residue `r ∈ {0, 1, 2, 4, 8} mod 15`,
    `100 * (15 * (P_inact * u)_r) < 56 * 15 * u_r`. -/
public theorem collatz_wielandt_inactive_spectral_radius_lt_56_100 :
    ∀ r : Fin 15, isActiveMod15 r.val = false →
      100 * syracRow15 r.val < 56 * 15 * cwVec r.val := by
  decide

private theorem T10CycleD_odd (k x : Nat) : T10CycleD k x % 2 = 1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [T10CycleD]
    by_cases hev : x % 2 = 0
    · simp only [hev, ↓reduceIte, Nat.one_mul]
      exact ih (T10 x)
    · simp only [hev, ↓reduceIte]
      have hd : (x % 10) % 2 = 1 := by omega
      rw [Nat.mul_mod, hd, ih (T10 x)]

private theorem T10_step_shift_five_two_pow (k n q : Nat) :
    T10 (n + 5 * 2 ^ (k + 1) * q) =
      T10 n + 5 * 2 ^ k * ((if n % 2 = 0 then 1 else n % 10) * q) := by
  have h10 : 5 * 2 ^ (k + 1) * q = 10 * (2 ^ k * q) := by
    have h25 : (10 : Nat) = 5 * 2 := rfl
    rw [Nat.pow_succ, h25]; ac_rfl
  have hmod10 : (n + 5 * 2 ^ (k + 1) * q) % 10 = n % 10 := by rw [h10]; omega
  have hmod2 : (n + 5 * 2 ^ (k + 1) * q) % 2 = n % 2 := by rw [h10]; omega
  unfold T10
  by_cases hev : n % 2 = 0
  · have hev' : (n + 5 * 2 ^ (k + 1) * q) % 2 = 0 := by omega
    simp only [hev, hev', ↓reduceIte, Nat.one_mul]
    have h5 : 5 * 2 ^ k * q = 5 * (2 ^ k * q) := Nat.mul_assoc 5 (2 ^ k) q
    rw [h10, h5]; omega
  · have hev' : (n + 5 * 2 ^ (k + 1) * q) % 2 ≠ 0 := by omega
    simp only [hev, hev', hmod10, ↓reduceIte]
    have hnum :
        (n % 10) * (n + 5 * 2 ^ (k + 1) * q) + 1 =
          ((n % 10) * n + 1) + 2 * (5 * 2 ^ k * ((n % 10) * q)) := by
      rw [Nat.mul_add, h10]
      have hterm : (n % 10) * (10 * (2 ^ k * q)) = 2 * (5 * 2 ^ k * ((n % 10) * q)) := by
        have h10_25 : (10 : Nat) = 2 * 5 := by decide
        rw [h10_25]; ac_rfl
      rw [hterm]; omega
    rw [hnum]; omega

/-- Act IV companion result (Exact `5 · 2^k` Shift Law for `T_10`):
    shifting `n ↦ n + 5 · 2^k · q` shifts `T10Iter k n` by `5 · T10CycleD k n · q`
    and preserves all first `k` step parities. -/
public theorem T10_shift_five_mul_two_pow (k : Nat) :
    ∀ n q : Nat,
      T10Iter k (n + 5 * 2 ^ k * q) = T10Iter k n + 5 * T10CycleD k n * q ∧
      (∀ j : Nat, j < k → T10Iter j (n + 5 * 2 ^ k * q) % 2 = T10Iter j n % 2) := by
  induction k with
  | zero =>
    intro n q
    exact ⟨by simp [T10Iter, T10CycleD], fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro n q
    have hstep := T10_step_shift_five_two_pow k n q
    have hm_par : (n + 5 * 2 ^ (k + 1) * q) % 2 = n % 2 := by
      have h10 : 5 * 2 ^ (k + 1) * q = 10 * (2 ^ k * q) := by
        have h25 : (10 : Nat) = 5 * 2 := rfl
        rw [Nat.pow_succ, h25]; ac_rfl
      rw [h10]; omega
    let m := if n % 2 = 0 then 1 else n % 10
    have hih := ih (T10 n) (m * q)
    refine ⟨?_, ?_⟩
    · simp only [T10Iter, T10CycleD]
      rw [hstep]
      have h1 := hih.1
      rw [h1]
      have hmul : 5 * T10CycleD k (T10 n) * (m * q) = 5 * (m * T10CycleD k (T10 n)) * q := by
        ac_rfl
      rw [hmul]
    · intro j hj
      cases j with
      | zero => exact hm_par
      | succ j' =>
        simp only [T10Iter]
        rw [hstep]
        exact hih.2 j' (Nat.lt_of_succ_lt_succ hj)

/-- Act IV companion result (Sibling Translation Parity Flip):
    shifting `n ↦ n + 5 · 2^j` preserves chart (`mod 5`) and first `j` parity bits
    while flipping the `j`-th parity bit of `T_10`. -/
public theorem T10_sibling_parity_flip (j n : Nat) :
    T10Iter j (n + 5 * 2 ^ j) = T10Iter j n + 5 * T10CycleD j n ∧
    (∀ i : Nat, i < j → T10Iter i (n + 5 * 2 ^ j) % 2 = T10Iter i n % 2) ∧
    T10Iter j (n + 5 * 2 ^ j) % 2 ≠ T10Iter j n % 2 := by
  have h := T10_shift_five_mul_two_pow j n 1
  simp only [Nat.mul_one] at h
  refine ⟨h.1, h.2, ?_⟩
  rw [h.1]
  have hodd : (5 * T10CycleD j n) % 2 = 1 := by
    rw [Nat.mul_mod, T10CycleD_odd j n]
  omega

/-- Act IV companion result (Complete Constructive Mod-`5 · 2^k` Decimal Terras Coding Bijection):
    for every horizon `k : Nat`:
    1. Injectivity: starting chart `n % 5` plus the `k`-step parity vector uniquely determines
       `n % (5 · 2^k)`.
    2. Constructive Surjectivity: every starting chart `c < 5` and `k`-bit parity vector
       `w : Nat → Bool` is realized by an explicit residue `n < 5 · 2^k`. -/
public theorem decimal_coding_bijective_mod_5_pow2 (k : Nat) :
    (∀ n1 n2 : Nat,
      n1 % 5 = n2 % 5 →
      (∀ j : Nat, j < k → T10Iter j n1 % 2 = T10Iter j n2 % 2) →
      n1 % (5 * 2 ^ k) = n2 % (5 * 2 ^ k)) ∧
    (∀ c : Nat, c < 5 → ∀ w : Nat → Bool,
      ∃ n : Nat, n < 5 * 2 ^ k ∧ n % 5 = c ∧
        ∀ j : Nat, j < k → (T10Iter j n % 2 == 1) = w j) := by
  constructor
  · induction k with
    | zero =>
      intro n1 n2 h5 _
      simpa using h5
    | succ k ih =>
      intro n1 n2 h5 hpar
      have hprev : n1 % (5 * 2 ^ k) = n2 % (5 * 2 ^ k) :=
        ih n1 n2 h5 (fun j hj => hpar j (Nat.lt_succ_of_lt hj))
      let M := 5 * 2 ^ k
      let r := n1 % M
      let q1 := n1 / M
      let q2 := n2 / M
      have hM_pos : 0 < M := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      have hr_lt : r < M := Nat.mod_lt n1 hM_pos
      have hn1 : n1 = r + M * q1 := by
        have h1 := (Nat.div_add_mod n1 M).symm
        dsimp only [r, q1]; omega
      have hn2 : n2 = r + M * q2 := by
        have h2 := (Nat.div_add_mod n2 M).symm
        dsimp only [r, q2, M] at h2 ⊢
        rw [hprev]; omega
      have hsh1 := (T10_shift_five_mul_two_pow k r q1).1
      have hsh2 := (T10_shift_five_mul_two_pow k r q2).1
      have hk_eq : T10Iter k n1 % 2 = T10Iter k n2 % 2 := hpar k (Nat.lt_succ_self k)
      rw [hn1, hn2] at hk_eq
      change T10Iter k (r + 5 * 2 ^ k * q1) % 2 = T10Iter k (r + 5 * 2 ^ k * q2) % 2 at hk_eq
      rw [hsh1, hsh2] at hk_eq
      have hodd5 : (5 * T10CycleD k r) % 2 = 1 := by
        rw [Nat.mul_mod, T10CycleD_odd k r]
      have hq1m : (T10Iter k r + 5 * T10CycleD k r * q1) % 2 =
          (T10Iter k r % 2 + q1 % 2) % 2 := by
        rw [Nat.add_mod, Nat.mul_mod (5 * T10CycleD k r) q1 2, hodd5, Nat.one_mul, Nat.mod_mod]
      have hq2m : (T10Iter k r + 5 * T10CycleD k r * q2) % 2 =
          (T10Iter k r % 2 + q2 % 2) % 2 := by
        rw [Nat.add_mod, Nat.mul_mod (5 * T10CycleD k r) q2 2, hodd5, Nat.one_mul, Nat.mod_mod]
      rw [hq1m, hq2m] at hk_eq
      have hq_mod : q1 % 2 = q2 % 2 := by omega
      have hM2 : 5 * 2 ^ (k + 1) = M * 2 := by
        dsimp only [M]; rw [Nat.pow_succ, Nat.mul_assoc]
      have hn1_split : n1 = (r + M * (q1 % 2)) + (M * 2) * (q1 / 2) := by
        have hq1_div : q1 = 2 * (q1 / 2) + q1 % 2 := (Nat.div_add_mod q1 2).symm
        calc n1 = r + M * (2 * (q1 / 2) + q1 % 2) := by rw [hn1, ← hq1_div]
          _ = r + (M * (2 * (q1 / 2)) + M * (q1 % 2)) := by rw [Nat.mul_add]
          _ = (r + M * (q1 % 2)) + (M * 2) * (q1 / 2) := by
              have : M * (2 * (q1 / 2)) = (M * 2) * (q1 / 2) := (Nat.mul_assoc M 2 (q1 / 2)).symm
              rw [this]; omega
      have hn2_split : n2 = (r + M * (q2 % 2)) + (M * 2) * (q2 / 2) := by
        have hq2_div : q2 = 2 * (q2 / 2) + q2 % 2 := (Nat.div_add_mod q2 2).symm
        calc n2 = r + M * (2 * (q2 / 2) + q2 % 2) := by rw [hn2, ← hq2_div]
          _ = r + (M * (2 * (q2 / 2)) + M * (q2 % 2)) := by rw [Nat.mul_add]
          _ = (r + M * (q2 % 2)) + (M * 2) * (q2 / 2) := by
              have : M * (2 * (q2 / 2)) = (M * 2) * (q2 / 2) := (Nat.mul_assoc M 2 (q2 / 2)).symm
              rw [this]; omega
      rw [hM2, hn1_split, hn2_split, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, hq_mod]
  · induction k with
    | zero =>
      intro c hc w
      refine ⟨c, by simpa using hc, Nat.mod_eq_of_lt hc, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro c hc w
      rcases ih c hc w with ⟨n0, hn0_lt, hn0_5, hn0_w⟩
      have hpow2 : 5 * 2 ^ (k + 1) = 5 * 2 ^ k + 5 * 2 ^ k := by
        rw [Nat.pow_succ]; omega
      by_cases hmatch : (T10Iter k n0 % 2 == 1) = w k
      · refine ⟨n0, by omega, hn0_5, ?_⟩
        intro j hj
        by_cases hjk : j < k
        · exact hn0_w j hjk
        · have heq : j = k := by omega
          subst heq; exact hmatch
      · refine ⟨n0 + 5 * 2 ^ k, by omega, ?_, ?_⟩
        · have h5mul : (n0 + 5 * 2 ^ k) % 5 = n0 % 5 := by omega
          rw [h5mul, hn0_5]
        · intro j hj
          have hflip := T10_sibling_parity_flip k n0
          by_cases hjk : j < k
          · rw [hflip.2.1 j hjk]; exact hn0_w j hjk
          · have heq : j = k := by omega
            rw [heq]
            have hne := hflip.2.2
            cases hwk : w k with
            | true =>
              rw [hwk] at hmatch
              have h0 : T10Iter k n0 % 2 = 0 := by
                cases hm : T10Iter k n0 % 2 with
                | zero => rfl
                | succ m =>
                  have hm1 : T10Iter k n0 % 2 = 1 := by omega
                  simp [hm1] at hmatch
              have h1 : T10Iter k (n0 + 5 * 2 ^ k) % 2 = 1 := by omega
              simp [h1]
            | false =>
              rw [hwk] at hmatch
              have h1 : T10Iter k n0 % 2 = 1 := by
                cases hm : T10Iter k n0 % 2 with
                | zero => simp [hm] at hmatch
                | succ m => omega
              have h0 : T10Iter k (n0 + 5 * 2 ^ k) % 2 = 0 := by omega
              simp [h0]

/-- Act IV companion result (Carry-Induced Multiplier Non-Uniqueness):
    from chart `0` (`% 5 = 0`), inputs `10` (3-step parity `0, 1, 1`) and `55`
    (3-step parity `1, 0, 1`) both take two odd steps in three iterates yet produce
    distinct odd multipliers `T10CycleD 3 10 = 15 ≠ 45 = T10CycleD 3 55`. -/
public theorem decimal_two_odd_product_nonunique :
    10 % 5 = 0 ∧ 55 % 5 = 0 ∧
    (T10Iter 0 10 % 2 = 0 ∧ T10Iter 1 10 % 2 = 1 ∧ T10Iter 2 10 % 2 = 1) ∧
    (T10Iter 0 55 % 2 = 1 ∧ T10Iter 1 55 % 2 = 0 ∧ T10Iter 2 55 % 2 = 1) ∧
    T10CycleD 3 10 = 15 ∧ T10CycleD 3 55 = 45 ∧ T10CycleD 3 10 ≠ T10CycleD 3 55 := by
  decide

/-- Act IV companion result (5-Chart Automaton Strong Connectivity in `≤ 3` Steps):
    for every pair of mod-5 charts `c1, c2 : Fin 5`, there exist `n < 40` with `n % 5 = c1`
    and `k ≤ 3` such that `T10Iter k n % 5 = c2`. -/
public theorem decimal_charts_strongly_connected :
    ∀ c1 c2 : Fin 5, ∃ n : Fin 40, n.val % 5 = c1.val ∧
      ∃ k : Fin 4, T10Iter k.val n.val % 5 = c2.val := by
  decide

end OuroborosCollatz
