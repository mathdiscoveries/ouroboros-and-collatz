/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Core Definitions for Unified Ouroboros and Collatz Dynamics (`Defs`)

Zero-Mathlib, pure-kernel Lean 4.35.0 definitions unifying the base-`b`
last-digit Collatz family `f_b`, the classical `3x + 1` Collatz shortcut
`collatzShortcut`, the decimal shortcut `T10` and odd-offset family `T10c`,
exact cycle-balance recurrences, active mod-15 classes, and exact integer
witness parameters for the four structural barriers.

Generated and checked by AI systems.
-/

@[expose] public section

namespace OuroborosCollatz

/-- Raw base-`b` last-digit Collatz map: halve even `n`, multiply odd `n` by
    `n % b` and add `1`. -/
public def fBase (b n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (n % b) * n + 1

/-- Iterated raw base-`b` map `fBase b^[k] n`. -/
public def fBaseIter (b : Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => fBaseIter b k (fBase b n)

/-- Classical Collatz shortcut map `T_C`: `n / 2` (even), `(3n + 1) / 2` (odd). -/
public def collatzShortcut (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iterated classical Collatz shortcut map `T_C^k(n)`. -/
public def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzShortcut n)

/-- Decimal Ouroboros shortcut map `T_{10}`: `n / 2` (even), `((n % 10) * n + 1) / 2` (odd). -/
public def T10 (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else ((n % 10) * n + 1) / 2

/-- Iterated decimal Ouroboros shortcut map `T_{10}^k(n)`. -/
public def T10Iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T10Iter k (T10 n)

/-- Exact `k`-step multiplicative factor `D_k(x)` for `T_C` (`2^k T_C^k(x) = D_k(x) x + B_k(x)`). -/
public def collatzCycleD : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, x => (if x % 2 = 0 then 1 else 3) * collatzCycleD k (collatzShortcut x)

/-- Exact `k`-step additive bias `B_k(x)` for `T_C` (`2^k T_C^k(x) = D_k(x) x + B_k(x)`). -/
public def collatzCycleB : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x =>
      (if x % 2 = 0 then 0 else collatzCycleD k (collatzShortcut x)) +
        2 * collatzCycleB k (collatzShortcut x)

/-- Exact `k`-step multiplicative factor `D_k(x)` for `T_{10}` (`2^k T_{10}^k(x) = D_k(x) x + B_k(x)`). -/
public def T10CycleD : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, x => (if x % 2 = 0 then 1 else x % 10) * T10CycleD k (T10 x)

/-- Exact `k`-step additive bias `B_k(x)` for `T_{10}` (`2^k T_{10}^k(x) = D_k(x) x + B_k(x)`). -/
public def T10CycleB : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x =>
      (if x % 2 = 0 then 0 else T10CycleD k (T10 x)) +
        2 * T10CycleB k (T10 x)

/-- Count of iterates `T10Iter i x` (`0 ≤ i < S`) with last decimal digit `d`. -/
public def orbitDigitCount (d : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | S + 1, x => (if x % 10 = d then 1 else 0) + orbitDigitCount d S (T10 x)

/-- Odd-offset decimal Ouroboros shortcut map `T_c`: `n / 2` (even),
    `((n % 10) * n + c) / 2` (odd). -/
public def T10c (c n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else ((n % 10) * n + c) / 2

/-- Iterated odd-offset decimal Ouroboros shortcut map `T_c^k(n)`. -/
public def T10cIter (c : Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T10cIter c k (T10c c n)

/-- Generalized odd-offset classical Collatz shortcut map `(3n + c) / 2`
    (for `3x + 5`, etc.), with signed variant for `3x - 1`. -/
public def T3c (c n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + c) / 2

/-- Iterated `T3c`. -/
public def T3cIter (c : Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T3cIter c k (T3c c n)

/-- Shortcut `3x - 1` map on positive integers (`(3n - 1) / 2` when odd). -/
public def T3m1 (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n - 1) / 2

/-- Iterated `T3m1`. -/
public def T3m1Iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T3m1Iter k (T3m1 n)

/-- Open Classical Collatz Conjecture: every positive integer reaches `1` under `T_C`. -/
public def CollatzConjecture : Prop :=
  ∀ y : Nat, y ≥ 1 → ∃ k : Nat, collatzIter k y = 1

/-- Open Base-4 Attraction Conjecture: every positive integer reaches `1` or `3` under `f_4`. -/
public def Base4AttractionConjecture : Prop :=
  ∀ n : Nat, n ≥ 1 → ∃ k : Nat, fBaseIter 4 k n = 1 ∨ fBaseIter 4 k n = 3

/-- Open Decimal Ouroboros Conjecture: every positive integer reaches `1` or `5` under `f_{10}`. -/
public def OuroborosConjecture : Prop :=
  ∀ n : Nat, n ≥ 1 → ∃ k : Nat, fBaseIter 10 k n = 1 ∨ fBaseIter 10 k n = 5

/-- Active mod-15 residue set `G = {3, 5, 6, 7, 9, 10, 11, 12, 13, 14} mod 15`
    for decimal Ouroboros. -/
public def isActiveMod15 (n : Nat) : Bool :=
  match n % 15 with
  | 3 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 => true
  | _ => false

/-- Two-chart bipartite skeleton membership: `n ≡ 0` or `1 (mod 5)`. -/
public def inBipartiteSkeleton (n : Nat) : Bool :=
  n % 5 == 0 || n % 5 == 1

/-- Recursive index sequence `t_{j+1} = ⌊3 t_j / 2⌋` for the Wall-1 shared
    odd-predecessor-free spine `s_j = 1680 t_j + 1365`. -/
public def spineT (t0 : Nat) : Nat → Nat
  | 0 => t0
  | j + 1 => (3 * spineT t0 j) / 2

/-- Wall-1 shared odd-predecessor-free spine `s_j = 1680 t_j + 1365`. -/
public def spineS (t0 j : Nat) : Nat :=
  1680 * spineT t0 j + 1365

/-- Explicit Wall-4 coprime shift `c = 19 * (2^86 - 15^22)`. -/
public def witnessC : Nat :=
  19 * (2 ^ 86 - 15 ^ 22)

/-- Explicit Wall-4 starting coordinate `u_0 = 19 * 4 * 15^21`. -/
public def witnessU0 : Nat :=
  19 * 4 * 15 ^ 21

/-- Explicit Wall-4 period-86 cycle start `x_0 = 15 * u_0 + 5 * c`. -/
public def witnessX0 : Nat :=
  15 * witnessU0 + 5 * witnessC

/-- Finite sum `∑_{i=0}^{n-1} g i` on natural numbers. -/
public def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, g => sumNat n g + g n

/-- Finite integer sum `∑_{i=0}^{n-1} g i`. -/
public def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, g => sumInt n g + g n

/-- Fiber multiplicity of bucket `b` under a map `g : Nat → Nat` on `{0, ..., N - 1}`. -/
public def bucketCount (N : Nat) (g : Nat → Nat) (b : Nat) : Nat :=
  sumNat N (fun x => if g x = b then 1 else 0)

/-- Finite product `∏_{j=0}^{m-1} g j` on natural numbers. -/
public def prodRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | m + 1, g => prodRange m g * g m

/-- Odd double-factorial product `∏_{j=0}^{m-1} (2j + 1)` on natural numbers. -/
public def oddProd : Nat → Nat
  | 0 => 1
  | m + 1 => oddProd m * (2 * m + 1)

/-- Every iterate of `x` under `T_10` avoids the active mod-15 basin `G`. -/
public def ConfinedMod15 (x : Nat) : Prop :=
  ∀ k : Nat, isActiveMod15 (T10Iter k x) = false

/-- Every odd iterate of `x` under `T_10` lies in `{0, 1, 2} mod 15`. -/
public def OddIteratesIn012 (x : Nat) : Prop :=
  ∀ k : Nat, T10Iter k x % 2 = 1 →
    T10Iter k x % 15 = 0 ∨ T10Iter k x % 15 = 1 ∨ T10Iter k x % 15 = 2

/-- Predecessor predicate `P(1)` under `T_10`: `x` reaches `1` in finitely many steps. -/
public def ReachesOneT10 (x : Nat) : Prop :=
  ∃ k : Nat, T10Iter k x = 1

/-- Lower bound witness `|S ∩ [1, X]| ≥ m` via a duplicate-free list in `[1, X]`. -/
public def HasCountAtLeast (S : Nat → Prop) (X m : Nat) : Prop :=
  ∃ L : List Nat, L.Nodup ∧ (∀ x ∈ L, 1 ≤ x ∧ x ≤ X ∧ S x) ∧ m ≤ L.length

/-- Unconditional natural density zero: for every `num / den > 0`, eventually `den * m ≤ num * X`. -/
public def HasDensityZero (S : Nat → Prop) : Prop :=
  ∀ (num den : Nat), 0 < num → 0 < den →
    ∃ X0 : Nat, ∀ X : Nat, X0 ≤ X → ∀ m : Nat, HasCountAtLeast S X m → den * m ≤ num * X

/-- Exact three-branch live first-return map `F(w)` on chart `C_1 = {5w - 4 : w ≥ 1}`
    (`none` on exits to `5ℤ`). -/
public def chartReturnF (w : Nat) : Option Nat :=
  if w % 2 = 1 then some ((w + 1) / 2)
  else if w % 8 = 0 then some (9 * w / 8)
  else if w % 16 = 4 then some ((w + 12) / 16)
  else none

/-- `k`-fold iterate of `chartReturnF`. -/
public def chartReturnFIter : Nat → Nat → Option Nat
  | 0, w => some w
  | k + 1, w =>
      match chartReturnF w with
      | none => none
      | some w' => chartReturnFIter k w'

/-- Pure shrinking tree `W_1` in `C_1` chart coordinates `w ≥ 1` (corresponding to orbit
    values `5w - 4 ∈ C_1`), generated from `1` by `u ↦ 2u - 1` and `u ↦ 16u - 12`. -/
public inductive InW1 : Nat → Prop
  | one : InW1 1
  | oddLift {u : Nat} : InW1 u → InW1 (2 * u - 1)
  | evenLift {u : Nat} : InW1 u → InW1 (16 * u - 12)

end OuroborosCollatz
