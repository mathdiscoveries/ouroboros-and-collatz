/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Palomar Comparator Challenge Surface (`Challenge`)

Standalone, zero-import frozen problem definitions and 46 comparator-spec theorem
signatures spanning all six acts of the unified Ouroboros and Collatz
synthesis. Every definition and theorem signature matches `Solution.lean`
(`OuroborosCollatz`) byte-for-byte.

Generated and checked by AI systems.
-/

@[expose] public section

namespace OuroborosCollatz

public def fBase (b n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (n % b) * n + 1

public def fBaseIter (b : Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => fBaseIter b k (fBase b n)

public def collatzShortcut (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

public def collatzIter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => collatzIter k (collatzShortcut n)

public def T10 (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else ((n % 10) * n + 1) / 2

public def T10Iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T10Iter k (T10 n)

public def collatzCycleD : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, x => (if x % 2 = 0 then 1 else 3) * collatzCycleD k (collatzShortcut x)

public def collatzCycleB : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x =>
      (if x % 2 = 0 then 0 else collatzCycleD k (collatzShortcut x)) +
        2 * collatzCycleB k (collatzShortcut x)

public def T10CycleD : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, x => (if x % 2 = 0 then 1 else x % 10) * T10CycleD k (T10 x)

public def T10CycleB : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x =>
      (if x % 2 = 0 then 0 else T10CycleD k (T10 x)) +
        2 * T10CycleB k (T10 x)

public def orbitDigitCount (d : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | S + 1, x => (if x % 10 = d then 1 else 0) + orbitDigitCount d S (T10 x)

public def T10c (c n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else ((n % 10) * n + c) / 2

public def T10cIter (c : Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T10cIter c k (T10c c n)

public def T3c (c n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + c) / 2

public def T3cIter (c : Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T3cIter c k (T3c c n)

public def T3m1 (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n - 1) / 2

public def T3m1Iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T3m1Iter k (T3m1 n)

public def CollatzConjecture : Prop :=
  ∀ y : Nat, y ≥ 1 → ∃ k : Nat, collatzIter k y = 1

public def Base4AttractionConjecture : Prop :=
  ∀ n : Nat, n ≥ 1 → ∃ k : Nat, fBaseIter 4 k n = 1 ∨ fBaseIter 4 k n = 3

public def OuroborosConjecture : Prop :=
  ∀ n : Nat, n ≥ 1 → ∃ k : Nat, fBaseIter 10 k n = 1 ∨ fBaseIter 10 k n = 5

public def isActiveMod15 (n : Nat) : Bool :=
  match n % 15 with
  | 3 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 => true
  | _ => false

public def inBipartiteSkeleton (n : Nat) : Bool :=
  n % 5 == 0 || n % 5 == 1

public def spineT (t0 : Nat) : Nat → Nat
  | 0 => t0
  | j + 1 => (3 * spineT t0 j) / 2

public def spineS (t0 j : Nat) : Nat :=
  1680 * spineT t0 j + 1365

public def witnessC : Nat :=
  19 * (2 ^ 86 - 15 ^ 22)

public def witnessU0 : Nat :=
  19 * 4 * 15 ^ 21

public def witnessX0 : Nat :=
  15 * witnessU0 + 5 * witnessC

public def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, g => sumNat n g + g n

public def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, g => sumInt n g + g n

public def bucketCount (N : Nat) (g : Nat → Nat) (b : Nat) : Nat :=
  sumNat N (fun x => if g x = b then 1 else 0)

public def prodRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | m + 1, g => prodRange m g * g m

public def oddProd : Nat → Nat
  | 0 => 1
  | m + 1 => oddProd m * (2 * m + 1)

public def ConfinedMod15 (x : Nat) : Prop :=
  ∀ k : Nat, isActiveMod15 (T10Iter k x) = false

public def OddIteratesIn012 (x : Nat) : Prop :=
  ∀ k : Nat, T10Iter k x % 2 = 1 →
    T10Iter k x % 15 = 0 ∨ T10Iter k x % 15 = 1 ∨ T10Iter k x % 15 = 2

public def ReachesOneT10 (x : Nat) : Prop :=
  ∃ k : Nat, T10Iter k x = 1

public def HasCountAtLeast (S : Nat → Prop) (X m : Nat) : Prop :=
  ∃ L : List Nat, L.Nodup ∧ (∀ x ∈ L, 1 ≤ x ∧ x ≤ X ∧ S x) ∧ m ≤ L.length

public def HasDensityZero (S : Nat → Prop) : Prop :=
  ∀ (num den : Nat), 0 < num → 0 < den →
    ∃ X0 : Nat, ∀ X : Nat, X0 ≤ X → ∀ m : Nat, HasCountAtLeast S X m → den * m ≤ num * X

public def chartReturnF (w : Nat) : Option Nat :=
  if w % 2 = 1 then some ((w + 1) / 2)
  else if w % 8 = 0 then some (9 * w / 8)
  else if w % 16 = 4 then some ((w + 12) / 16)
  else none

public def chartReturnFIter : Nat → Nat → Option Nat
  | 0, w => some w
  | k + 1, w =>
      match chartReturnF w with
      | none => none
      | some w' => chartReturnFIter k w'

public inductive InW1 : Nat → Prop
  | one : InW1 1
  | oddLift {u : Nat} : InW1 u → InW1 (2 * u - 1)
  | evenLift {u : Nat} : InW1 u → InW1 (16 * u - 12)

public def oddDig5 (s : Nat) : Nat :=
  match s % 5 with
  | 0 => 5
  | 1 => 1
  | 2 => 7
  | 3 => 3
  | _ => 9

public def pi5Num (s : Nat) : Nat :=
  match s % 5 with
  | 0 => 5
  | 1 => 3
  | 2 => 1
  | 3 => 4
  | _ => 2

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

public def stage1Vec (s : Nat) : Nat :=
  match s % 5 with
  | 0 => 1000000
  | 1 => 837748
  | 2 => 965453
  | 3 => 964025
  | _ => 944908

public def stage1H (s : Nat) : Nat :=
  match s % 5 with
  | 0 => 110604654
  | 1 => 92658807
  | 2 => 114775049
  | 3 => 104561075
  | _ => 117992222

public def stage1Step (v : Fin 5 → Nat) (s : Fin 5) : Nat :=
  stage1H 1 * v ⟨(s.val * 3) % 5, Nat.mod_lt _ (Nat.succ_pos 4)⟩ +
    stage1H s.val * v ⟨((oddDig5 s.val * s.val + 1) * 3) % 5, Nat.mod_lt _ (Nat.succ_pos 4)⟩

public def stage1Iter : Nat → (Fin 5 → Nat) → (Fin 5 → Nat)
  | 0, v => v
  | k + 1, v => stage1Step (stage1Iter k v)

public def cwVec (r : Nat) : Nat :=
  match r % 15 with
  | 0 => 2100
  | 1 => 10000
  | 2 => 3800
  | 4 => 1
  | 8 => 1
  | _ => 0

public def syracMod15 (r v : Nat) : Nat :=
  ((oddDig5 r * r + 1) * (8 ^ v)) % 15

public def syracRow15 (r : Nat) : Nat :=
  8 * cwVec (syracMod15 r 1) +
  4 * cwVec (syracMod15 r 2) +
  2 * cwVec (syracMod15 r 3) +
  1 * cwVec (syracMod15 r 4)

public def balD (n3 n7 n9 : Nat) : Nat :=
  15 ^ n3 * 35 ^ n7 * 9 ^ n9

public theorem base4_iter_eq_collatz (k y : Nat) :
    fBaseIter 4 (2 * k) (2 * y + 1) = 2 * collatzIter k y + 1 := sorry

public theorem base4_no_odd_gt1_reaches_one (k y : Nat) (hy : y ≥ 1) :
    fBaseIter 4 k (2 * y + 1) ≠ 1 := sorry

public theorem base4_attracts_1_3_iff_collatz :
    Base4AttractionConjecture ↔ CollatzConjecture := sorry

public theorem base2_universal : ∀ n : Nat, n ≥ 1 → ∃ k : Nat, fBaseIter 2 k n = 1 := sorry

public theorem base5_universal : ∀ n : Nat, n ≥ 1 → ∃ k : Nat, fBaseIter 5 k n = 1 := sorry

public theorem mod4_single_halving (b n : Nat) (hb : b % 4 = 0) (hn : n % 2 = 1) :
    fBase b n % 4 = 2 := sorry

public theorem odd_base_trapdoor (b m : Nat) (hb : b % 2 = 1) (hm : m % 2 = 1) :
    fBase b (b * m) = 1 := sorry

public theorem even_base_uniform_drift_positive (k : Nat) :
    (k ≥ 2 →
      oddProd (2 * k) > 2 ^ (2 * k) ∧
      ∀ x : Nat → Nat, (∀ j, j < 2 * k → x j ≥ 1 ∧ x j % (4 * k) = 2 * j + 1) →
        prodRange (2 * k) (fun j => fBaseIter (4 * k) 2 (x j)) > prodRange (2 * k) x) ∧
    (k ≥ 3 →
      oddProd (2 * k + 1) > 4 ^ (2 * k + 1) ∧
      ∀ x : Nat → Nat, (∀ j, j < 2 * k + 1 → x j ≥ 1 ∧ x j % (4 * k + 2) = 2 * j + 1) →
        prodRange (2 * k + 1) (fun j => fBase (4 * k + 2) (x j)) >
          4 ^ (2 * k + 1) * prodRange (2 * k + 1) x) := sorry

public theorem loops_close_exact :
    fBaseIter 4 2 1 = 1 ∧
    fBaseIter 4 4 3 = 3 ∧
    fBaseIter 10 2 1 = 1 ∧
    fBaseIter 10 6 5 = 5 ∧
    T10Iter 1 1 = 1 ∧
    T10Iter 4 5 = 5 := sorry

public theorem base10_infinite_odd_in_B1 (k : Nat) (hk : k ≥ 1) :
    (2 ^ (4 * k + 1) - 1) % 2 = 1 ∧
    2 ^ (4 * k + 1) - 1 > 1 ∧
    fBaseIter 10 (4 * k + 2) (2 ^ (4 * k + 1) - 1) = 1 := sorry

public theorem T10_mod15_eq_mod30 (x : Nat) :
    T10 x % 15 = T10 (x % 30) % 15 := sorry

public theorem T10_active_invariant (x : Nat) (h : isActiveMod15 x = true) :
    isActiveMod15 (T10 x) = true := sorry

public theorem T10Iter_active_invariant (k x : Nat) (h : isActiveMod15 x = true) :
    isActiveMod15 (T10Iter k x) = true := sorry

public theorem active_never_reaches_one (k x : Nat) (h : T10Iter k x = 1) :
    isActiveMod15 x = false := sorry

public theorem bipartite_entry_le3 (x : Nat) :
    ∃ k : Nat, k ≤ 3 ∧ inBipartiteSkeleton (T10Iter k x) = true := sorry

public theorem digit9_landing_and_exit_door_195 (k : Nat) :
    T10 (10 * k + 9) = 5 * (9 * (k + 1)) - 4 ∧
    195 % 5 = 0 ∧
    T10Iter 10 195 = 1 := sorry

public theorem chartReturnF_mod3_sterile (k w : Nat) (hmod : w % 3 ≠ 1) :
    chartReturnFIter k w ≠ some 1 := sorry

public theorem chartReturnF_is_T10_first_return (w : Nat) (hw : 1 ≤ w) :
    match chartReturnF w with
    | some w' =>
        ∃ k : Nat, 1 ≤ k ∧ k ≤ 4 ∧
          (∀ j : Nat, 1 ≤ j → j < k → inBipartiteSkeleton (T10Iter j (5 * w - 4)) = false) ∧
          T10Iter k (5 * w - 4) = 5 * w' - 4
    | none =>
        ∃ k : Nat, 1 ≤ k ∧ k ≤ 4 ∧
          (∀ j : Nat, 1 ≤ j → j < k → inBipartiteSkeleton (T10Iter j (5 * w - 4)) = false) ∧
          T10Iter k (5 * w - 4) % 5 = 0 := sorry

public theorem inW1_iff_reaches_one (w : Nat) (hw : 1 ≤ w) :
    InW1 w ↔ ∃ k : Nat, chartReturnFIter k w = some 1 := sorry

public theorem unique_minimal_exit_door_195 :
    InW1 13 ∧
    (39 % 16 = 7 ∧ (5 * 39 + 13) / 16 = 13 ∧ 5 * 39 = 195) ∧
    (T10Iter 4 195 = 61 ∧ T10Iter 10 195 = 1) ∧
    (∀ w : Nat, InW1 w → w % 5 = 3 → 13 ≤ w) ∧
    (∀ m : Nat, m % 16 = 7 → InW1 ((5 * m + 13) / 16) → 39 ≤ m ∧ 195 ≤ 5 * m) := sorry

public theorem ouroboros_conjecture_iff_T10_attracts_1_5 :
    OuroborosConjecture ↔
      ∀ n : Nat, n ≥ 1 → ∃ k : Nat, T10Iter k n = 1 ∨ T10Iter k n = 5 := sorry

public theorem confinedMod15_iff_oddIteratesIn012 (x : Nat) (hx : 0 < x) :
    ConfinedMod15 x ↔ OddIteratesIn012 x := sorry

public theorem decimal_density_zero_P1_and_confined :
    HasDensityZero ConfinedMod15 ∧ HasDensityZero ReachesOneT10 := sorry

public theorem T10_mod5_exact_index (n : Nat) :
    (n % 2 = 0 → T10 n % 5 = (n % 5 * 3) % 5) ∧
    (n % 2 = 1 → n % 10 = oddDig5 (n % 5) ∧
      T10 n % 5 = ((oddDig5 (n % 5) * (n % 5) + 1) * 3) % 5) := sorry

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
          acc + e1 + e2) 0)) := sorry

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
      (2 * 100000000 * 996423) ^ k * stage1Vec s.val) := sorry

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
    (v3 ≠ 0 → wOdd0 * v1 = wEven * v0) := sorry

public theorem Tc_scale_conjugacy (c n : Nat) (hc : c % 10 = 1) :
    T10c c (c * n) = c * T10 n := sorry

public theorem Tc_extra_cycles :
    (T10cIter 21 6 1 = 1 ∧ ∀ k, 0 < k → k < 6 → T10cIter 21 k 1 ≠ 1) ∧
    (T10cIter 21 4 9 = 9 ∧ ∀ k, 0 < k → k < 4 → T10cIter 21 k 9 ≠ 9) ∧
    (T10cIter 31 5 1 = 1 ∧ ∀ k, 0 < k → k < 5 → T10cIter 31 k 1 ≠ 1) ∧
    (T10cIter 31 7 5 = 5 ∧ ∀ k, 0 < k → k < 7 → T10cIter 31 k 5 ≠ 5) := sorry

public theorem collatz_wielandt_inactive_spectral_radius_lt_56_100 :
    ∀ r : Fin 15, isActiveMod15 r.val = false →
      100 * syracRow15 r.val < 56 * 15 * cwVec r.val := sorry

public theorem T10_shift_five_mul_two_pow (k : Nat) :
    ∀ n q : Nat,
      T10Iter k (n + 5 * 2 ^ k * q) = T10Iter k n + 5 * T10CycleD k n * q ∧
      (∀ j : Nat, j < k → T10Iter j (n + 5 * 2 ^ k * q) % 2 = T10Iter j n % 2) := sorry

public theorem T10_sibling_parity_flip (j n : Nat) :
    T10Iter j (n + 5 * 2 ^ j) = T10Iter j n + 5 * T10CycleD j n ∧
    (∀ i : Nat, i < j → T10Iter i (n + 5 * 2 ^ j) % 2 = T10Iter i n % 2) ∧
    T10Iter j (n + 5 * 2 ^ j) % 2 ≠ T10Iter j n % 2 := sorry

public theorem decimal_coding_bijective_mod_5_pow2 (k : Nat) :
    (∀ n1 n2 : Nat,
      n1 % 5 = n2 % 5 →
      (∀ j : Nat, j < k → T10Iter j n1 % 2 = T10Iter j n2 % 2) →
      n1 % (5 * 2 ^ k) = n2 % (5 * 2 ^ k)) ∧
    (∀ c : Nat, c < 5 → ∀ w : Nat → Bool,
      ∃ n : Nat, n < 5 * 2 ^ k ∧ n % 5 = c ∧
        ∀ j : Nat, j < k → (T10Iter j n % 2 == 1) = w j) := sorry

public theorem decimal_two_odd_product_nonunique :
    10 % 5 = 0 ∧ 55 % 5 = 0 ∧
    (T10Iter 0 10 % 2 = 0 ∧ T10Iter 1 10 % 2 = 1 ∧ T10Iter 2 10 % 2 = 1) ∧
    (T10Iter 0 55 % 2 = 1 ∧ T10Iter 1 55 % 2 = 0 ∧ T10Iter 2 55 % 2 = 1) ∧
    T10CycleD 3 10 = 15 ∧ T10CycleD 3 55 = 45 ∧ T10CycleD 3 10 ≠ T10CycleD 3 55 := sorry

public theorem decimal_charts_strongly_connected :
    ∀ c1 c2 : Fin 5, ∃ n : Fin 40, n.val % 5 = c1.val ∧
      ∃ k : Fin 4, T10Iter k.val n.val % 5 = c2.val := sorry

public theorem decimal_unit_gap_classification (S n3 n7 n9 : Nat) (hS : S ≥ 1) :
    (balD n3 n7 n9 < 2 ^ S ∧ 2 ^ S - balD n3 n7 n9 = 1) ↔
      (S = 1 ∧ n3 = 0 ∧ n7 = 0 ∧ n9 = 0) ∨ (S = 4 ∧ n3 = 1 ∧ n7 = 0 ∧ n9 = 0) := sorry

public theorem decimal_gap_ge_7 (S n3 n7 n9 : Nat)
    (hD : balD n3 n7 n9 > 1) (hQ : 2 ^ S - balD n3 n7 n9 > 1) :
    2 ^ S - balD n3 n7 n9 ≥ 7 := sorry

public theorem five_test_a_controls :
    (T3m1Iter 3 5 = 5 ∧ ∀ k, 0 < k → k < 3 → T3m1Iter k 5 ≠ 5) ∧
    (T3cIter 5 5 23 = 23 ∧ ∀ k, 0 < k → k < 5 → T3cIter 5 k 23 ≠ 23) ∧
    (T10cIter 391 5 119 = 119 ∧ ∀ k, 0 < k → k < 5 → T10cIter 391 k 119 ≠ 119) ∧
    (T10cIter 11 17 95 = 95 ∧ ∀ k, 0 < k → k < 17 → T10cIter 11 k 95 ≠ 95) ∧
    (T10cIter 161 11 5299 = 5299 ∧ ∀ k, 0 < k → k < 11 → T10cIter 161 k 5299 ≠ 5299) := sorry

public theorem cycle_linear_balance_exact :
    (∀ k x : Nat, 2 ^ k * collatzIter k x = collatzCycleD k x * x + collatzCycleB k x) ∧
    (∀ k x : Nat, 2 ^ k * T10Iter k x = T10CycleD k x * x + T10CycleB k x) ∧
    (∀ k x : Nat, x ≥ 1 → collatzIter k x = x →
      collatzCycleD k x ≤ 2 ^ k ∧ (2 ^ k - collatzCycleD k x) * x = collatzCycleB k x) ∧
    (∀ k x : Nat, x ≥ 1 → T10Iter k x = x →
      T10CycleD k x ≤ 2 ^ k ∧ (2 ^ k - T10CycleD k x) * x = T10CycleB k x) := sorry

public theorem periodic_K5_eq (x S : Nat) (hper : T10Iter S x = x) :
    orbitDigitCount 5 S x = orbitDigitCount 3 S x + orbitDigitCount 7 S x ∧
    T10CycleD S x = balD (orbitDigitCount 3 S x) (orbitDigitCount 7 S x) (orbitDigitCount 9 S x) := sorry

public theorem periodic_orbit_gap_dichotomy (x S : Nat) (hx : 2 ≤ x) (hS : 1 ≤ S)
    (hper : T10Iter S x = x) :
    (S = 4 ∧ (x = 5 ∨ x = 13 ∨ x = 20 ∨ x = 10) ∧ 2 ^ S - T10CycleD S x = 1) ∨
    (T10CycleD S x < 2 ^ S ∧ 7 ≤ 2 ^ S - T10CycleD S x) := sorry

public theorem wall1_shared_escaping_spine (t0 j : Nat) (ht : t0 ≥ 2) :
    spineS t0 j % 105 = 0 ∧
    (∀ n : Nat, n % 2 = 1 → collatzShortcut n ≠ spineS t0 j ∧ T10 n ≠ spineS t0 j) ∧
    6 * spineS t0 j ≤ 5 * spineS t0 (j + 1) := sorry

public theorem wall2_self_collision_floor (B : Nat) (c : Nat → Nat) :
    (sumNat B c * sumNat B c ≤ B * sumNat B (fun i => c i * c i)) ∧
    (∀ (N : Nat) (g : Nat → Nat), (∀ x, x < N → g x < B) →
      sumNat B (bucketCount N g) = N ∧
      N * N ≤ B * sumNat B (fun b => bucketCount N g b * bucketCount N g b)) := sorry

public theorem wall3_fourier_parseval_barrier (q : Nat) (ind : Nat → Nat)
    (hind : ∀ r, r < q → ind r = 0 ∨ ind r = 1)
    (hw_pos : 0 < sumNat q ind) (hw_lt : sumNat q ind < q) :
    sumNat q (fun r => ind r * ind r) = sumNat q ind ∧
    q * sumNat q (fun r => ind r * ind r) - sumNat q ind * sumNat q ind =
      sumNat q ind * (q - sumNat q ind) ∧
    0 < sumNat q ind * (q - sumNat q ind) ∧
    sumInt q (fun r => ((q : Int) * (ind r : Int) - (sumNat q ind : Int)) *
        ((q : Int) * (ind r : Int) - (sumNat q ind : Int))) =
      (q : Int) * (sumNat q ind : Int) * ((q : Int) - (sumNat q ind : Int)) ∧
    0 < sumInt q (fun r => ((q : Int) * (ind r : Int) - (sumNat q ind : Int)) *
        ((q : Int) * (ind r : Int) - (sumNat q ind : Int))) := sorry

public theorem wall4_padic_blindness (c p k C : Nat) (hcop : Nat.Coprime c p) :
    (p ^ k ∣ c * C) ↔ (p ^ k ∣ C) := sorry

public theorem wall4_period86_witness :
    0 < witnessC ∧
    witnessC % 10 = 1 ∧
    Nat.Coprime witnessC 30 ∧
    (∀ k n : Nat, T10cIter witnessC k (witnessC * n) = witnessC * T10Iter k n) ∧
    (∀ p e k n : Nat, Nat.Coprime witnessC p →
      ((p ^ e ∣ T10cIter witnessC k (witnessC * n)) ↔ (p ^ e ∣ T10Iter k n))) ∧
    witnessX0 = 5928721731147894631481128205 ∧
    T10cIter witnessC 86 witnessX0 = witnessX0 ∧
    (∀ k : Nat, 0 < k → k < 86 → T10cIter witnessC k witnessX0 ≠ witnessX0) := sorry

end OuroborosCollatz
