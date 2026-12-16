/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosCollatz.Defs
public import OuroborosCollatz.Act3MarkovCarry

/-!
# Act VI: The Four Structural Walls (`Act6FourWalls`)

Pure-kernel, zero-Mathlib Lean 4.35.0 proofs of four concrete arithmetic-dynamical
and combinatorial limitation theorems (interpreted at the paper level as structural
walls for specific reverse-tree, collision-counting, Fourier, and `p`-adic
approaches; these Lean theorems do not prove impossibility of universal loop entry
or rule out arbitrary cycle-exclusion arguments):

1. **Wall 1 (`wall1_shared_escaping_spine`):** For every `t₀ ≥ 2` and `j : Nat`,
   the shared odd-predecessor-free growing spine `s_j = 1680 * spineT t0 j + 1365`
   satisfies `105 ∣ s_j`, has **zero odd predecessors under BOTH `T_C` (classical
   `3x+1`) AND `T_10` (decimal Ouroboros)**, and obeys geometric index growth
   `6 * s_j ≤ 5 * s_{j+1}` (growth is along the index sequence `s_j`, not an
   orbit escape claim; for instance `s_0 = 4725` has no odd predecessor yet still
   reaches `1` under `T_C`).
2. **Wall 2 (`wall2_self_collision_floor`):** Exact discrete Cauchy–Schwarz
   self-collision inequality AND finite-map fiber collision-energy floor: for
   every map `g : {0, ..., N-1} → {0, ..., B-1}`, `∑_b bucketCount N g b = N`
   and `N^2 ≤ B * ∑_b (bucketCount N g b)^2`.
3. **Wall 3 (`wall3_fourier_parseval_barrier`):** For any modulus `q ≥ 2` and
   0/1 indicator `ind : Nat → Nat` of size `w = ∑_{r < q} ind r` with `0 < w < q`,
   the exact centered discrete Parseval variance identity over `ℤ/qℤ` satisfies
   `∑_{r < q} (q * ind r - w)^2 = q * w * (q - w) > 0` (interpreted at the paper
   level as a nonzero non-DC Fourier-energy lower bound for every proper nonempty
   residue set).
4. **Wall 4 (`wall4_padic_blindness` & `wall4_period86_witness`):**
   Fixed-prime `p`-adic valuation blindness (`Nat.Coprime c p → (p^k ∣ c * C ↔ p^k ∣ C)`),
   all-`k` dynamical conjugacy `T_c^k(c n) = c * T_10^k(n)` and coprime dynamical `p`-adic
   orbit blindness (`Nat.Coprime witnessC p → (p^e ∣ T_c^k(c n) ↔ p^e ∣ T_10^k(n))`), plus
   the exact 28-digit kernel-verified minimal period-86 cycle witness for the distinct
   coprime offset `witnessC = 19 * (2^86 - 15^22)` (`Nat.Coprime witnessC 30`) at
   `witnessX0 = 5928721731147894631481128205`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace OuroborosCollatz

/-- Composition law for `T10cIter`. -/
private theorem T10cIter_add (c j k n : Nat) :
    T10cIter c (j + k) n = T10cIter c k (T10cIter c j n) := by
  induction j generalizing n with
  | zero => rw [Nat.zero_add]; rfl
  | succ j ih => rw [Nat.succ_add]; exact ih (T10c c n)

/-- Wall 1a (Shared zero-odd-predecessor law): no odd integer `n` maps to a
    multiple of `105` under EITHER classical `3x + 1` (`collatzShortcut`) OR
    decimal Ouroboros (`T10`). -/
private theorem no_odd_predecessor_mul_105_both (n : Nat) (hodd : n % 2 = 1) :
    collatzShortcut n % 105 ≠ 0 ∧ T10 n % 105 ≠ 0 := by
  constructor
  · unfold collatzShortcut
    have hne : n % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    -- (3n + 1)/2 cannot be divisible by 3 (since 2 * ((3n+1)/2) = 3n + 1 ≡ 1 mod 3)!
    have h2 : 2 * ((3 * n + 1) / 2) = 3 * n + 1 := by omega
    omega
  · unfold T10
    have hne : n % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    -- For odd n, d = n % 10 ∈ {1, 3, 5, 7, 9}:
    -- d = 1: n + 1 ≡ 2 (mod 10) -> (n+1)/2 ≡ 1 (mod 5), never 0 mod 5!
    -- d = 3: 3n + 1 ≡ 1 (mod 3) -> (3n+1)/2 never 0 mod 3!
    -- d = 5: 5n + 1 ≡ 1 (mod 5) -> (5n+1)/2 never 0 mod 5!
    -- d = 7: 7n + 1 ≡ 1 (mod 7) -> (7n+1)/2 never 0 mod 7!
    -- d = 9: 9n + 1 ≡ 1 (mod 3) -> (9n+1)/2 never 0 mod 3!
    have hd : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 5 ∨ n % 10 = 7 ∨ n % 10 = 9 := by omega
    rcases hd with h1 | h3 | h5 | h7 | h9
    · rw [h1]; omega
    · rw [h3]; omega
    · rw [h5]; omega
    · rw [h7]; omega
    · rw [h9]; omega

/-- Helper: `spineT t0 j ≥ 2` whenever `t0 ≥ 2`. -/
private theorem spineT_ge2 (t0 j : Nat) (ht : t0 ≥ 2) : spineT t0 j ≥ 2 := by
  induction j with
  | zero => exact ht
  | succ j ih => unfold spineT; omega

/-- Paper Theorem 9 (Wall 1: Shared Odd-Predecessor-Free Growing Spine): for every
    `t0 ≥ 2` and `j`, `s_j = 1680 * spineT t0 j + 1365` is divisible by `105`,
    has zero odd predecessors under BOTH `T_C` and `T_10`, and grows geometrically
    along the index sequence with `6 * s_j ≤ 5 * s_{j+1}` (index growth only,
    not an orbit escape claim). -/
public theorem wall1_shared_escaping_spine (t0 j : Nat) (ht : t0 ≥ 2) :
    spineS t0 j % 105 = 0 ∧
    (∀ n : Nat, n % 2 = 1 → collatzShortcut n ≠ spineS t0 j ∧ T10 n ≠ spineS t0 j) ∧
    6 * spineS t0 j ≤ 5 * spineS t0 (j + 1) := by
  have h105 : spineS t0 j % 105 = 0 := by unfold spineS; omega
  refine ⟨h105, ?_, ?_⟩
  · intro n hodd
    have hboth := no_odd_predecessor_mul_105_both n hodd
    constructor <;> intro heq <;> rw [heq] at hboth <;> omega
  · have ht2 : spineT t0 j ≥ 2 := spineT_ge2 t0 j ht
    have hs0 : spineS t0 j = 1680 * spineT t0 j + 1365 := rfl
    have hs1 : spineS t0 (j + 1) = 1680 * ((3 * spineT t0 j) / 2) + 1365 := rfl
    rw [hs0, hs1]
    omega

/-- Helper: Cauchy–Schwarz step over `Nat`:
    for any `a, b, c, d : Nat`, `a * d + b * c ≤ ...` via `(a*d - b*c)^2 ≥ 0`,
    specifically `2 * x * y ≤ x * x + y * y` in `Nat`. -/
private theorem two_mul_le_sq_add_sq (x y : Nat) : 2 * x * y ≤ x * x + y * y := by
  by_cases h : x ≤ y
  · let d := y - x
    have hy : y = x + d := by omega
    rw [hy]
    have h1 : 2 * x * (x + d) = 2 * (x * x) + 2 * (x * d) := by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
    have h2 : (x + d) * (x + d) = x * x + 2 * (x * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d x]
      omega
    omega
  · let d := x - y
    have hx : x = y + d := by omega
    rw [hx]
    have h1 : 2 * (y + d) * y = 2 * (y * y) + 2 * (y * d) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm d y]
    have h2 : (y + d) * (y + d) = y * y + 2 * (y * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d y]
      omega
    omega

/-- Helper: `2 * (∑ c_i) * a ≤ ∑ c_i^2 + n * a^2` for any `n : Nat`, `c : Nat → Nat`, `a : Nat`. -/
private theorem sum_cross_le (n : Nat) (c : Nat → Nat) (a : Nat) :
    2 * sumNat n c * a ≤ sumNat n (fun i => c i * c i) + n * (a * a) := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    simp only [sumNat]
    have hstep := two_mul_le_sq_add_sq (c n) a
    have h1 : 2 * (sumNat n c + c n) * a = 2 * sumNat n c * a + 2 * c n * a := by
      rw [Nat.mul_add, Nat.add_mul]
    have h2 : (n + 1) * (a * a) = n * (a * a) + a * a := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem sumNat_zero (B : Nat) : sumNat B (fun _ => 0) = 0 := by
  induction B with
  | zero => rfl
  | succ B ih => simp [sumNat, ih]

private theorem sumNat_add (B : Nat) (f g : Nat → Nat) :
    sumNat B (fun i => f i + g i) = sumNat B f + sumNat B g := by
  induction B with
  | zero => rfl
  | succ B ih => simp only [sumNat, ih]; omega

private theorem sumNat_indicator (B k : Nat) (hk : k < B) :
    sumNat B (fun b => if k = b then 1 else 0) = 1 := by
  induction B with
  | zero => omega
  | succ B ih =>
    simp only [sumNat]
    by_cases hkb : k = B
    · subst hkb
      have hzero : sumNat k (fun b => if k = b then 1 else 0) = 0 := by
        have haux : ∀ m, m ≤ k → sumNat m (fun b => if k = b then 1 else 0) = 0 := by
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro hle
            simp only [sumNat]
            have hne : k ≠ m := by omega
            simp only [hne, ↓reduceIte, ihm (by omega)]
        exact haux k (Nat.le_refl k)
      simp [hzero]
    · have hlt : k < B := by omega
      simp only [hkb, ↓reduceIte, ih hlt, Nat.add_zero]

private theorem sum_bucketCount (N B : Nat) (g : Nat → Nat) (hg : ∀ x, x < N → g x < B) :
    sumNat B (bucketCount N g) = N := by
  induction N with
  | zero =>
    unfold bucketCount
    simp only [sumNat]
    exact sumNat_zero B
  | succ N ih =>
    have hsplit : sumNat B (bucketCount (N + 1) g) =
        sumNat B (fun b => bucketCount N g b + (if g N = b then 1 else 0)) := rfl
    rw [hsplit, sumNat_add, ih (fun x hx => hg x (by omega)), sumNat_indicator B (g N) (hg N (by omega))]

private theorem cauchy_schwarz_nat (B : Nat) (c : Nat → Nat) :
    sumNat B c * sumNat B c ≤ B * sumNat B (fun i => c i * c i) := by
  induction B with
  | zero => simp [sumNat]
  | succ B ih =>
    simp only [sumNat]
    have hcross : 2 * sumNat B c * c B ≤
        sumNat B (fun i => c i * c i) + B * (c B * c B) := sum_cross_le B c (c B)
    have hlhs : (sumNat B c + c B) * (sumNat B c + c B) =
        sumNat B c * sumNat B c + 2 * sumNat B c * c B + c B * c B := by
      have h2m : sumNat B c * c B + c B * sumNat B c = 2 * sumNat B c * c B := by
        rw [Nat.mul_comm (c B) (sumNat B c), Nat.two_mul, Nat.add_mul]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    have hrhs : (B + 1) * (sumNat B (fun i => c i * c i) + c B * c B) =
        B * sumNat B (fun i => c i * c i) + sumNat B (fun i => c i * c i) +
        B * (c B * c B) + c B * c B := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
    omega

/-- Act VI companion result (Wall 2: Discrete Self-Collision Floor & Finite-Map
    Fiber Collision-Energy Lower Bound):
    1. For every `B : Nat` and bucket counts `c`, `(∑_{i < B} c i)^2 ≤ B * ∑ (c i)^2`.
    2. For every finite map `g : {0, ..., N-1} → {0, ..., B-1}` (e.g., `N` orbits
       partitioned into `B` parity-word buckets), `∑_{b < B} bucketCount N g b = N`
       and `N^2 ≤ B * ∑_{b < B} (bucketCount N g b)^2`. -/
public theorem wall2_self_collision_floor (B : Nat) (c : Nat → Nat) :
    (sumNat B c * sumNat B c ≤ B * sumNat B (fun i => c i * c i)) ∧
    (∀ (N : Nat) (g : Nat → Nat), (∀ x, x < N → g x < B) →
      sumNat B (bucketCount N g) = N ∧
      N * N ≤ B * sumNat B (fun b => bucketCount N g b * bucketCount N g b)) := by
  refine ⟨cauchy_schwarz_nat B c, ?_⟩
  intro N g hg
  have hsum := sum_bucketCount N B g hg
  refine ⟨hsum, ?_⟩
  have hcs := cauchy_schwarz_nat B (bucketCount N g)
  rw [hsum] at hcs
  exact hcs

private theorem sumInt_parseval_aux (m q w : Nat) (ind : Nat → Nat)
    (hind : ∀ r, r < m → ind r = 0 ∨ ind r = 1) :
    sumInt m (fun r => ((q : Int) * (ind r : Int) - (w : Int)) *
        ((q : Int) * (ind r : Int) - (w : Int))) =
      (q : Int) * (q : Int) * (sumNat m ind : Int) -
      2 * (q : Int) * (w : Int) * (sumNat m ind : Int) +
      (m : Int) * ((w : Int) * (w : Int)) := by
  induction m with
  | zero =>
    simp [sumInt, sumNat]
  | succ m ih =>
    simp only [sumInt, sumNat]
    have ih' := ih (fun r hr => hind r (by omega))
    rw [ih']
    have hm_cast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.natCast_succ m
    have hmul_m : ((m : Int) + 1) * ((w : Int) * (w : Int)) =
        (m : Int) * ((w : Int) * (w : Int)) + (w : Int) * (w : Int) := by
      rw [Int.add_mul, Int.one_mul]
    rcases hind m (by omega) with h0 | h1
    · rw [h0]
      simp only [Nat.add_zero, Int.natCast_zero, Int.mul_zero, Int.zero_sub]
      have hneg : (-(w : Int)) * (-(w : Int)) = (w : Int) * (w : Int) := Int.neg_mul_neg _ _
      rw [hneg, hm_cast, hmul_m]
      omega
    · rw [h1]
      have hs_cast : ((sumNat m ind + 1 : Nat) : Int) = (sumNat m ind : Int) + 1 :=
        Int.natCast_succ _
      have hsq : ((q : Int) - (w : Int)) * ((q : Int) - (w : Int)) =
          (q : Int) * (q : Int) - 2 * (q : Int) * (w : Int) + (w : Int) * (w : Int) := by
        have h1a : ((q : Int) - (w : Int)) * ((q : Int) - (w : Int)) =
            (q : Int) * ((q : Int) - (w : Int)) - (w : Int) * ((q : Int) - (w : Int)) :=
          Int.sub_mul _ _ _
        have h1b : (q : Int) * ((q : Int) - (w : Int)) = (q : Int) * (q : Int) - (q : Int) * (w : Int) :=
          Int.mul_sub _ _ _
        have h1c : (w : Int) * ((q : Int) - (w : Int)) = (w : Int) * (q : Int) - (w : Int) * (w : Int) :=
          Int.mul_sub _ _ _
        have hcomm : (w : Int) * (q : Int) = (q : Int) * (w : Int) := Int.mul_comm _ _
        have h2qw : 2 * (q : Int) * (w : Int) = (q : Int) * (w : Int) + (q : Int) * (w : Int) := by
          rw [Int.mul_assoc, Int.two_mul]
        rw [h1a, h1b, h1c, hcomm, h2qw]
        omega
      have hqq : (q : Int) * (q : Int) * ((sumNat m ind : Int) + 1) =
          (q : Int) * (q : Int) * (sumNat m ind : Int) + (q : Int) * (q : Int) := by
        rw [Int.mul_add, Int.mul_one]
      have h2qws : 2 * (q : Int) * (w : Int) * ((sumNat m ind : Int) + 1) =
          2 * (q : Int) * (w : Int) * (sumNat m ind : Int) + 2 * (q : Int) * (w : Int) := by
        rw [Int.mul_add, Int.mul_one]
      simp only [Int.natCast_one, Int.mul_one]
      rw [hsq, hs_cast, hqq, h2qws, hm_cast, hmul_m]
      omega

/-- Act VI companion result (Wall 3: Exact Centered Discrete Parseval Variance Barrier):
    For any modulus `q ≥ 2` and 0/1 indicator `ind : Nat → Nat` (`ind r ∈ {0, 1}`)
    with `w = sumNat q ind` satisfying `0 < w < q`:
    1. `∑_{r < q} (ind r)^2 = w` and `q * w - w^2 = w * (q - w) > 0`;
    2. Exact centered integer variance identity over `ℤ/qℤ`:
       `∑_{r < q} (q * ind r - w)^2 = q * w * (q - w) > 0` (interpreted at the paper level
       via discrete Parseval as strictly positive non-DC Fourier energy for every proper
       nonempty residue set). -/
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
        ((q : Int) * (ind r : Int) - (sumNat q ind : Int))) := by
  have hsq : ∀ m, (∀ r, r < m → ind r = 0 ∨ ind r = 1) →
      sumNat m (fun r => ind r * ind r) = sumNat m ind := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      simp only [sumNat]
      have ih' := ih (fun r hr => hm r (by omega))
      rw [ih']
      rcases hm m (by omega) with h0 | h1
      · simp [h0]
      · simp [h1]
  have heq := hsq q hind
  have hpar_raw := sumInt_parseval_aux q q (sumNat q ind) ind hind
  have hpar : sumInt q (fun r => ((q : Int) * (ind r : Int) - (sumNat q ind : Int)) *
        ((q : Int) * (ind r : Int) - (sumNat q ind : Int))) =
      (q : Int) * (sumNat q ind : Int) * ((q : Int) - (sumNat q ind : Int)) := by
    rw [hpar_raw]
    have hq2w : (q : Int) * (q : Int) * (sumNat q ind : Int) =
        (q : Int) * (sumNat q ind : Int) * (q : Int) := by
      rw [Int.mul_right_comm]
    have hqw2 : (q : Int) * ((sumNat q ind : Int) * (sumNat q ind : Int)) =
        (q : Int) * (sumNat q ind : Int) * (sumNat q ind : Int) :=
      (Int.mul_assoc _ _ _).symm
    have h2qw2 : 2 * (q : Int) * (sumNat q ind : Int) * (sumNat q ind : Int) =
        (q : Int) * (sumNat q ind : Int) * (sumNat q ind : Int) +
        (q : Int) * (sumNat q ind : Int) * (sumNat q ind : Int) := by
      rw [Int.mul_assoc 2, Int.mul_assoc 2, Int.two_mul]
    have hdist : (q : Int) * (sumNat q ind : Int) * ((q : Int) - (sumNat q ind : Int)) =
        (q : Int) * (sumNat q ind : Int) * (q : Int) -
        (q : Int) * (sumNat q ind : Int) * (sumNat q ind : Int) :=
      Int.mul_sub _ _ _
    rw [hq2w, hqw2, h2qw2, hdist]
    omega
  have hpar_pos : 0 < (q : Int) * (sumNat q ind : Int) * ((q : Int) - (sumNat q ind : Int)) := by
    have hq0 : (0 : Int) < (q : Int) := by omega
    have hw0 : (0 : Int) < (sumNat q ind : Int) := by omega
    have hqw0 : (0 : Int) < (q : Int) - (sumNat q ind : Int) := by omega
    exact Int.mul_pos (Int.mul_pos hq0 hw0) hqw0
  refine ⟨heq, ?_, Nat.mul_pos hw_pos (by omega), hpar, hpar ▸ hpar_pos⟩
  rw [heq]
  have hmul : q * sumNat q ind =
      sumNat q ind * sumNat q ind + sumNat q ind * (q - sumNat q ind) := by
    have h1 : sumNat q ind * sumNat q ind + sumNat q ind * (q - sumNat q ind) =
        sumNat q ind * (sumNat q ind + (q - sumNat q ind)) :=
      (Nat.mul_add _ _ _).symm
    rw [h1, show sumNat q ind + (q - sumNat q ind) = q by omega, Nat.mul_comm]
  omega

/-- Act VI companion result (Wall 4: Fixed-Prime `p`-Adic Valuation Blindness):
    Whenever `Nat.Coprime c p`, `p^k ∣ c * C ↔ p^k ∣ C` for every `k, C : Nat`. -/
public theorem wall4_padic_blindness (c p k C : Nat) (hcop : Nat.Coprime c p) :
    (p ^ k ∣ c * C) ↔ (p ^ k ∣ C) := by
  constructor
  · intro hdvd
    have hcopk : Nat.Coprime (p ^ k) c := (hcop.pow_right k).symm
    exact hcopk.dvd_of_dvd_mul_left hdvd
  · intro hdvd
    exact Nat.dvd_trans hdvd ⟨c, Nat.mul_comm c C⟩

/-- Helper: Exact 2-step block `B_53` under `T10c c` (`c % 10 = 1`):
    `T10cIter c 2 (15 * (4 * m) + 5 * c) = 15 * (15 * m + c) + 5 * c`. -/
private theorem T10c_B53_step (c m : Nat) (hc : c % 10 = 1) :
    T10cIter c 2 (15 * (4 * m) + 5 * c) = 15 * (15 * m + c) + 5 * c := by
  show T10c c (T10c c (15 * (4 * m) + 5 * c)) = 15 * (15 * m + c) + 5 * c
  have h1 : T10c c (15 * (4 * m) + 5 * c) = 150 * m + 13 * c := by
    unfold T10c
    have hodd : (15 * (4 * m) + 5 * c) % 2 ≠ 0 := by omega
    have hm10 : (15 * (4 * m) + 5 * c) % 10 = 5 := by omega
    simp only [hodd, hm10, ↓reduceIte]; omega
  rw [h1]
  unfold T10c
  have hodd2 : (150 * m + 13 * c) % 2 ≠ 0 := by omega
  have hm10_2 : (150 * m + 13 * c) % 10 = 3 := by omega
  simp only [hodd2, hm10_2, ↓reduceIte]; omega

/-- Helper: Exact 4-step block `P` under `T10c c` (`c % 10 = 1`):
    `T10cIter c 4 (15 * (16 * m) + 5 * c) = 15 * (15 * m) + 5 * c`. -/
private theorem T10c_P_step (c m : Nat) (hc : c % 10 = 1) :
    T10cIter c 4 (15 * (16 * m) + 5 * c) = 15 * (15 * m) + 5 * c := by
  show T10c c (T10c c (T10c c (T10c c (15 * (16 * m) + 5 * c)))) = 15 * (15 * m) + 5 * c
  have h1 : T10c c (15 * (16 * m) + 5 * c) = 600 * m + 13 * c := by
    unfold T10c
    have hodd : (15 * (16 * m) + 5 * c) % 2 ≠ 0 := by omega
    have hm10 : (15 * (16 * m) + 5 * c) % 10 = 5 := by omega
    simp only [hodd, hm10, ↓reduceIte]; omega
  have h2 : T10c c (600 * m + 13 * c) = 900 * m + 20 * c := by
    unfold T10c
    have hodd : (600 * m + 13 * c) % 2 ≠ 0 := by omega
    have hm10 : (600 * m + 13 * c) % 10 = 3 := by omega
    simp only [hodd, hm10, ↓reduceIte]; omega
  have h3 : T10c c (900 * m + 20 * c) = 450 * m + 10 * c := by
    unfold T10c
    have hev : (900 * m + 20 * c) % 2 = 0 := by omega
    simp only [hev, ↓reduceIte]; omega
  have h4 : T10c c (450 * m + 10 * c) = 15 * (15 * m) + 5 * c := by
    unfold T10c
    have hev : (450 * m + 10 * c) % 2 = 0 := by omega
    simp only [hev, ↓reduceIte]; omega
  rw [h1, h2, h3, h4]

/-- Exact `k`-fold iteration of block `P` under `T10c c` (`c % 10 = 1`). -/
private theorem T10c_P_iter (c : Nat) (hc : c % 10 = 1) :
    ∀ k m : Nat, T10cIter c (4 * k) (15 * (16 ^ k * m) + 5 * c) = 15 * (15 ^ k * m) + 5 * c
  | 0, m => by simp [T10cIter]
  | k + 1, m => by
    have hstep := T10c_P_step c (16 ^ k * m) hc
    have heq4 : 4 * (k + 1) = 4 + 4 * k := by omega
    have h16 : 16 ^ (k + 1) * m = 16 * (16 ^ k * m) := by
      rw [Nat.pow_succ, Nat.mul_comm (16 ^ k) 16, Nat.mul_assoc]
    have h15a : 15 * (16 ^ k * m) = 16 ^ k * (15 * m) := by
      rw [Nat.mul_left_comm]
    have h15b : 15 ^ k * (15 * m) = 15 ^ (k + 1) * m := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [heq4, T10cIter_add, h16, hstep, h15a, T10c_P_iter c hc k (15 * m), h15b]

private def noHitWall4 (c target : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, cur => (cur != target) && noHitWall4 c target rem (T10c c cur)

private theorem noHitWall4_sound (c target : Nat) :
    ∀ rem cur : Nat, noHitWall4 c target rem cur = true →
      ∀ j : Nat, j < rem → T10cIter c j cur ≠ target
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | rem + 1, cur, hok, 0, _ => by
    unfold noHitWall4 at hok
    have h1 : (cur != target) = true := (Bool.and_eq_true _ _ ▸ hok).1
    intro heq
    rw [show T10cIter c 0 cur = cur from rfl] at heq
    rw [heq] at h1
    simp at h1
  | rem + 1, cur, hok, j + 1, hj => by
    unfold noHitWall4 at hok
    have h2 : noHitWall4 c target rem (T10c c cur) = true := (Bool.and_eq_true _ _ ▸ hok).2
    exact noHitWall4_sound c target rem (T10c c cur) h2 j (Nat.lt_of_succ_lt_succ hj)

private theorem T10cIter_scale_conjugacy (c k n : Nat) (hc : c % 10 = 1) :
    T10cIter c k (c * n) = c * T10Iter k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    show T10cIter c k (T10c c (c * n)) = c * T10Iter k (T10 n)
    rw [Tc_scale_conjugacy c n hc, ih (T10 n)]

/-- Paper Theorem 10 (Wall 4: Dynamical Adelic `p`-Adic Blindness and Minimal Period-86 Witness):
    For `witnessC = 19 * (2^86 - 15^22)` and `witnessX0 = 5928721731147894631481128205`:
    `witnessC > 0`, `witnessC % 10 = 1`, `Nat.Coprime witnessC 30`, exact all-`k`
    scale conjugacy `T_c^k(c n) = c * T_10^k(n)` and dynamical `p`-adic orbit blindness
    `(p^e ∣ T_c^k(c n) ↔ p^e ∣ T_10^k(n))` for every coprime `p` (in particular
    `p = 2, 3, 5`), together with exact closure `T10cIter witnessC 86 witnessX0 = witnessX0`
    and strict minimal period `86` (`∀ k, 0 < k → k < 86 → T10cIter witnessC k witnessX0 ≠ witnessX0`). -/
public theorem wall4_period86_witness :
    0 < witnessC ∧
    witnessC % 10 = 1 ∧
    Nat.Coprime witnessC 30 ∧
    (∀ k n : Nat, T10cIter witnessC k (witnessC * n) = witnessC * T10Iter k n) ∧
    (∀ p e k n : Nat, Nat.Coprime witnessC p →
      ((p ^ e ∣ T10cIter witnessC k (witnessC * n)) ↔ (p ^ e ∣ T10Iter k n))) ∧
    witnessX0 = 5928721731147894631481128205 ∧
    T10cIter witnessC 86 witnessX0 = witnessX0 ∧
    (∀ k : Nat, 0 < k → k < 86 → T10cIter witnessC k witnessX0 ≠ witnessX0) := by
  have hparams : 0 < witnessC ∧ witnessC % 10 = 1 ∧ Nat.Coprime witnessC 30 ∧
      witnessX0 = 5928721731147894631481128205 := by
    decide
  have hconj : ∀ k n : Nat, T10cIter witnessC k (witnessC * n) = witnessC * T10Iter k n :=
    fun k n => T10cIter_scale_conjugacy witnessC k n hparams.2.1
  have hblind : ∀ p e k n : Nat, Nat.Coprime witnessC p →
      ((p ^ e ∣ T10cIter witnessC k (witnessC * n)) ↔ (p ^ e ∣ T10Iter k n)) := by
    intro p e k n hcop
    rw [hconj k n]
    exact wall4_padic_blindness witnessC p e (T10Iter k n) hcop
  have hmin_check : noHitWall4 witnessC witnessX0 85 (T10c witnessC witnessX0) = true := by
    decide
  have hmin : ∀ k : Nat, 0 < k → k < 86 → T10cIter witnessC k witnessX0 ≠ witnessX0 := by
    intro k hk0 hk86
    cases k with
    | zero => omega
    | succ j =>
      exact noHitWall4_sound witnessC witnessX0 85 (T10c witnessC witnessX0) hmin_check j (by omega)
  refine ⟨hparams.1, hparams.2.1, hparams.2.2.1, hconj, hblind, hparams.2.2.2, ?_, hmin⟩
  have hc10 : witnessC % 10 = 1 := hparams.2.1
  have hx0 : witnessX0 = 15 * (4 * (19 * 15 ^ 21)) + 5 * witnessC := by
    unfold witnessX0 witnessU0
    have : 19 * 4 * 15 ^ 21 = 4 * (19 * 15 ^ 21) := by
      rw [Nat.mul_comm 19 4, Nat.mul_assoc]
    rw [this]
  have hbridge : 15 * (19 * 15 ^ 21) + witnessC = 16 ^ 21 * (19 * 4) := by
    decide
  have hB : T10cIter witnessC 2 witnessX0 = 15 * (16 ^ 21 * (19 * 4)) + 5 * witnessC := by
    rw [hx0, T10c_B53_step witnessC (19 * 15 ^ 21) hc10, hbridge]
  have hP := T10c_P_iter witnessC hc10 21 (19 * 4)
  have hback : 15 * (15 ^ 21 * (19 * 4)) + 5 * witnessC = witnessX0 := by
    unfold witnessX0 witnessU0
    rw [Nat.mul_comm (15 ^ 21) (19 * 4)]
  rw [show (86 : Nat) = 2 + 4 * 21 by decide, T10cIter_add, hB, hP, hback]

end OuroborosCollatz
