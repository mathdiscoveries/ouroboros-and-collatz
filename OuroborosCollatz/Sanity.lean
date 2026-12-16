/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosCollatz

/-!
# Closed Sanity Tests and Hypothesis-Satisfiability Checks (`Sanity`)

1. Hypothesis-satisfiability checks (`∃ binders, True`) for every
   hypothesis-bearing compared theorem in `Challenge.lean`.
2. Affirmative (`=`) and negative (`≠`) concrete tests (96 paired checks) covering
   the 48 computational/predicate specification declarations on the `Challenge.lean`
   surface (the 3 open-conjecture `Prop` definitions `CollatzConjecture`,
   `Base4AttractionConjecture`, and `OuroborosConjecture` have no such pairs and are
   covered separately through theorem instantiations and equivalences).
3. Concrete instantiations of headline theorems.

Generated and checked by AI systems.
-/

@[expose] public section

namespace OuroborosCollatz.Sanity

open OuroborosCollatz

/-! ## 1. Hypothesis-Satisfiability Checks (18 required compared theorems) -/

public theorem base4_no_odd_gt1_reaches_one_nonvacuous :
    ∃ (k : Nat), ∃ (y : Nat), ∃ (_ : y ≥ 1), True :=
  ⟨6, 3, by decide, trivial⟩

public theorem base2_universal_nonvacuous :
    ∃ (n : Nat), ∃ (_ : n ≥ 1), True :=
  ⟨7, by decide, trivial⟩

public theorem base5_universal_nonvacuous :
    ∃ (n : Nat), ∃ (_ : n ≥ 1), True :=
  ⟨13, by decide, trivial⟩

public theorem mod4_single_halving_nonvacuous :
    ∃ (b : Nat), ∃ (n : Nat), ∃ (_ : b % 4 = 0), ∃ (_ : n % 2 = 1), True :=
  ⟨8, 19, by decide, by decide, trivial⟩

public theorem odd_base_trapdoor_nonvacuous :
    ∃ (b : Nat), ∃ (m : Nat), ∃ (_ : b % 2 = 1), ∃ (_ : m % 2 = 1), True :=
  ⟨7, 3, by decide, by decide, trivial⟩

public theorem base10_infinite_odd_in_B1_nonvacuous :
    ∃ (k : Nat), ∃ (_ : k ≥ 1), True :=
  ⟨1, by decide, trivial⟩

public theorem T10_active_invariant_nonvacuous :
    ∃ (x : Nat), ∃ (_ : OuroborosCollatz.isActiveMod15 x = true), True :=
  ⟨5, by decide, trivial⟩

public theorem active_never_reaches_one_nonvacuous :
    ∃ (k : Nat), ∃ (x : Nat), ∃ (_ : OuroborosCollatz.T10Iter k x = 1), True :=
  ⟨10, 195, by decide, trivial⟩

public theorem perron_symmetry_exact_nonvacuous :
    ∃ (v0 : Int), ∃ (v1 : Int), ∃ (v3 : Int), ∃ (rho : Int),
    ∃ (wEven : Int), ∃ (wOdd0 : Int),
    ∃ (_ : wEven * v0 + wOdd0 * v3 = rho * v0),
    ∃ (_ : wEven * v3 + wEven * v1 = rho * v1), True :=
  ⟨2, 1, 2, 3, 1, 2, by decide, by decide, trivial⟩

public theorem Tc_scale_conjugacy_nonvacuous :
    ∃ (c : Nat), ∃ (n : Nat), ∃ (_ : c % 10 = 1), True :=
  ⟨11, 7, by decide, trivial⟩

public theorem decimal_unit_gap_classification_nonvacuous :
    ∃ (S : Nat), ∃ (n3 : Nat), ∃ (n7 : Nat), ∃ (n9 : Nat), ∃ (_ : S ≥ 1), True :=
  ⟨4, 1, 0, 0, by decide, trivial⟩

public theorem decimal_gap_ge_7_nonvacuous :
    ∃ (S : Nat), ∃ (n3 : Nat), ∃ (n7 : Nat), ∃ (n9 : Nat),
    ∃ (_ : OuroborosCollatz.balD n3 n7 n9 > 1),
    ∃ (_ : 2 ^ S - OuroborosCollatz.balD n3 n7 n9 > 1), True :=
  ⟨4, 0, 0, 1, by decide, by decide, trivial⟩

public theorem wall1_shared_escaping_spine_nonvacuous :
    ∃ (t0 : Nat), ∃ (j : Nat), ∃ (_ : t0 ≥ 2), True :=
  ⟨2, 0, by decide, trivial⟩

public theorem wall3_fourier_parseval_barrier_nonvacuous :
    ∃ (q : Nat), ∃ (ind : Nat → Nat),
    ∃ (_ : ∀ (r : Nat), r < q → ind r = 0 ∨ ind r = 1),
    ∃ (_ : 0 < OuroborosCollatz.sumNat q ind),
    ∃ (_ : OuroborosCollatz.sumNat q ind < q), True :=
  ⟨5, fun r => if r < 2 then 1 else 0,
    fun r _ => by by_cases h : r < 2 <;> simp [h],
    by decide, by decide, trivial⟩

public theorem wall4_padic_blindness_nonvacuous :
    ∃ (c : Nat), ∃ (p : Nat), ∃ (k : Nat), ∃ (C : Nat),
    ∃ (_ : c.Coprime p), True :=
  ⟨11, 7, 2, 49, by decide, trivial⟩

public theorem chartReturnF_mod3_sterile_nonvacuous :
    ∃ (k : Nat), ∃ (w : Nat), ∃ (_ : w % 3 ≠ 1), True :=
  ⟨5, 9, by decide, trivial⟩

public theorem inW1_iff_reaches_one_nonvacuous :
    ∃ (w : Nat), ∃ (_ : 1 ≤ w), True :=
  ⟨13, by decide, trivial⟩

public theorem confinedMod15_iff_oddIteratesIn012_nonvacuous :
    ∃ (x : Nat), ∃ (_ : 0 < x), True :=
  ⟨1, by decide, trivial⟩

/-! ## 2. Affirmative and Negative Surface Definition Tests -/

public theorem pos_fBase : fBase 10 7 = 50 := rfl
public theorem neg_fBase : fBase 10 7 ≠ 7 := by decide

public theorem pos_fBaseIter : fBaseIter 10 2 1 = 1 := rfl
public theorem neg_fBaseIter : fBaseIter 4 6 7 ≠ 1 := by decide

public theorem pos_collatzShortcut : collatzShortcut 3 = 5 := rfl
public theorem neg_collatzShortcut : collatzShortcut 3 ≠ 3 := by decide

public theorem pos_collatzIter : collatzIter 5 3 = 1 := rfl
public theorem neg_collatzIter : collatzIter 2 3 ≠ 1 := by decide

public theorem pos_T10 : T10 3 = 5 := rfl
public theorem neg_T10 : T10 3 ≠ 3 := by decide

public theorem pos_T10Iter : T10Iter 10 195 = 1 := rfl
public theorem neg_T10Iter : T10Iter 4 5 ≠ 1 := by decide

public theorem pos_isActiveMod15 : isActiveMod15 5 = true := rfl
public theorem neg_isActiveMod15 : isActiveMod15 1 ≠ true := by decide

public theorem pos_inBipartiteSkeleton : inBipartiteSkeleton 195 = true := rfl
public theorem neg_inBipartiteSkeleton : inBipartiteSkeleton 7 ≠ true := by decide

public theorem pos_oddDig5 : oddDig5 2 = 7 := rfl
public theorem neg_oddDig5 : oddDig5 2 ≠ 3 := by decide

public theorem pos_pi5Num : pi5Num 0 = 5 := rfl
public theorem neg_pi5Num : pi5Num 0 ≠ 0 := by decide

public theorem pos_pi15Num : pi15Num 5 = 25 := rfl
public theorem neg_pi15Num : pi15Num 1 ≠ 25 := by decide

public theorem pos_sumNat : sumNat 5 pi5Num = 15 := rfl
public theorem neg_sumNat : sumNat 5 pi5Num ≠ 0 := by decide

public theorem pos_stage1Vec : stage1Vec 0 = 1000000 := rfl
public theorem neg_stage1Vec : stage1Vec 1 ≠ 1000000 := by decide

public theorem pos_stage1H : stage1H 1 = 92658807 := rfl
public theorem neg_stage1H : stage1H 0 ≠ 92658807 := by decide

public theorem pos_T10c : T10c 11 77 = 11 * T10 7 := rfl
public theorem neg_T10c : T10c 11 77 ≠ 77 := by decide

public theorem pos_T10cIter : T10cIter 21 6 1 = 1 := rfl
public theorem neg_T10cIter : T10cIter 21 1 1 ≠ 1 := by decide

public theorem pos_balD : balD 1 0 0 = 15 := rfl
public theorem neg_balD : balD 1 0 0 ≠ 16 := by decide

public theorem pos_T3c : T3c 5 23 = 37 := rfl
public theorem neg_T3c : T3c 5 23 ≠ 23 := by decide

public theorem pos_T3cIter : T3cIter 5 5 23 = 23 := rfl
public theorem neg_T3cIter : T3cIter 5 1 23 ≠ 23 := by decide

public theorem pos_T3m1 : T3m1 5 = 7 := rfl
public theorem neg_T3m1 : T3m1 5 ≠ 5 := by decide

public theorem pos_T3m1Iter : T3m1Iter 3 5 = 5 := rfl
public theorem neg_T3m1Iter : T3m1Iter 1 5 ≠ 5 := by decide

public theorem pos_spineT : spineT 2 1 = 3 := rfl
public theorem neg_spineT : spineT 2 1 ≠ 2 := by decide

public theorem pos_spineS : spineS 2 0 = 4725 := rfl
public theorem neg_spineS : spineS 2 0 ≠ 0 := by decide

public theorem pos_witnessC : witnessC % 10 = 1 := rfl
public theorem neg_witnessC : witnessC ≠ 0 := by decide

public theorem pos_witnessU0 : witnessU0 = 19 * 4 * 15 ^ 21 := rfl
public theorem neg_witnessU0 : witnessU0 ≠ 0 := by decide

public theorem pos_witnessX0 : witnessX0 = 5928721731147894631481128205 := rfl
public theorem neg_witnessX0 : witnessX0 ≠ 0 := by decide

public theorem pos_oddProd : oddProd 4 = 105 := rfl
public theorem neg_oddProd : oddProd 4 ≠ 16 := by decide

public theorem pos_chartReturnF : chartReturnF 13 = some 7 := rfl
public theorem neg_chartReturnF : chartReturnF 13 ≠ none := by decide

public theorem pos_chartReturnFIter : chartReturnFIter 3 13 = some 1 := rfl
public theorem neg_chartReturnFIter : chartReturnFIter 3 9 ≠ some 1 := by decide

public theorem pos_ReachesOneT10 : ReachesOneT10 195 := ⟨10, by decide⟩
public theorem neg_ReachesOneT10 : ¬ ReachesOneT10 5 := fun ⟨k, hk⟩ => by
  have h5 : isActiveMod15 5 = false := active_never_reaches_one k 5 hk
  exact Bool.noConfusion h5

public theorem pos_InW1 : InW1 13 := unique_minimal_exit_door_195.1
public theorem neg_InW1 : ¬ InW1 9 := fun h => by
  have hr := (inW1_iff_reaches_one 9 (by decide)).mp h
  rcases hr with ⟨k, hk⟩
  exact chartReturnF_mod3_sterile k 9 (by decide) hk

private theorem T10Iter_one (k : Nat) : T10Iter k 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show T10Iter k (T10 1) = 1
      have h1 : T10 1 = 1 := rfl
      rw [h1]
      exact ih

public theorem pos_ConfinedMod15 : ConfinedMod15 1 := fun k => by
  rw [T10Iter_one]
  rfl

public theorem neg_ConfinedMod15 : ¬ ConfinedMod15 5 := fun h =>
  Bool.noConfusion (h 0)

public theorem pos_OddIteratesIn012 : OddIteratesIn012 1 :=
  (confinedMod15_iff_oddIteratesIn012 1 (by decide)).mp pos_ConfinedMod15

public theorem neg_OddIteratesIn012 : ¬ OddIteratesIn012 5 := fun h => by
  have h0 := h 0 (by decide)
  change 5 % 15 = 0 ∨ 5 % 15 = 1 ∨ 5 % 15 = 2 at h0
  omega

public theorem pos_HasCountAtLeast : HasCountAtLeast ReachesOneT10 1 1 :=
  ⟨[1], by decide, fun x hx => by
      simp at hx
      subst hx
      exact ⟨Nat.le_refl 1, Nat.le_refl 1, 0, rfl⟩,
    Nat.le_refl 1⟩

public theorem neg_HasCountAtLeast : ¬ HasCountAtLeast (fun _ => False) 1 1 :=
  fun ⟨L, _, hL, hlen⟩ => by
    cases L with
    | nil => exact Nat.not_succ_le_zero 0 hlen
    | cons x xs => exact (hL x (List.mem_cons_self ..)).2.2

private def oneTo : Nat → List Nat
  | 0 => []
  | n + 1 => (n + 1) :: oneTo n

private theorem oneTo_mem_le {n x : Nat} (hx : x ∈ oneTo n) : 1 ≤ x ∧ x ≤ n := by
  induction n with
  | zero => cases hx
  | succ n ih =>
      simp only [oneTo, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact ⟨Nat.succ_le_succ (Nat.zero_le n), Nat.le_refl (n + 1)⟩
      · have ⟨h1, h2⟩ := ih hmem
        exact ⟨h1, Nat.le_succ_of_le h2⟩

private theorem oneTo_nodup (n : Nat) : (oneTo n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hmem
      have hle := (oneTo_mem_le hmem).2
      exact Nat.not_succ_le_self n hle

private theorem oneTo_length (n : Nat) : (oneTo n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [oneTo, ih]

public theorem pos_HasDensityZero : HasDensityZero ReachesOneT10 :=
  decimal_density_zero_P1_and_confined.2

public theorem neg_HasDensityZero : ¬ HasDensityZero (fun _ => True) := fun h => by
  rcases h 1 2 (by decide) (by decide) with ⟨X0, hX⟩
  have hcnt : HasCountAtLeast (fun _ => True) (X0 + 1) (X0 + 1) :=
    ⟨oneTo (X0 + 1), oneTo_nodup (X0 + 1),
      fun x hx => ⟨(oneTo_mem_le hx).1, (oneTo_mem_le hx).2, trivial⟩,
      by rw [oneTo_length]; exact Nat.le_refl _⟩
  have hle := hX (X0 + 1) (Nat.le_succ X0) (X0 + 1) hcnt
  omega

public theorem pos_prodRange : prodRange 3 (fun j => 2 * j + 1) = 15 := by decide
public theorem neg_prodRange : prodRange 3 (fun j => 2 * j + 1) ≠ 14 := by decide

public theorem pos_stage1Step :
    stage1Step (fun _ => 1) ⟨0, by decide⟩ = stage1H 1 + stage1H 0 := by decide
public theorem neg_stage1Step :
    stage1Step (fun _ => 1) ⟨0, by decide⟩ ≠ 0 := by decide

public theorem pos_stage1Iter :
    stage1Iter 1 (fun _ => 1) ⟨0, by decide⟩ = stage1H 1 + stage1H 0 := by decide
public theorem neg_stage1Iter :
    stage1Iter 1 (fun _ => 1) ⟨0, by decide⟩ ≠ 0 := by decide

public theorem pos_sumInt : sumInt 3 (fun i => (i : Int) - 1) = 0 := by decide
public theorem neg_sumInt : sumInt 3 (fun i => (i : Int) - 1) ≠ 1 := by decide

public theorem pos_bucketCount : bucketCount 4 (fun x => x % 2) 0 = 2 := by decide
public theorem neg_bucketCount : bucketCount 4 (fun x => x % 2) 0 ≠ 3 := by decide

public theorem pos_collatzCycleD : collatzCycleD 2 1 = 3 := by decide
public theorem neg_collatzCycleD : collatzCycleD 2 1 ≠ 2 := by decide

public theorem pos_collatzCycleB : collatzCycleB 2 1 = 1 := by decide
public theorem neg_collatzCycleB : collatzCycleB 2 1 ≠ 0 := by decide

public theorem pos_T10CycleD : T10CycleD 4 5 = 15 := by decide
public theorem neg_T10CycleD : T10CycleD 4 5 ≠ 16 := by decide

public theorem pos_T10CycleB : T10CycleB 4 5 = 5 := by decide
public theorem neg_T10CycleB : T10CycleB 4 5 ≠ 1 := by decide

public theorem pos_orbitDigitCount : orbitDigitCount 5 4 5 = 1 := by decide
public theorem neg_orbitDigitCount : orbitDigitCount 5 4 5 ≠ 0 := by decide

public theorem pos_cwVec : cwVec 1 = 10000 := rfl
public theorem neg_cwVec : cwVec 3 ≠ 10000 := by decide

public theorem pos_syracMod15 : syracMod15 0 1 = 8 := rfl
public theorem neg_syracMod15 : syracMod15 0 1 ≠ 0 := by decide

public theorem pos_syracRow15 : syracRow15 0 < 56 * 15 * cwVec 0 / 100 := by decide
public theorem neg_syracRow15 : syracRow15 0 ≠ 0 := by decide

/-! ## 3. Concrete Theorem Instantiations -/

public theorem inst_base4_iter :
    fBaseIter 4 (2 * 5) (2 * 3 + 1) = 2 * collatzIter 5 3 + 1 :=
  base4_iter_eq_collatz 5 3

public theorem inst_even_base_uniform_drift :
    oddProd (2 * 3) > 2 ^ (2 * 3) ∧
    prodRange (2 * 3) (fun j => fBaseIter (4 * 3) 2 (2 * j + 1)) >
      prodRange (2 * 3) (fun j => 2 * j + 1) ∧
    oddProd (2 * 3 + 1) > 4 ^ (2 * 3 + 1) ∧
    prodRange (2 * 3 + 1) (fun j => fBase (4 * 3 + 2) (2 * j + 1)) >
      4 ^ (2 * 3 + 1) * prodRange (2 * 3 + 1) (fun j => 2 * j + 1) := by
  have h := even_base_uniform_drift_positive 3
  have h1 := h.1 (by decide)
  have h2 := h.2 (by decide)
  refine ⟨h1.1, h1.2 (fun j => 2 * j + 1) ?_, h2.1, h2.2 (fun j => 2 * j + 1) ?_⟩
  · intro j hj; exact ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩
  · intro j hj; exact ⟨by omega, Nat.mod_eq_of_lt (by omega)⟩

public theorem inst_base10_infinite_odd :
    (2 ^ (4 * 1 + 1) - 1) % 2 = 1 ∧
    2 ^ (4 * 1 + 1) - 1 > 1 ∧
    fBaseIter 10 (4 * 1 + 2) (2 ^ (4 * 1 + 1) - 1) = 1 :=
  base10_infinite_odd_in_B1 1 (by decide)

public theorem inst_bipartite_entry :
    ∃ k : Nat, k ≤ 3 ∧ inBipartiteSkeleton (T10Iter k 7) = true :=
  bipartite_entry_le3 7

public theorem inst_digit9_landing :
    T10 (10 * 2 + 9) = 5 * (9 * (2 + 1)) - 4 ∧
    195 % 5 = 0 ∧
    T10Iter 10 195 = 1 :=
  digit9_landing_and_exit_door_195 2

public theorem inst_wall1_spine :
    spineS 2 0 % 105 = 0 ∧
    (∀ n : Nat, n % 2 = 1 → collatzShortcut n ≠ spineS 2 0 ∧ T10 n ≠ spineS 2 0) ∧
    6 * spineS 2 0 ≤ 5 * spineS 2 1 :=
  wall1_shared_escaping_spine 2 0 (by decide)

public theorem inst_chartReturnF_first_return :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 4 ∧
      (∀ j : Nat, 1 ≤ j → j < k → inBipartiteSkeleton (T10Iter j (5 * 4 - 4)) = false) ∧
      T10Iter k (5 * 4 - 4) = 5 * 1 - 4 :=
  chartReturnF_is_T10_first_return 4 (by decide)

public theorem inst_T10_mod5_exact_index :
    (7 % 2 = 0 → T10 7 % 5 = (7 % 5 * 3) % 5) ∧
    (7 % 2 = 1 → 7 % 10 = oddDig5 (7 % 5) ∧
      T10 7 % 5 = ((oddDig5 (7 % 5) * (7 % 5) + 1) * 3) % 5) :=
  T10_mod5_exact_index 7

public theorem inst_ouroboros_conjecture_iff :
    OuroborosConjecture ↔
      ∀ n : Nat, n ≥ 1 → ∃ k : Nat, T10Iter k n = 1 ∨ T10Iter k n = 5 :=
  ouroboros_conjecture_iff_T10_attracts_1_5

public theorem inst_cycle_linear_balance :
    T10CycleD 4 5 ≤ 2 ^ 4 ∧ (2 ^ 4 - T10CycleD 4 5) * 5 = T10CycleB 4 5 :=
  cycle_linear_balance_exact.2.2.2 4 5 (by decide) (by decide)

public theorem inst_density_zero_p1 :
    HasDensityZero ConfinedMod15 ∧ HasDensityZero ReachesOneT10 :=
  decimal_density_zero_P1_and_confined

public theorem inst_exit_door_195 :
    InW1 13 ∧ T10Iter 4 195 = 61 ∧ T10Iter 10 195 = 1 :=
  ⟨unique_minimal_exit_door_195.1, unique_minimal_exit_door_195.2.2.1.1,
    unique_minimal_exit_door_195.2.2.1.2⟩

public theorem inst_moment_certs :
    837748 * stage1Iter 2 (fun _ => 1) ⟨0, by decide⟩ * 1000000 ^ 2 ≤
      (2 * 100000000 * 996423) ^ 2 * stage1Vec 0 :=
  unified_moment_contraction_certs.2.2.2.2.2.2.2 2 ⟨0, by decide⟩

public theorem inst_perron_sym :
    T10 (10 * 3 + 7) % 5 = 0 ∧ oddDig5 1 = 1 ∧
      T10cIter 11 2 (11 * 3) = 11 * T10Iter 2 3 ∧ (2 : Int) * 1 = 1 * 2 :=
  let h := perron_symmetry_exact 2 1 2 3 1 2 (by decide) (by decide)
  ⟨(h.1 3).2.2.2.2.2.1, (h.1 3).2.2.2.2.2.2.2.2.2.2,
    h.2.1 11 3 2 (by decide), h.2.2.2 (by decide)⟩

public theorem T10Iter_active_invariant_nonvacuous :
    ∃ (k : Nat), ∃ (x : Nat), ∃ (_ : OuroborosCollatz.isActiveMod15 x = true), True :=
  ⟨2, 5, by decide, trivial⟩

public theorem inst_unit_gap :
    balD 1 0 0 < 2 ^ 4 ∧ 2 ^ 4 - balD 1 0 0 = 1 :=
  (decimal_unit_gap_classification 4 1 0 0 (by decide)).2 (Or.inr ⟨rfl, rfl, rfl, rfl⟩)

public theorem inst_wall4_period86 :
    T10cIter witnessC 86 witnessX0 = witnessX0 ∧
      T10cIter witnessC 1 witnessX0 ≠ witnessX0 :=
  let h := wall4_period86_witness
  ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2 1 (by decide) (by decide)⟩

public theorem inst_cw_inactive_56 :
    100 * syracRow15 0 < 56 * 15 * cwVec 0 :=
  collatz_wielandt_inactive_spectral_radius_lt_56_100 ⟨0, by decide⟩ rfl

public theorem inst_shift_five_two_pow :
    T10Iter 2 (3 + 5 * 2 ^ 2 * 1) = T10Iter 2 3 + 5 * T10CycleD 2 3 * 1 :=
  (T10_shift_five_mul_two_pow 2 3 1).1

public theorem inst_sibling_parity_flip :
    T10Iter 2 (3 + 5 * 2 ^ 2) % 2 ≠ T10Iter 2 3 % 2 :=
  (T10_sibling_parity_flip 2 3).2.2

public theorem inst_decimal_coding_bijective :
    ∃ n : Nat, n < 5 * 2 ^ 2 ∧ n % 5 = 1 ∧
      ∀ j : Nat, j < 2 → (T10Iter j n % 2 == 1) = true :=
  (decimal_coding_bijective_mod_5_pow2 2).2 1 (by decide) (fun _ => true)

public theorem inst_two_odd_nonunique :
    T10CycleD 3 10 = 15 ∧ T10CycleD 3 55 = 45 :=
  ⟨decimal_two_odd_product_nonunique.2.2.2.2.1, decimal_two_odd_product_nonunique.2.2.2.2.2.1⟩

public theorem inst_charts_strongly_connected :
    ∃ n : Fin 40, n.val % 5 = 0 ∧ ∃ k : Fin 4, T10Iter k.val n.val % 5 = 4 :=
  decimal_charts_strongly_connected ⟨0, by decide⟩ ⟨4, by decide⟩

public theorem inst_periodic_K5 :
    orbitDigitCount 5 4 5 = orbitDigitCount 3 4 5 + orbitDigitCount 7 4 5 :=
  (periodic_K5_eq 5 4 (by decide)).1

public theorem inst_periodic_gap_dichotomy :
    (4 = 4 ∧ (5 = 5 ∨ 5 = 13 ∨ 5 = 20 ∨ 5 = 10) ∧ 2 ^ 4 - T10CycleD 4 5 = 1) ∨
      (T10CycleD 4 5 < 2 ^ 4 ∧ 7 ≤ 2 ^ 4 - T10CycleD 4 5) :=
  periodic_orbit_gap_dichotomy 5 4 (by decide) (by decide) (by decide)

public theorem collatz_wielandt_inactive_spectral_radius_lt_56_100_nonvacuous :
    ∃ (r : Fin 15), ∃ (_ : OuroborosCollatz.isActiveMod15 r.val = false), True :=
  ⟨⟨0, by decide⟩, by decide, trivial⟩

public theorem periodic_K5_eq_nonvacuous :
    ∃ (x : Nat), ∃ (S : Nat), ∃ (_ : OuroborosCollatz.T10Iter S x = x), True :=
  ⟨5, 4, by decide, trivial⟩

public theorem periodic_orbit_gap_dichotomy_nonvacuous :
    ∃ (x : Nat), ∃ (S : Nat), ∃ (_ : 2 ≤ x), ∃ (_ : 1 ≤ S),
      ∃ (_ : OuroborosCollatz.T10Iter S x = x), True :=
  ⟨5, 4, by decide, by decide, by decide, trivial⟩

end OuroborosCollatz.Sanity
