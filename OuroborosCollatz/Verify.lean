/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosCollatz

/-!
# Axiom Audit (`Verify`)

`#print axioms` for every public theorem across `OuroborosCollatz`
(exact 1-to-1 match with all 46 comparator-spec theorems of `Challenge.lean`).
Permitted axioms: `propext`, `Quot.sound` only (zero `Classical.choice`,
zero `sorry`, zero `native_decide`).

Generated and checked by AI systems.
-/

-- Act1Family.lean (8)
#print axioms OuroborosCollatz.base4_iter_eq_collatz
#print axioms OuroborosCollatz.base4_no_odd_gt1_reaches_one
#print axioms OuroborosCollatz.base4_attracts_1_3_iff_collatz
#print axioms OuroborosCollatz.base2_universal
#print axioms OuroborosCollatz.base5_universal
#print axioms OuroborosCollatz.mod4_single_halving
#print axioms OuroborosCollatz.odd_base_trapdoor
#print axioms OuroborosCollatz.even_base_uniform_drift_positive

-- Act2Basins.lean (13)
#print axioms OuroborosCollatz.loops_close_exact
#print axioms OuroborosCollatz.base10_infinite_odd_in_B1
#print axioms OuroborosCollatz.T10_mod15_eq_mod30
#print axioms OuroborosCollatz.T10_active_invariant
#print axioms OuroborosCollatz.T10Iter_active_invariant
#print axioms OuroborosCollatz.active_never_reaches_one
#print axioms OuroborosCollatz.bipartite_entry_le3
#print axioms OuroborosCollatz.digit9_landing_and_exit_door_195
#print axioms OuroborosCollatz.chartReturnF_mod3_sterile
#print axioms OuroborosCollatz.chartReturnF_is_T10_first_return
#print axioms OuroborosCollatz.inW1_iff_reaches_one
#print axioms OuroborosCollatz.unique_minimal_exit_door_195
#print axioms OuroborosCollatz.ouroboros_conjecture_iff_T10_attracts_1_5

-- Act2DensityZero.lean (2)
#print axioms OuroborosCollatz.confinedMod15_iff_oddIteratesIn012
#print axioms OuroborosCollatz.decimal_density_zero_P1_and_confined

-- Act3MarkovCarry.lean (12)
#print axioms OuroborosCollatz.T10_mod5_exact_index
#print axioms OuroborosCollatz.stationary_laws_exact
#print axioms OuroborosCollatz.unified_moment_contraction_certs
#print axioms OuroborosCollatz.perron_symmetry_exact
#print axioms OuroborosCollatz.Tc_scale_conjugacy
#print axioms OuroborosCollatz.Tc_extra_cycles
#print axioms OuroborosCollatz.collatz_wielandt_inactive_spectral_radius_lt_56_100
#print axioms OuroborosCollatz.T10_shift_five_mul_two_pow
#print axioms OuroborosCollatz.T10_sibling_parity_flip
#print axioms OuroborosCollatz.decimal_coding_bijective_mod_5_pow2
#print axioms OuroborosCollatz.decimal_two_odd_product_nonunique
#print axioms OuroborosCollatz.decimal_charts_strongly_connected

-- Act5Cycles.lean (6)
#print axioms OuroborosCollatz.decimal_unit_gap_classification
#print axioms OuroborosCollatz.decimal_gap_ge_7
#print axioms OuroborosCollatz.five_test_a_controls
#print axioms OuroborosCollatz.cycle_linear_balance_exact
#print axioms OuroborosCollatz.periodic_K5_eq
#print axioms OuroborosCollatz.periodic_orbit_gap_dichotomy

-- Act6FourWalls.lean (5)
#print axioms OuroborosCollatz.wall1_shared_escaping_spine
#print axioms OuroborosCollatz.wall2_self_collision_floor
#print axioms OuroborosCollatz.wall3_fourier_parseval_barrier
#print axioms OuroborosCollatz.wall4_padic_blindness
#print axioms OuroborosCollatz.wall4_period86_witness
