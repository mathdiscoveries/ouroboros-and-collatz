/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OuroborosCollatz.Defs
public import OuroborosCollatz.Act1Family
public import OuroborosCollatz.Act2Basins
public import OuroborosCollatz.Act2DensityZero
public import OuroborosCollatz.Act3MarkovCarry
public import OuroborosCollatz.Act5Cycles
public import OuroborosCollatz.Act6FourWalls

/-!
# Ouroboros and Collatz: Unified Pure-Kernel Lean 4 Library (`OuroborosCollatz`)

Root module exporting all seven thematic proof modules spanning the unified
synthesis of classical `3x + 1` Collatz (`f_4`) and decimal Ouroboros (`f_10`):

1. `OuroborosCollatz.Defs`: unified map definitions, `oddProd`, `HasDensityZero`, `InW1`, and open conjectures.
2. `OuroborosCollatz.Act1Family`: Base-4/Collatz conjugacy, infinite even-base uniform positive drift (`even b ≥ 12` and `b = 8`), Bases 2 & 5, parity & odd trapdoors.
3. `OuroborosCollatz.Act2Basins`: competing loops, Base-4 vs Base-10 basin contrast, raw/shortcut Ouroboros equivalence, mod-15 invariance, bipartite skeleton, `chartReturnF` first-return soundness, mod-3 sterility & unique minimal `m ≡ 7 (mod 16)` last-five exit door `195` into `W_1`.
4. `OuroborosCollatz.Act2DensityZero`: unconditional natural density zero of `ConfinedMod15` and `P(1)` (`11/12` super-eigenvector contraction, zero `Classical.choice`).
5. `OuroborosCollatz.Act3MarkovCarry`: exact `T_10` mod-5 transition law, stationary laws, Stage-1 & Syracuse drift integer certs, full 10-residue mod-5 transitions with all-`k` `T_c` scale conjugacy & Perron ratio lock, and minimal-period extra cycles.
6. `OuroborosCollatz.Act5Cycles`: general linear cycle balance, exact unit-gap classification, `Q ≥ 7`, and five Test (a) controls.
7. `OuroborosCollatz.Act6FourWalls`: four concrete arithmetic-dynamical and combinatorial limitation theorems (shared odd-predecessor-free spine, self-collision floor, discrete Parseval variance identity, coprime `p`-adic blindness & offset period-86 witness; paper-level barrier interpretation).

Generated and checked by AI systems.
-/
