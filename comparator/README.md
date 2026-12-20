# Comparator certificate

This directory holds a challenge/solution pair for `lake comparator` (the
[Comparator](https://github.com/leanprover/comparator) judge, part of Lean since 4.35)
certifying that the theorems of the paper, and the more general forms of them that the
library states, are proved in the library `LoopTransformer` from the standard axioms only.

* `Challenge.lean` states every theorem of the paper and every more general form of it in
  the library (one `theorem` per blueprint label, in `namespace LoopTransformer.Challenge`)
  with the proof replaced by `sorry`. It imports **only the definition modules** of the
  library: `LoopTransformer.Rules.Defs`, `LoopTransformer.Sudoku.Defs`,
  `LoopTransformer.Block.Defs`, `LoopTransformer.Chain.Defs`, `LoopTransformer.Reach.Defs`
  and `LoopTransformer.Local.Defs`. Everything in the import closure of the challenge is the
  trusted "vocabulary" of the certificate.
* `Solution.lean` imports the whole library (`import LoopTransformer`) and proves each
  challenge statement by the corresponding library theorem
  (`:= LoopTransformer.<name> <args>`).
* `../comparator.json` (the default configuration file of `lake comparator`, at the
  repository root) lists the theorem names and the permitted axioms
  `propext`, `Quot.sound`, `Classical.choice`.

Comparator checks that each listed theorem has, in `Solution`, exactly the statement given in
`Challenge` (all constants occurring in the statement are identical in both environments)
and that its proof uses only the permitted axioms. Each challenge statement is copied verbatim
(binders, implicitness, hypothesis order, universe levels) from the library theorem, with the
`variable`s of the source module written out as binders; the `open` lines of each section
reproduce the context of the source module so both files elaborate to identical kernel terms.

## How to run

```sh
./script/comparator.sh              # = lake comparator: builds, exports and judges in a sandbox
./script/comparator.sh --paranoid   # also runs the external checkers bundled with Lean
./script/verify.sh                  # lake build, leanchecker, lake check and lake comparator
lake build Challenge Solution       # fast iteration on the two files
```

`lake comparator` exits with 0 when the solution is accepted, 1 when it is rejected and 2
when it could not start. It builds and exports the judged code inside a bubblewrap sandbox,
which exists on Linux only; elsewhere the scripts stop with exit code 2 unless
`--no-sandbox` is passed (your own code only; a weaker certificate). No other tool is
needed: the exporter and the checkers ship with the Lean toolchain.

## Mapping: paper label → challenge theorem → library theorem

The challenge has 77 theorems: one for every library theorem whose blueprint label starts
with `thm:` or `prop:` (67 theorems) and for 10 lemmas (`lem:`) that carry a step of the
paper's argument. They are listed below by library module, in the order of the two Lean
files. In each table the first column says which part of the paper statement the row is, the
second is the theorem in `namespace LoopTransformer.Challenge`, and the third is the library
theorem in `namespace LoopTransformer` that proves it. A challenge theorem is named after the
blueprint label of its library theorem, with `:` and `-` replaced by `_`
(`thm:order-a` becomes `thm_order_a`). Within a module the statement of the paper comes first
and the forms that go beyond the manuscript (weaker assumptions, stronger conclusions, more
general definitions) follow it; the text under each table says which rows these are.

### `thm:order` (Sec. 3.1), module `Rules.Order`

| Part | Challenge theorem | Library theorem |
|---|---|---|
| (a) fair runs stabilize at the closure | `thm_order_a` | `seqRun_eventually_eq_ruleClosure` |
| (b) `E_j ⊆ Γ^j` | `thm_order_b` | `seqRun_subset_syncIter` |
| (c) bound on the depth | `thm_order_c` | `depth_le_ncard` |

### `thm:order` (d) and sweeps (Sec. 3.1), module `Rules.Sweep`

| Part | Challenge theorem | Library theorem |
|---|---|---|
| (d) windows: `Γ^t ⊆ E_{n_t}` | `thm_order_d` | `syncIter_subset_seqRun_of_windows` |
| (d) closure after `D(x)` windows | `thm_order_d_closure` | `seqRun_eq_ruleClosure_of_windows` |
| sweep: `Γ^t ⊆ Ψ^t ⊆ Γ^{mt}` | `thm_sweep_sandwich` | `syncIter_subset_sweep_iterate` |
| sweep: `L ≤ D ≤ m L` | `thm_sweep_depth` | `depth_sweep` |

These four theorems are not in the manuscript. Part (d) adds a rate to (a): if every rule is
applied in each of the windows `[n_s, n_{s+1})`, the run contains `Γ^t` at time `n_t` and, on
a finite set of facts, equals the closure from time `n_{D(x)}` on. A sweep `Ψ` is the
composition of the rules along a list of length `m` that contains every index (`sweep` in
`Rules.Defs`); `L` is the number of loops until the sweep is stationary and `D` is the depth
of the family. The loop map `Φ = 𝖧 ∘ 𝖤` below is the sweep with `m = 2`.

### `thm:block`, parts 1 to 3 (Sec. 3.2), module `Sudoku.Rules`

The statements of this module, of `Sudoku.Depth` and of `Block.Construction` are for a unit
system `S : UnitSystem C κ B N`: a set `C` of cells, `N` digits and, for every kind `u : κ`, a
partition of the cells into units of `N` cells. Sudoku is the unit system `Grid.units` with
three kinds (rows, columns and boxes of any shape), and the Latin squares form the unit system
`UnitSystem.latinSquare` with two kinds (rows and columns). Variants with regions that do not
cover all cells (for example the diagonals of Sudoku-X) are not unit systems.

| Part | Challenge theorem | Library theorem |
|---|---|---|
| `𝖤` is a rule (Sec. 2.2) | `lem_elim_rule` | `UnitSystem.elim_isRule` |
| `𝖧` is a rule (Sec. 2.2) | `lem_hid_rule` | `UnitSystem.hid_isRule` |
| 1, sound and decreasing states | `thm_block_1` | `UnitSystem.phi_iterate_sound` |
| 2, the chain of inclusions | `thm_block_2` | `UnitSystem.phi_sandwich` |
| `Γ^t(G) ⊆ Φ^t(G) ⊆ Γ^{2t}(G)` | `lem_phi_sync` | `UnitSystem.syncIter_subset_phi_iterate` |
| 3, fixed point | `thm_block_3a` | `UnitSystem.phi_fixed_point` |
| 3, confirmed cells | `thm_block_3b` | `UnitSystem.confirmed_eq` |
| 3, puzzles closed by singles | `thm_block_3c` | `UnitSystem.isLeast_decided_singlesDepth` |
| 3, general puzzles | `thm_block_3d` | `UnitSystem.isLeast_stable_singlesDepth` |

The two lemmas and parts 1 and 2 hold for every unit system (the cells may be infinite).
Part 3 assumes finitely many cells, except `thm_block_3b`, which needs neither finiteness nor
a solution.

### `thm:block`, part 3: loops and depth (Sec. 3.2), module `Sudoku.Depth`

| Part | Challenge theorem | Library theorem |
|---|---|---|
| `L` is `D_s(x)` or `D_s(x) + 1` | `thm_block_3_depth` | `UnitSystem.depth_phi_eq` |
| `L ≤ D ≤ 2 L` | `thm_block_3_depth_rules` | `UnitSystem.depth_phi_le_depth_singlesRules` |

Here `L` is the depth of the one-rule family `{Φ}` (the number of loops until the state stops
changing) and `D` is the depth of the family `{𝖤, 𝖧}` of Sec. 2.

### `thm:block`, the construction (Appendix A.2), module `Block.Construction`

| Part | Challenge theorem | Library theorem |
|---|---|---|
| precision of one attention head | `lem_attn_precision` | `UnitSystem.attn_precision` |
| the same, sharp constant | `lem_attn_precision_sharp` | `UnitSystem.attn_precision_sharp` |
| attention 1 executes `𝖤` (no empty cell) | `lem_elim_layer` | `UnitSystem.elimLayer_encode` |
| attention 2 executes `𝖧` (all states) | `lem_hid_layer` | `UnitSystem.hidLayer_encode` |
| one loop executes `Φ` (no empty cell) | `lem_block_encode` | `UnitSystem.block_encode` |
| the state of `F^t` is `Φ^t(G)` | `thm_block` | `UnitSystem.block_iterate` |
| the same until a cell is empty | `thm_block_nonempty` | `UnitSystem.block_iterate_of_nonempty` |
| Sudoku, `β ≥ log (24 N²)` | `thm_block_sudoku` | `Grid.block_iterate` |
| Sudoku, `β ≥ log (12 N²)` | `thm_block_sudoku_sharp` | `Grid.block_iterate_sharp` |
| Latin squares, `β ≥ log (8 N²)` | `thm_block_latin` | `UnitSystem.latinSquare_block_iterate` |

The first seven rows are for a unit system with finitely many cells. The error of one head
is at most `2 |C| e^{-β}`, and at most `(|C| - N) e^{-β}` in the sharp form, where `|C|` is
the number of cells (tokens). The other five assume finitely many kinds of units and
`β ≥ log (4 |κ| |C|)`, where `|κ|` is their number (the number of heads of an attention
layer). "No empty cell"
means a state in which every cell keeps a candidate; the sound states are of this kind.
`thm_block` is for solvable puzzles; `thm_block_nonempty` is for every puzzle, solvable or not,
as long as no cell of `Φ^s(G)`, `s < t`, has lost all its candidates. The last three rows are
the instances: Sudoku has `|κ| = 3` and `|C| = N²`, which gives `β ≥ log (12 N²)` and hence the
manuscript's `β ≥ log (24 N²)` (`thm_block_sudoku`); the Latin squares have `|κ| = 2`.

### `prop:potential` (Appendix A.3), module `Chain.Potential`

| Part | Challenge theorem | Library theorem |
|---|---|---|
| tail of the hitting time | `lem_hit_time_tail` | `measure_hitTime_gt` |
| (a) | `prop_potential_a` | `tail_le_of_potential` |
| (a) from the drift alone | `prop_potential_a_drift` | `tail_le_of_drift` |
| (b) | `prop_potential_b` | `expMoment_isPotential` |

A potential (`IsPotential`) has to satisfy the drift inequality `P V ≤ ρ V` outside the
success set `G` only, and no statement assumes that `G` is absorbing. `prop_potential_a_drift`
derives the bound of (a) from `V ≥ 1` and the drift inequality outside `G` alone.

### `thm:reach` (a) and (b) (Sec. 4.1), module `Chain.Reach`

| Part | Challenge theorem | Library theorem |
|---|---|---|
| (a) `Q_H` decreases | `thm_reach_a_antitone` | `unsolvedFraction_antitone` |
| (a) `Q_H` converges to `Q_∞` | `thm_reach_a` | `unsolvedFraction_tendsto` |
| (b) the equivalence | `thm_reach_b` | `reach_tfae` |
| finite visits | `thm_reach_b_visits` | `reach_tfae_of_finite_visits` |
| countable: (ii)⇔(iii) | `thm_reach_b_countable` | `hasGeometricTail_iff_hasPotential` |
| (ii)⇒(i) | `thm_reach_b_countable_tail` | `measure_hitTime_lt_top_eq_one_of_hasGeometricTail` |
| (iii)⇒(i) | `thm_reach_b_countable_potential` | `measure_hitTime_lt_top_eq_one_of_hasPotential` |
| not (i) ⇒ not (iii) | `thm_reach_b_countable_no_potential` | `not_hasPotential_of_measure_pos` |
| (b) inputs without a potential | `thm_reach_b_no_potential` | `not_hasPotential_iff` |
| finite visits | `thm_reach_b_no_potential_visits` | `not_hasPotential_iff_of_finite_visits` |
| (b) the mass of these inputs | `thm_reach_b_mass` | `measure_no_potential_eq` |
| finite visits | `thm_reach_b_mass_visits` | `measure_no_potential_eq_of_finite_visits` |
| (b) `Q_∞` is at most this mass | `thm_reach_b_le` | `unsolvedLimit_le_measure_pos` |
| (b) the case of equality | `thm_reach_b_eq` | `unsolvedLimit_eq_measure_pos` |
| `Q_∞`, countable | `thm_reach_b_plateau_countable` | `unsolvedLimit_le_measure_no_potential` |

In (b), (i) is "the success time is finite almost surely", (ii) is "it has a geometric tail"
and (iii) is "a potential exists". The manuscript states (b) on a finite state space; these
are `thm_reach_b`, `thm_reach_b_no_potential` and `thm_reach_b_mass`. A row "finite visits" is
the statement of the row above it under a weaker assumption: a countable state space and a
set `Z` of states that contains the support of `ν`, is closed under the transitions from the
states outside `G` and has finitely many states outside `G` (the chain visits only finitely
many states outside the success set). The four rows from "countable" on hold on every
countable state space; there "not (i)" is stated as `Pr(T = ∞) > 0`.
`thm_reach_b_plateau_countable` says that on a countable state space `Q_∞` is at most the mass
of the inputs without a potential.

### `thm:reach` (c) (Sec. 4.1), module `Reach.Sound`

| Part | Challenge theorem | Library theorem |
|---|---|---|
| (c) `T_x = D(x)` on `𝒞_ℛ` | `thm_reach_c_solvable` | `propTime_eq_depth` |
| (c) `T_x = ∞` outside `𝒞_ℛ` | `thm_reach_c_unsolvable` | `propTime_eq_top` |
| (c) `SS_H` and `SS_∞` | `thm_reach_c_ss` | `solvability_eq` |
| (c) no potential outside | `thm_reach_c_no_potential` | `not_hasPotential_of_not_solvable` |
| the same, any `F` | `thm_reach_c_no_potential_step` | `not_hasPotential_of_not_solvable_of_step` |
| (c) the potential on `𝒞_ℛ` | `thm_reach_c_potential` | `propPotential_isPotential` |
| the same, any `F` | `thm_reach_c_potential_step` | `propPotential_isPotential_of_step` |

The rows "any `F`" replace the stopped propagation model by any step map `F` that follows the
synchronous update until the first decided state: `F(Γ^t(E₀)) = Γ^{t+1}(E₀)` whenever
`Γ^t(E₀)` is not decided.

### `thm:types` (Sec. 5.1), module `Local.Coverage`

| Part | Challenge theorem | Library theorem |
|---|---|---|
| (a) gap | `thm_types_a` | `LocalModel.unsolved_le_add_visits` |
| (a) the converse inequality | `thm_types_a_converse` | `LocalModel.unsolved_ref_le_add_visits` |
| (b) learning on an easy distribution | `thm_types_b` | `LocalModel.coverage` |
| (b) every type of `Σ_p` is observed | `thm_types_b_observed` | `LocalModel.coverage_observed` |
| (c) transfer | `thm_types_c` | `LocalModel.transfer` |
| (c) any set of covered types | `thm_types_c_set` | `LocalModel.unsolved_le_add_visits_compl` |
| (b) and (c) combined | `thm_types_bc` | `LocalModel.coverage_transfer` |
| (d) the training data coincide | `thm_types_d_data` | `LocalModel.trainData_ae_eq` |
| the same, a set of types | `thm_types_d_data_set` | `LocalModel.trainData_ae_eq_of_visits_null` |
| (d) lower bound | `thm_types_d` | `LocalModel.uncovered_lower_bound` |
| (d) lower bound, sum form | `thm_types_d_sum` | `LocalModel.uncovered_lower_bound_add` |

`thm_types_a_converse` is the inequality of (a) with `f̂` and `f*` exchanged on the two
sides, so the gap is two-sided. `thm_types_b_observed` is the event behind (b): with
probability at least `1 - |Σ_p| e^{-pn}` every type of `Σ_p` is visited by a training input.
`thm_types_c_set` is (c) for any set of types on which `f̂ = f*`. `thm_types_d_data_set` and
`thm_types_d_sum` are (d) for a rule `f'` that may differ from `f*` on any set of types that
the easy inputs visit with probability `0`; the sum form bounds the sum of the two error
probabilities, for any output computed from a rule and an input.

### `thm:tied` (Sec. 5.2), module `Local.Tied`

| Part | Challenge theorem | Library theorem |
|---|---|---|
| (a) the untied model fails | `thm_tied_a` | `untied_fails` |
| (a) its unsolved fraction | `thm_tied_a_mass` | `untied_unsolved_ge` |
| (a) one choice for all training sets | `thm_tied_a_uniform` | `untied_fails_uniform` |
| (a) `Q_T = Q*_{min(T,K)}` | `thm_tied_a_uniform_mass` | `untied_unsolved_uniform` |
| (b) same success time | `thm_tied_b` | `tied_succTime_eq` |
| (b) success after `D(x)` loops | `thm_tied_b_depth` | `tied_succTime_eq_depth` |
| (b) same success time, horizon `H` | `thm_tied_b_horizon` | `tied_succTime_eq_of_le` |
| (b) depth, visited types | `thm_tied_b_depth_horizon` | `tied_succTime_eq_depth_of_visits` |
| (b) population form | `thm_tied_b_mass` | `tied_measure_succTime_ne_le` |
| (b) depth, population form | `thm_tied_b_depth_mass` | `tied_measure_succTime_ne_depth_le` |
| (b) with `thm:types` (b) | `thm_tied_b_coverage` | `tied_coverage_depth` |

`thm_tied_a_uniform` and `thm_tied_a_uniform_mass` give one choice of untied rules, which
depends on `K` only, that is consistent with every training set of inputs of depth at most
`K`; its state after `T` layers is the reference state after `min(T, K)` loops.
`thm_tied_b_horizon` and `thm_tied_b_depth_horizon` need `f̂ = f*` only on the types that `x`
visits by time `H`, respectively during its `D(x)` loops. `thm_tied_b_mass` and
`thm_tied_b_depth_mass` bound the mass of the inputs on which the success times differ.
`thm_tied_b_coverage` joins (b) with `thm:types` (b): with probability at least
`1 - (L̄ / p) e^{-pn}`, every consistent tied rule solves in `D(x)` loops every solvable input
that visits only types of `Σ_p`.

### The chain model is not vacuous (setting of Sec. 4.1), module `Chain.Exists`

| Part | Challenge theorem | Library theorem |
|---|---|---|
| Markov chains exist | `lem_chain_exists` | `exists_isMarkovChain` |

Not included:

* The manuscript's remark before `thm:block` that the singles depth `D_s(x)` and the depth
  `D` of the family `{𝖤, 𝖧}` differ by at most one. It is replaced by the two theorems of
  `Sudoku.Depth`: the depth `L` of the one-rule family `{Φ}` is `D_s(x)` or `D_s(x) + 1`
  (`thm_block_3_depth`), and `L ≤ D ≤ 2 L` (`thm_block_3_depth_rules`).
* The architecture-level reading of the construction. The block is formalized, for every
  unit system with finitely many cells and kinds, as an explicit real-valued function built
  from softmax attention with one-hot positional codes and ReLU gadgets
  (`LoopTransformer.Block.Defs`), not as an instance of a general transformer type. The
  width bound `O(N)` and the precision of `O(log N)` bits are not stated; the condition on
  the attention scale is: `β ≥ log (4 |κ| |C|)` for a unit system, that is
  `β ≥ log (12 N²)` for Sudoku, which the manuscript's `β ≥ log (24 N²)` implies.
* The remarks on uniform rates in Appendix A.3 (exponential decay of `Q_H` and common rates,
  power-law tails).
* All experiments: the findings, tables and figures.

Lemmas that the library proves without a numbered statement in the paper (for example
`syncUpdate_isRule` and `sweep_isRule`: the synchronous update and a sweep are again rules)
are not listed either.

## Maintenance

When a library theorem's statement changes, update the corresponding challenge statement
(never the library to fit the challenge) and regenerate the proof line in `Solution.lean`; the
argument list is the challenge's explicit binders in order. Add the new theorem name to
`comparator.json`, update the tables above and `home_page/comparator.html`, then re-run
`./script/verify.sh` and record the result on the certificate page. Every library theorem
with a `thm:` or `prop:` label has a challenge theorem; list them with
`grep -rn '@\[blueprint "\(thm\|prop\):' LoopTransformer`.

To check a copied statement, print `#check @LoopTransformer.<name>` and
`#check @LoopTransformer.Challenge.<name>` in a scratch file: the two types must agree. The
`variable`s of the source module come first, in the order of their declaration; Lean includes
only those that the statement uses (an instance argument is included when the variables it
depends on are). When the source module declares a type `variable` that the statement does
not use, the universe parameters are numbered differently (`u_1, u_2` in the challenge for
`u_2, u_3` in the library); this is a renaming and the types are otherwise identical.
