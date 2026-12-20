# One Map, Many Moves: Why a Looped Transformer Can Solve Sudoku by Iterating a Single Function

<p align="center"><a href="https://github.com/shosonoda/lean-looptransformer/actions/workflows/ci.yml"><img alt="CI" src="https://img.shields.io/github/actions/workflow/status/shosonoda/lean-looptransformer/ci.yml?branch=main&amp;label=CI&amp;style=flat-square"></a> <a href="https://lean-lang.org/"><img alt="Lean v4.35.0" src="https://img.shields.io/badge/Lean-v4.35.0-0f4c81.svg?style=flat-square"></a> <a href="https://github.com/leanprover-community/mathlib4/tree/v4.35.0"><img alt="Mathlib v4.35.0" src="https://img.shields.io/badge/Mathlib-v4.35.0-0f4c81.svg?style=flat-square"></a> <a href="https://github.com/hanwenzhu/LeanArchitect/tree/v4.35.0"><img alt="LeanArchitect v4.35.0" src="https://img.shields.io/badge/LeanArchitect-v4.35.0-0f4c81.svg?style=flat-square"></a> <a href="LICENSE"><img alt="Apache 2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue.svg?style=flat-square"></a></p>

<!-- This file becomes README.md of the public repository (./script/publish.sh). -->

LoopTransformer is a **Lean 4** formalization of the theorems of the manuscript *One Map, Many Moves: Why a Looped Transformer Can Solve Sudoku by Iterating a Single Function*
(in preparation). The manuscript explains
why a looped transformer (one block whose weights are shared across loops) can solve Sudoku
by iterating a single function: constraint propagation does not depend on the order
in which the rules are applied, one fixed block executes one round of propagation, the
solved-fraction curve over the number of loops is governed by a hitting time, and a block
trained on easy instances transfers to hard ones because loops reuse the same local rule.
The formalization covers all theorems of the paper (Theorems 3.1, 3.3, 4.2, 5.1, 5.2 and the
drift criterion of the appendix) and is built on **Mathlib**.

**Start with the [Blueprint](https://shosonoda.github.io/lean-looptransformer/blueprint/).**
It is a mathematical guide with definitions, theorem statements, proofs and links to the Lean
code; the [dependency graph](https://shosonoda.github.io/lean-looptransformer/blueprint/dep_graph_document.html)
shows what depends on what, and a [PDF version](https://shosonoda.github.io/lean-looptransformer/blueprint.pdf)
is available. The [Comparator certificate](https://shosonoda.github.io/lean-looptransformer/comparator.html)
records the latest machine check that the paper's theorems are proved from the standard axioms only.

## What is formalized

Every statement of the paper listed below is proved in Lean. The library contains **no `sorry`**,
and the main theorems depend only on the standard axioms `propext`, `Classical.choice` and
`Quot.sound` (checked with `#print axioms` and, independently, by
[Comparator](#comparator-certificate)).

| Paper | Content | Lean modules (`LoopTransformer/`) | Status |
| --- | --- | --- | --- |
| Sec. 2 | Rules, synchronous update, closure, depth, sweeps | `Rules/Defs` | definitions |
| Theorem 3.1 (`thm:order`) (a)-(c) | Order independence: every fair sequential run reaches the closure, the synchronous iteration dominates every run, the depth is at most the number of derived facts | `Rules/Order` | proved |
| Theorem 3.1 (`thm:order`) (d) | Rates: a run that uses every rule in every window satisfies `Γ^t ⊆ E_{n_t}`; a sweep `Φ` of `m` rules satisfies `Γ^t ⊆ Φ^t ⊆ Γ^{mt}` and `L ≤ D ≤ m L` | `Rules/Sweep` | proved |
| Theorem 3.3 (`thm:block`), parts 1-3 | For every unit system (Sudoku: three kinds of units; Latin squares: two): elimination and hidden single are rules; the one-loop map `Φ = 𝖧 ∘ 𝖤` is sandwiched between one and two synchronous rounds; its fixed point, the confirmed cells and the number of loops (`D_s` or `D_s + 1`); `L ≤ D ≤ 2L` | `Sudoku/Defs`, `Sudoku/Rules`, `Sudoku/Depth` | proved |
| Theorem 3.3 (`thm:block`), construction | A block of two softmax attention layers (one head per kind of unit, one-hot positional codes, attention scale `β ≥ log(4 κ \|C\|)`, which is `log(12 N²)` for Sudoku) with ReLU gadgets executes `Φ` exactly, for all loops, as long as no cell has lost all candidates; in particular on every solvable puzzle | `Block/Defs`, `Block/Construction` | proved |
| Proposition A.1 (`prop:potential`) | Drift criterion: a potential (drift required outside the success set only) gives a geometric tail of the success time, and conversely; equivalence on countable state spaces | `Chain/Defs`, `Chain/Potential`, `Chain/Reach` | proved |
| Theorem 4.2 (`thm:reach`) (a), (b) | The unsolved fraction decreases to the mass of never-solved inputs; if finitely many states outside the success set are reachable, almost sure success, a geometric tail and a potential are equivalent; no absorption is assumed | `Chain/Reach` | proved |
| Theorem 4.2 (`thm:reach`) (c) | For sound propagation the success time is the depth on solvable inputs and infinite otherwise; potentials exist exactly on solvable inputs | `Reach/Defs`, `Reach/Sound` | proved |
| Theorem 5.1 (`thm:types`) | Coverage of local types: two-sided coupling bound, coverage by `n` easy samples, transfer to hard inputs for every number of loops, and the lower bound for unvisited sets of types | `Local/Defs`, `Local/Coverage` | proved |
| Theorem 5.2 (`thm:tied`) | Untied layers: one family of rules, depending only on the training depth `K`, is consistent with every training set of depth at most `K` and has `Q_T = Q*_{min(T,K)}`; a tied block solves an input in `D(x)` loops once the types visited during these loops are covered | `Local/Tied` | proved |
| (non-vacuity) | The standard `n² × n²` grid is a `Grid`; Latin squares are a unit system; every initial law and transition law on a countable space are realized by a Markov chain | `Sudoku/Standard`, `Sudoku/Defs`, `Chain/Exists` | proved |

`ToMathlib/` holds general-purpose material: the miss probability of an i.i.d. sample
(`IIDCover`) and the path measure of a Markov chain (two files copied from the
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) library, tag v4.35.0, with their headers).

### Deviations from the printed manuscript

- **Rules are relative to the true facts.** `IsRule T ρ` asks for inflation, monotonicity and
  soundness only on sound states (`E ⊆ T`); the Sudoku rules are not monotone on contradictory
  states. Families of rules are nonempty where the synchronous update has to be inflationary.
- **Unit systems.** The Sudoku part is stated for `UnitSystem C κ B N`: a set of cells `C`
  with `κ` kinds of partitions into units of `N` cells. `Grid.units` (Sudoku with boxes of
  any shape) and `UnitSystem.latinSquare` are instances. Variants whose extra regions do not
  cover all cells (for example Sudoku-X) are not instances.
- **Markov chains are abstract realizations.** `IsMarkovChain Pr h ν P` is a process on a
  probability space with the product formula for finite paths; the theorems hold for every
  realization, and `exists_isMarkovChain` shows that realizations exist.
- **Potentials take values in `[0, ∞]`**, and the drift inequality is required outside the
  success set only. With real-valued potentials the implication from almost sure success to
  the existence of a potential fails when there are unreachable non-success states.
- **State spaces.** Theorem 4.2 (b) is stated on one countable state space with, for each
  input, a set of reachable states whose part outside the success set is finite
  (`reach_tfae_of_finite_visits`); the finite-state version is `reach_tfae`.
- **The block is an explicit function.** The construction of Theorem 3.3 is formalized as a
  real-valued map on token arrays built from softmax attention and ReLU gadgets; it is not
  stated as an instance of a general transformer type, and the bounds on the width and on
  the number of bits are not formalized.
- **Coverage** (Theorem 5.1 (b)) assumes that the visit events are measurable; the set of
  types need not be countable.
- **Not formalized:** the uniform-rate remarks of the appendix and the experiments.

Each blueprint node states its hypotheses in full; consult it when reusing a result.

## Building the Lean project

The project uses Lean `v4.35.0` (`lean-toolchain`). Mathlib and LeanArchitect are pinned in
`lakefile.toml` and `lake-manifest.json` to the revisions shown in the badges above.

Install Lean with [elan](https://github.com/leanprover/elan), then run:

```bash
git clone https://github.com/shosonoda/lean-looptransformer.git
cd lean-looptransformer
lake exe cache get   # Mathlib build cache
lake build
```

To inspect a statement interactively, open the clone in VS Code with the Lean 4 extension and
create a scratch file, for example:

```lean
import LoopTransformer.Block.Construction

#check @LoopTransformer.Grid.block_iterate_sharp
#print axioms LoopTransformer.Grid.block_iterate_sharp
```

## Blueprint

The blueprint is generated from the Lean sources: every declaration carrying a
[LeanArchitect](https://github.com/hanwenzhu/LeanArchitect) `@[blueprint]` annotation becomes a
node, with its LaTeX statement and proof sketch taken from the annotation and the `\uses`
dependencies inferred from the constants occurring in the statement and proof.

```bash
lake build :blueprint            # extract the LaTeX into .lake/build/blueprint/
pip install -r requirements.txt  # leanblueprint (needs graphviz and pygraphviz)
leanblueprint web                # blueprint/web/
leanblueprint pdf                # blueprint/print/print.pdf (needs TeX Live)
lake exe checkdecls blueprint/lean_decls
```

`./script/generate.sh` runs all of the above (`--no-pdf` skips the PDF, `--serve` starts a local
server) and assembles the project page in `site/`. `blueprint/src/content.tex` holds the chapter
structure and pulls in the extracted nodes with `\inputleanmodule{...}`.

## Comparator certificate

`lake comparator` (the [Comparator](https://github.com/leanprover/comparator) judge, part of
Lean since 4.35) certifies that the paper's theorems are proved from the standard axioms
only. The repository contains:

- `comparator/Challenge.lean`: one theorem per paper label, each stating a result of the paper
  with the proof replaced by `sorry`, importing only the definition modules of the library;
- `comparator/Solution.lean`: the same statements proved by the corresponding library theorems;
- `comparator.json`: the theorem names and the permitted axioms `propext`, `Quot.sound`,
  `Classical.choice`;
- `comparator/README.md`: the mapping paper label -> challenge theorem -> library declaration.

It checks that each listed theorem has, in `Solution`, exactly the statement given in
`Challenge` (every constant occurring in the statement is identical in both environments), that
its proof uses only the permitted axioms, and that Lean's kernel accepts the exported solution.
`lake check` additionally exports the whole library and replays it through the kernel, failing
on any `sorry` or non-standard axiom. Both ship with the Lean toolchain; they build and export
the judged code inside a [bubblewrap](https://github.com/containers/bubblewrap) sandbox, so
they run on Linux (`sudo apt-get install bubblewrap`):

```bash
lake comparator   # exit code 0: every theorem of comparator.json is accepted
lake check        # whole library: kernel replay, standard axioms only (replays Mathlib: slow)
./script/verify.sh [--paranoid]   # lake build, leanchecker, lake check and lake comparator
```

`--paranoid` also runs the independent checkers bundled with Lean (`lean4lean`, `nanoda`,
`con-leche`, `con-ron`, `leanchecker-paranoid`). On macOS, `./script/verify.sh --local` runs
the part that needs no sandbox (build with the kernel and `leanchecker` replay). The latest
result is recorded on the
[Comparator certificate page](https://shosonoda.github.io/lean-looptransformer/comparator.html).

## Repository layout

- `LoopTransformer/`: the formalization
- `blueprint/src/`: leanblueprint sources (`content.tex`, `web.tex`, `print.tex`, macros)
- `comparator/`, `comparator.json`: Comparator challenge and solution, and the configuration
  of `lake comparator`
- `home_page/`: the static project page
- `script/`: `generate.sh` (blueprint and site), `verify.sh` and `comparator.sh` (verification),
  `fast.sh` (development loop without the kernel, checked by nano-lean; not a verification)
- `.github/workflows/`: CI (build, blueprint extraction, `checkdecls`), verification
  (`verify.yml`, started by hand) and GitHub Pages deployment

## Citation

The manuscript is in preparation; a reference will be added here when it is available.
Until then, please cite this repository
(<https://github.com/shosonoda/lean-looptransformer>).

## License

Apache-2.0; see [LICENSE](LICENSE).
