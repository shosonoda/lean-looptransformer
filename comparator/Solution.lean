/-
Comparator solution: the statements of `comparator/Challenge.lean`, verbatim, each proved by
the corresponding theorem of the library `LoopTransformer` (see `comparator/README.md` for
the mapping).
-/
import LoopTransformer

namespace LoopTransformer.Challenge

/-! ## Sec. 3.1: order independence, Theorem `thm:order` (`Rules.Order`) -/

section RulesOrder

/-- **`thm:order` (a)** (Apt 1999, Theorem 2.1). Along a fair sequence of indices the
sequential run stabilizes after finitely many steps at the closure `Γ^∞`; in particular the
limit does not depend on the sequence. -/
theorem thm_order_a {U : Type*} {ι : Type*} {T : Set U} {ρ : ι → Set U → Set U} {E₀ : Set U}
    [Finite U] (hρ : ∀ k, IsRule T (ρ k)) (hE₀ : E₀ ⊆ T) {k : ℕ → ι} (hk : Fair k) :
    ∃ n, ∀ j, n ≤ j → seqRun ρ k E₀ j = ruleClosure ρ E₀ :=
  LoopTransformer.seqRun_eventually_eq_ruleClosure hρ hE₀ hk

/-- **`thm:order` (b).** For every sequence of indices, fair or not, the sequential run is
contained in the synchronous iterate of the same number of steps: `E_j ⊆ Γ^j`. -/
theorem thm_order_b {U : Type*} {ι : Type*} {T : Set U} {ρ : ι → Set U → Set U} {E₀ : Set U}
    (hρ : ∀ k, IsRule T (ρ k)) (hE₀ : E₀ ⊆ T) (k : ℕ → ι) (j : ℕ) :
    seqRun ρ k E₀ j ⊆ syncIter ρ E₀ j :=
  LoopTransformer.seqRun_subset_syncIter hρ hE₀ k j

/-- **`thm:order` (c).** The depth is at most the number of facts that the closure adds to
`E₀`, which is at most the number of facts: `D(x) ≤ |Γ^∞ ∖ E₀| ≤ |U|`. -/
theorem thm_order_c {U : Type*} {ι : Type*} {T : Set U} {ρ : ι → Set U → Set U} {E₀ : Set U}
    [Finite U] [Nonempty ι] (hρ : ∀ k, IsRule T (ρ k)) (hE₀ : E₀ ⊆ T) :
    depth ρ E₀ ≤ (ruleClosure ρ E₀ \ E₀).ncard ∧
      (ruleClosure ρ E₀ \ E₀).ncard ≤ Nat.card U :=
  LoopTransformer.depth_le_ncard hρ hE₀

end RulesOrder

/-! ## Sec. 3.1: windows and sweeps, `thm:order` (d) and the sweep theorems (`Rules.Sweep`) -/

section RulesSweep

/-- **`thm:order` (d), windows.** If every index occurs in each of the windows
`[n s, n (s+1))`, the sequential run at time `n t` contains the synchronous iterate:
`Γ^t ⊆ E_{n t}`. -/
theorem thm_order_d {U : Type*} {ι : Type*} {T : Set U} {ρ : ι → Set U → Set U} {E₀ : Set U}
    (hρ : ∀ k, IsRule T (ρ k)) (hE₀ : E₀ ⊆ T)
    {k : ℕ → ι} {n : ℕ → ℕ}
    (hwin : ∀ s : ℕ, ∀ i : ι, ∃ m, n s ≤ m ∧ m < n (s + 1) ∧ k m = i) (t : ℕ) :
    syncIter ρ E₀ t ⊆ seqRun ρ k E₀ (n t) :=
  LoopTransformer.syncIter_subset_seqRun_of_windows hρ hE₀ hwin t

/-- **`thm:order` (d), rate.** On a finite set of facts, a run that applies every rule in
each window has reached the closure after `D(x)` windows, and stays there: `E_j = Γ^∞` for
every `j ≥ n (D(x))`. -/
theorem thm_order_d_closure {U : Type*} {ι : Type*} {T : Set U} {ρ : ι → Set U → Set U}
    {E₀ : Set U} [Finite U] (hρ : ∀ k, IsRule T (ρ k))
    (hE₀ : E₀ ⊆ T) {k : ℕ → ι} {n : ℕ → ℕ}
    (hwin : ∀ s : ℕ, ∀ i : ι, ∃ m, n s ≤ m ∧ m < n (s + 1) ∧ k m = i) {j : ℕ}
    (hj : n (depth ρ E₀) ≤ j) :
    seqRun ρ k E₀ j = ruleClosure ρ E₀ :=
  LoopTransformer.seqRun_eq_ruleClosure_of_windows hρ hE₀ hwin hj

/-- **Sweeps and synchronous rounds.** For the sweep `Ψ` along a list `l` that contains
every index, `Γ^t(E₀) ⊆ Ψ^t(E₀) ⊆ Γ^{|l| t}(E₀)`. -/
theorem thm_sweep_sandwich {U : Type*} {ι : Type*} {T : Set U} {ρ : ι → Set U → Set U}
    {E₀ : Set U} (hρ : ∀ k, IsRule T (ρ k)) (hE₀ : E₀ ⊆ T)
    {l : List ι} (hl : ∀ i, i ∈ l) (t : ℕ) :
    syncIter ρ E₀ t ⊆ (sweep ρ l)^[t] E₀ ∧
      (sweep ρ l)^[t] E₀ ⊆ syncIter ρ E₀ (l.length * t) :=
  LoopTransformer.syncIter_subset_sweep_iterate hρ hE₀ hl t

/-- **Loops of a sweep and depth.** With `L` the number of loops until the sweep along `l`
is stationary (the depth of the one-rule family of the sweep) and `D` the depth of the
family: `L ≤ D ≤ |l| L`. -/
theorem thm_sweep_depth {U : Type*} {ι : Type*} {T : Set U} {ρ : ι → Set U → Set U}
    {E₀ : Set U} [Finite U] [Nonempty ι] (hρ : ∀ k, IsRule T (ρ k)) (hE₀ : E₀ ⊆ T)
    {l : List ι} (hl : ∀ i, i ∈ l) :
    depth (fun _ : Unit => sweep ρ l) E₀ ≤ depth ρ E₀ ∧
      depth ρ E₀ ≤ l.length * depth (fun _ : Unit => sweep ρ l) E₀ :=
  LoopTransformer.depth_sweep hρ hE₀ hl

end RulesSweep

/-! ## Sec. 3.2: the singles rules of a unit system and the loop map `Φ`, `thm:block` 1–3
(`Sudoku.Rules`) -/

section SudokuRules

/-- Elimination `𝖤` is a rule: for every unit system it is inflationary, monotone and
sound on the states that are sound for a valid filled grid. -/
theorem lem_elim_rule {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {a : C → Fin N}
    (ha : S.IsValid a) : IsRule (trueFacts a) S.elim :=
  LoopTransformer.UnitSystem.elim_isRule S ha

/-- The hidden single rule `𝖧` is a rule: for every unit system it is inflationary,
monotone and sound on the states that are sound for a valid filled grid. -/
theorem lem_hid_rule {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {a : C → Fin N}
    (ha : S.IsValid a) : IsRule (trueFacts a) S.hid :=
  LoopTransformer.UnitSystem.hid_isRule S ha

/-- **`thm:block`, part 1 (states).** For a solvable puzzle of a unit system (the cells
may be infinite) the states `Φ^t(G)` are sound and their candidates only decrease. -/
theorem thm_block_1 {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {a : C → Fin N}
    {x : C → Option (Fin N)} (ha : S.IsSolution x a) (t : ℕ) :
    S.Phi^[t] (givens x) ⊆ trueFacts a ∧ S.Phi^[t] (givens x) ⊆ S.Phi^[t + 1] (givens x) :=
  LoopTransformer.UnitSystem.phi_iterate_sound S ha t

/-- **`thm:block`, part 2.** With `Φ = 𝖧 ∘ 𝖤` and `Ψ = 𝖤 ∘ 𝖧`,
`Φ^t(G) ⊆ Ψ^t(𝖤(G)) = 𝖤(Φ^t(G)) ⊆ Φ^{t+1}(G)`. -/
theorem thm_block_2 {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {a : C → Fin N}
    {x : C → Option (Fin N)} (ha : S.IsSolution x a) (t : ℕ) :
    S.Phi^[t] (givens x) ⊆ S.Psi^[t] (S.elim (givens x)) ∧
      S.Psi^[t] (S.elim (givens x)) = S.elim (S.Phi^[t] (givens x)) ∧
      S.elim (S.Phi^[t] (givens x)) ⊆ S.Phi^[t + 1] (givens x) :=
  LoopTransformer.UnitSystem.phi_sandwich S ha t

/-- The loop map and the synchronous update `Γ = 𝖤 ∪ 𝖧` of Section 2 are interleaved:
`Γ^t(G) ⊆ Φ^t(G) ⊆ Γ^{2t}(G)`. -/
theorem lem_phi_sync {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {a : C → Fin N}
    {x : C → Option (Fin N)} (ha : S.IsSolution x a) (t : ℕ) :
    syncIter S.singlesRules (givens x) t ⊆ S.Phi^[t] (givens x) ∧
      S.Phi^[t] (givens x) ⊆ syncIter S.singlesRules (givens x) (2 * t) :=
  LoopTransformer.UnitSystem.syncIter_subset_phi_iterate S ha t

/-- **`thm:block`, part 3 (fixed point).** For a unit system with finitely many cells, the
iteration of `Φ` from `G` reaches a fixed point, and every fixed point
`Φ^{t+1}(G) = Φ^t(G)` is the closure of `G` under the singles rules `{𝖤, 𝖧}`. -/
theorem thm_block_3a {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {a : C → Fin N}
    {x : C → Option (Fin N)} [Finite C] (ha : S.IsSolution x a) :
    (∃ t, S.Phi^[t + 1] (givens x) = S.Phi^[t] (givens x)) ∧
      ∀ t, S.Phi^[t + 1] (givens x) = S.Phi^[t] (givens x) →
        S.Phi^[t] (givens x) = ruleClosure S.singlesRules (givens x) :=
  LoopTransformer.UnitSystem.phi_fixed_point S ha

/-- **`thm:block`, part 3 (confirmed cells).** The cells confirmed by the reference
propagation up to round `r` are exactly the cells with one candidate in `Φ^r(G)`. -/
theorem thm_block_3b {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N)
    (x : C → Option (Fin N)) (r : ℕ) :
    S.confirmed x r = {c | IsSingle (S.Phi^[r] (givens x)) c} :=
  LoopTransformer.UnitSystem.confirmed_eq S x r

/-- **`thm:block`, part 3 (puzzles closed by singles).** On a puzzle closed by singles
(unit system with finitely many cells) the first loop at which every cell has one candidate
is `D_s(x)`. -/
theorem thm_block_3c {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {a : C → Fin N}
    {x : C → Option (Fin N)} [Finite C] (ha : S.IsSolution x a)
    (hclosed : Decided (ruleClosure S.singlesRules (givens x))) :
    IsLeast {t | Decided (S.Phi^[t] (givens x))} (S.singlesDepth x) :=
  LoopTransformer.UnitSystem.isLeast_decided_singlesDepth S ha hclosed

/-- **`thm:block`, part 3 (general puzzles).** For a solvable puzzle of a unit system with
finitely many cells, the state stops changing after `D_s(x)` or `D_s(x) + 1` loops. -/
theorem thm_block_3d {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {a : C → Fin N}
    {x : C → Option (Fin N)} [Finite C] (ha : S.IsSolution x a) :
    IsLeast {t | S.Phi^[t + 1] (givens x) = S.Phi^[t] (givens x)} (S.singlesDepth x) ∨
      IsLeast {t | S.Phi^[t + 1] (givens x) = S.Phi^[t] (givens x)} (S.singlesDepth x + 1) :=
  LoopTransformer.UnitSystem.isLeast_stable_singlesDepth S ha

end SudokuRules

/-! ## Sec. 3.2: the number of loops and the depth (`Sudoku.Depth`) -/

section SudokuDepth

/-- **`thm:block`, part 3 (number of loops).** For a solvable puzzle of a unit system with
finitely many cells, the number of loops until `Φ` becomes stationary, that is, the depth
of the one-rule family `{Φ}`, is `D_s(x)` or `D_s(x) + 1`. -/
theorem thm_block_3_depth {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {a : C → Fin N}
    {x : C → Option (Fin N)} [Finite C] (ha : S.IsSolution x a) :
    depth (fun _ : Unit => S.Phi) (givens x) = S.singlesDepth x ∨
      depth (fun _ : Unit => S.Phi) (givens x) = S.singlesDepth x + 1 :=
  LoopTransformer.UnitSystem.depth_phi_eq S ha

/-- **Loops and rule depth.** With `L` the depth of the one-rule family `{Φ}` and `D` the
depth of the family `{𝖤, 𝖧}` of Section 2 on a solvable puzzle of a unit system with
finitely many cells: `L ≤ D ≤ 2 L`. -/
theorem thm_block_3_depth_rules {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N)
    {a : C → Fin N} {x : C → Option (Fin N)} [Finite C] (ha : S.IsSolution x a) :
    depth (fun _ : Unit => S.Phi) (givens x) ≤ depth S.singlesRules (givens x) ∧
      depth S.singlesRules (givens x) ≤ 2 * depth (fun _ : Unit => S.Phi) (givens x) :=
  LoopTransformer.UnitSystem.depth_phi_le_depth_singlesRules S ha

end SudokuDepth

/-! ## Appendix A.2: the weight-tied block, `thm:block` (construction) (`Block.Construction`) -/

section BlockConstruction

/-- **Precision of one head.** For values in `[0, 1]`, `N` times the output of the softmax
head `u` differs from the sum of the values over the unit by at most `2 |C| e^{-β}` (for
Sudoku, `2 N² e^{-β}`). -/
theorem lem_attn_precision {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {β : ℝ}
    [Fintype C] [Fintype B] [DecidableEq B] (hβ : 0 ≤ β)
    (v : Tokens C N) (hv : ∀ j k, 0 ≤ v j k ∧ v j k ≤ 1) (u : κ) (i : C) (k : Fin N) :
    |(N : ℝ) * S.attn β u v i k
        - ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), v j k|
      ≤ 2 * (Fintype.card C : ℝ) * Real.exp (-β) :=
  LoopTransformer.UnitSystem.attn_precision S hβ v hv u i k

/-- **Precision of one head, sharp form.** For values in `[0, 1]`, `N` times the output of
the softmax head `u` differs from the sum of the values over the unit by at most
`(|C| - N) e^{-β}`, where `|C|` is the number of tokens (for Sudoku, `(N² - N) e^{-β}`). -/
theorem lem_attn_precision_sharp {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {β : ℝ}
    [Fintype C] [Fintype B] [DecidableEq B] (hβ : 0 ≤ β)
    (v : Tokens C N) (hv : ∀ j k, 0 ≤ v j k ∧ v j k ≤ 1) (u : κ) (i : C) (k : Fin N) :
    |(N : ℝ) * S.attn β u v i k
        - ∑ j ∈ Finset.univ.filter (fun j => S.unit u j = S.unit u i), v j k|
      ≤ ((Fintype.card C : ℝ) - N) * Real.exp (-β) :=
  LoopTransformer.UnitSystem.attn_precision_sharp S hβ v hv u i k

/-- If `β ≥ log (4 |κ| |C|)` (for Sudoku, `log (12 N²)`), attention 1 with its MLPs
executes elimination `𝖤` exactly on the binary encoding of every state in which every cell
keeps a candidate (in particular, of every sound state). -/
theorem lem_elim_layer {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {β : ℝ}
    [Fintype C] [Fintype κ] [Fintype B] [DecidableEq B]
    (hβ : Real.log (4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ)) ≤ β)
    {E : Set (C × Fin N)} (hE : ∀ c, (cands E c).Nonempty) :
    S.elimLayer β (encode E) = encode (S.elim E) :=
  LoopTransformer.UnitSystem.elimLayer_encode S hβ hE

/-- If `β ≥ log (4 |κ| |C|)` (for Sudoku, `log (12 N²)`), attention 2 with its MLPs
executes the hidden single rule `𝖧` exactly on the binary encoding of every state, sound or
not. -/
theorem lem_hid_layer {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {β : ℝ}
    [Fintype C] [Fintype κ] [Fintype B] [DecidableEq B]
    (hβ : Real.log (4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ)) ≤ β)
    (E : Set (C × Fin N)) :
    S.hidLayer β (encode E) = encode (S.hid E) :=
  LoopTransformer.UnitSystem.hidLayer_encode S hβ E

/-- If `β ≥ log (4 |κ| |C|)` (for Sudoku, `log (12 N²)`), one loop of the block maps the
encoding of a state `E` in which every cell keeps a candidate (in particular, of a sound
state) to the encoding of `Φ(E)`. -/
theorem lem_block_encode {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {β : ℝ}
    [Fintype C] [Fintype κ] [Fintype B] [DecidableEq B]
    (hβ : Real.log (4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ)) ≤ β)
    {E : Set (C × Fin N)} (hE : ∀ c, (cands E c).Nonempty) :
    S.block β (encode E) = encode (S.Phi E) :=
  LoopTransformer.UnitSystem.block_encode S hβ hE

/-- **`thm:block` (construction).** For a unit system with `|κ|` kinds of units, `N` digits
and finitely many cells `C` (for Sudoku, `|κ| = 3` and `|C| = N²`), the block `F` built
from softmax attention with one-hot positional codes and ReLU, with attention scale
`β ≥ log (4 |κ| |C|)`, satisfies for every solvable puzzle and every `t`: the state of
`F^t` is the binary encoding of `Φ^t(G)`. -/
theorem thm_block {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {β : ℝ}
    [Fintype C] [Fintype κ] [Fintype B] [DecidableEq B]
    {a : C → Fin N} {x : C → Option (Fin N)} (ha : S.IsSolution x a)
    (hβ : Real.log (4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ)) ≤ β) (t : ℕ) :
    (S.block β)^[t] (encode (givens x)) = encode (S.Phi^[t] (givens x)) :=
  LoopTransformer.UnitSystem.block_iterate S ha hβ t

/-- **`thm:block` (construction), general form.** For a unit system with finitely many
cells and the block `F` with attention scale `β ≥ log (4 |κ| |C|)`: for every puzzle,
solvable or not, the state of `F^t` is the binary encoding of `Φ^t(G)` as long as no cell
has lost all its candidates. -/
theorem thm_block_nonempty {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N) {β : ℝ}
    [Fintype C] [Fintype κ] [Fintype B] [DecidableEq B]
    (hβ : Real.log (4 * (Fintype.card κ : ℝ) * (Fintype.card C : ℝ)) ≤ β)
    (x : C → Option (Fin N)) (t : ℕ)
    (hne : ∀ s < t, ∀ c, (cands (S.Phi^[s] (givens x)) c).Nonempty) :
    (S.block β)^[t] (encode (givens x)) = encode (S.Phi^[t] (givens x)) :=
  LoopTransformer.UnitSystem.block_iterate_of_nonempty S hβ x t hne

/-- **`thm:block` for Sudoku, as stated in the paper.** For Sudoku on an `N × N` grid, the
block `F` (three heads per attention layer: rows, columns and boxes) with attention scale
`β ≥ log (24 N²)` satisfies for every solvable puzzle and every `t`: the state of `F^t` is
the binary encoding of `Φ^t(G)`. -/
theorem thm_block_sudoku {N : ℕ} (G : Grid N) {a : Cell N → Digit N} {x : Puzzle N}
    {β : ℝ} (ha : G.units.IsSolution x a)
    (hβ : Real.log (24 * (N : ℝ) ^ 2) ≤ β) (t : ℕ) :
    (G.units.block β)^[t] (encode (givens x)) = encode (G.units.Phi^[t] (givens x)) :=
  LoopTransformer.Grid.block_iterate G ha hβ t

/-- **`thm:block` for Sudoku, sharp scale.** For Sudoku on an `N × N` grid and the block
with attention scale `β ≥ log (12 N²)`, for every solvable puzzle and every `t`, the state
of `F^t` is the binary encoding of `Φ^t(G)`. -/
theorem thm_block_sudoku_sharp {N : ℕ} (G : Grid N) {a : Cell N → Digit N} {x : Puzzle N}
    {β : ℝ} (ha : G.units.IsSolution x a)
    (hβ : Real.log (12 * (N : ℝ) ^ 2) ≤ β) (t : ℕ) :
    (G.units.block β)^[t] (encode (givens x)) = encode (G.units.Phi^[t] (givens x)) :=
  LoopTransformer.Grid.block_iterate_sharp G ha hβ t

/-- **`thm:block` for Latin squares.** The block of the unit system of the Latin squares of
side `N` has two heads per attention layer (rows and columns); with `β ≥ log (8 N²)` it
executes singles propagation exactly on every solvable puzzle. -/
theorem thm_block_latin {N : ℕ} {a : Cell N → Fin N}
    {x : Cell N → Option (Fin N)} {β : ℝ} (ha : (UnitSystem.latinSquare N).IsSolution x a)
    (hβ : Real.log (8 * (N : ℝ) ^ 2) ≤ β) (t : ℕ) :
    ((UnitSystem.latinSquare N).block β)^[t] (encode (givens x))
      = encode ((UnitSystem.latinSquare N).Phi^[t] (givens x)) :=
  LoopTransformer.UnitSystem.latinSquare_block_iterate ha hβ t

end BlockConstruction

/-! ## Appendix A.3: potentials, Proposition `prop:potential` (`Chain.Potential`) -/

section ChainPotential

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-- For every realization of the chain, the tail of the hitting time is given by the
survival probabilities: `Pr_ν(T > t) = ∑ₛ ν(s) Pr_s(T > t)`. -/
theorem lem_hit_time_tail {S Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {h : ℕ → Ω → S} {ν : PMF S} {P : S → PMF S}
    [Countable S] (hc : IsMarkovChain Pr h ν P) (G : Set S) (t : ℕ) :
    Pr {ω | (t : ℕ∞) < hitTime h G ω} = ∑' s, ν s * survival P G t s :=
  LoopTransformer.measure_hitTime_gt hc G t

/-- **`prop:potential` (a).** If `V` is a potential with rate `ρ`, then
`Pr_ν(T > t) ≤ ρ^t ν V` for all `t`. -/
theorem prop_potential_a {S Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {h : ℕ → Ω → S} {ν : PMF S} {P : S → PMF S} {G : Set S}
    [Countable S] (hc : IsMarkovChain Pr h ν P) {ρ : ℝ≥0∞}
    {V : S → ℝ≥0∞} (hV : IsPotential P G ν ρ V) (t : ℕ) :
    Pr {ω | (t : ℕ∞) < hitTime h G ω} ≤ ρ ^ t * ∑' s, ν s * V s :=
  LoopTransformer.tail_le_of_potential hc hV t

/-- **`prop:potential` (a), from the drift alone.** If `V ≥ 1` and `P V ≤ ρ V` outside `G`,
then `Pr_ν(T > t) ≤ ρ^t ν V` for all `t`. Neither `V = 0` on `G` nor `ν V < ∞` nor any
condition on the transitions out of `G` is used. -/
theorem prop_potential_a_drift {S Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {h : ℕ → Ω → S} {ν : PMF S} {P : S → PMF S} {G : Set S}
    [Countable S] (hc : IsMarkovChain Pr h ν P) {ρ : ℝ≥0∞}
    {V : S → ℝ≥0∞} (h1 : ∀ s ∉ G, 1 ≤ V s) (hd : ∀ s ∉ G, ∑' s', P s s' * V s' ≤ ρ * V s)
    (t : ℕ) : Pr {ω | (t : ℕ∞) < hitTime h G ω} ≤ ρ ^ t * ∑' s, ν s * V s :=
  LoopTransformer.tail_le_of_drift hc h1 hd t

/-- **`prop:potential` (b).** If `Pr_ν(T > t) ≤ C q^t` for all `t` and `1 < r < 1/q`, then
`V(s) = E_s[r^T]` for `s ∉ G` and `V = 0` on `G` is a potential with rate `1/r`: `V ≥ 1`
outside `G`, `P V ≤ r⁻¹ V` outside `G` and `ν V < ∞`. The success set need not be
absorbing. -/
theorem prop_potential_b {S Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {h : ℕ → Ω → S} {ν : PMF S} {P : S → PMF S} {G : Set S}
    [Countable S] (hc : IsMarkovChain Pr h ν P)
    {C q r : ℝ≥0∞} (hC : C ≠ ∞) (hr : 1 < r) (hr' : r ≠ ∞)
    (hrq : r * q < 1) (htail : ∀ t : ℕ, Pr {ω | (t : ℕ∞) < hitTime h G ω} ≤ C * q ^ t) :
    IsPotential P G ν r⁻¹ (expMoment P G r) :=
  LoopTransformer.expMoment_isPotential hc hC hr hr' hrq htail

end ChainPotential

/-! ## Sec. 4.1: the curve of the unsolved fraction, Theorem `thm:reach` (a), (b) (`Chain.Reach`) -/

section ChainReach

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-- **`thm:reach` (a), monotonicity.** The unsolved fraction `Q_H` decreases in `H`. -/
theorem thm_reach_a_antitone {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure X) (κ : Kernel X Ω)
    (T : X → Ω → ℕ∞) : Antitone (unsolvedFraction μ κ T) :=
  LoopTransformer.unsolvedFraction_antitone μ κ T

/-- **`thm:reach` (a), limit.** `Q_H` converges, as `H → ∞`, to
`Q_∞ = E_{x∼μ} Pr(T_x = ∞)`. -/
theorem thm_reach_a {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (κ : Kernel X Ω) [IsFiniteKernel κ] (T : X → Ω → ℕ∞)
    (hT : ∀ H : ℕ, MeasurableSet {p : X × Ω | (H : ℕ∞) < T p.1 p.2}) :
    Tendsto (unsolvedFraction μ κ T) atTop (𝓝 (unsolvedLimit μ κ T)) :=
  LoopTransformer.unsolvedFraction_tendsto μ κ T hT

/-- **`thm:reach` (b).** On a finite state space the following are equivalent: (i) the
success time is finite almost surely; (ii) it has a geometric tail; (iii) a potential
exists. -/
theorem thm_reach_b {S Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {h : ℕ → Ω → S} {ν : PMF S} {P : S → PMF S} {G : Set S}
    [Finite S] (hc : IsMarkovChain Pr h ν P) :
    List.TFAE [Pr {ω | hitTime h G ω < ⊤} = 1, HasGeometricTail Pr (hitTime h G),
      HasPotential P G ν] :=
  LoopTransformer.reach_tfae hc

/-- **`thm:reach` (b), finitely many visited states.** On a countable state space on which
the chain visits only finitely many states outside the success set (there is a set `Z` that
contains the support of `ν`, is closed under the transitions from states outside `G`, and
has finitely many states outside `G`), the following are equivalent: (i) the success time
is finite almost surely; (ii) it has a geometric tail; (iii) a potential exists. -/
theorem thm_reach_b_visits {S Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {h : ℕ → Ω → S} {ν : PMF S} {P : S → PMF S} {G : Set S}
    [Countable S] (hc : IsMarkovChain Pr h ν P) {Z : Set S}
    (hν : ∀ s, ν s ≠ 0 → s ∈ Z) (hZ : ∀ s ∈ Z, s ∉ G → ∀ s', P s s' ≠ 0 → s' ∈ Z)
    (hfin : (Z \ G).Finite) :
    List.TFAE [Pr {ω | hitTime h G ω < ⊤} = 1, HasGeometricTail Pr (hitTime h G),
      HasPotential P G ν] :=
  LoopTransformer.reach_tfae_of_finite_visits hc hν hZ hfin

/-- **`thm:reach` (b) on a countable state space.** The success time has a geometric tail
if and only if a potential exists. Finiteness of the state space is not used, and `G` need
not be absorbing. -/
theorem thm_reach_b_countable {S Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {h : ℕ → Ω → S} {ν : PMF S} {P : S → PMF S} {G : Set S}
    [Countable S] (hc : IsMarkovChain Pr h ν P) :
    HasGeometricTail Pr (hitTime h G) ↔ HasPotential P G ν :=
  LoopTransformer.hasGeometricTail_iff_hasPotential hc

/-- **`thm:reach` (b) on a countable state space.** A geometric tail of the success time
implies almost sure success. -/
theorem thm_reach_b_countable_tail {S Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {h : ℕ → Ω → S} {ν : PMF S} {P : S → PMF S} {G : Set S}
    [Countable S]
    (hc : IsMarkovChain Pr h ν P) (hT : HasGeometricTail Pr (hitTime h G)) :
    Pr {ω | hitTime h G ω < ⊤} = 1 :=
  LoopTransformer.measure_hitTime_lt_top_eq_one_of_hasGeometricTail hc hT

/-- **`thm:reach` (b) on a countable state space.** If a potential exists, success is
almost sure. -/
theorem thm_reach_b_countable_potential {S Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {h : ℕ → Ω → S} {ν : PMF S} {P : S → PMF S} {G : Set S}
    [Countable S]
    (hc : IsMarkovChain Pr h ν P) (hV : HasPotential P G ν) :
    Pr {ω | hitTime h G ω < ⊤} = 1 :=
  LoopTransformer.measure_hitTime_lt_top_eq_one_of_hasPotential hc hV

/-- **`thm:reach` (b) on a countable state space.** An input that stays unsolved with
positive probability has no potential. -/
theorem thm_reach_b_countable_no_potential {S Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} {h : ℕ → Ω → S} {ν : PMF S} {P : S → PMF S} {G : Set S}
    [Countable S] (hc : IsMarkovChain Pr h ν P)
    (hpos : 0 < Pr {ω | hitTime h G ω = ⊤}) : ¬ HasPotential P G ν :=
  LoopTransformer.not_hasPotential_of_measure_pos hc hpos

/-- **`thm:reach` (b), inputs without a potential.** On a finite state space an input has
no potential exactly when it stays unsolved with positive probability. -/
theorem thm_reach_b_no_potential {S Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {h : ℕ → Ω → S} {ν : PMF S} {P : S → PMF S} {G : Set S}
    [Finite S] (hc : IsMarkovChain Pr h ν P) :
    ¬ HasPotential P G ν ↔ 0 < Pr {ω | hitTime h G ω = ⊤} :=
  LoopTransformer.not_hasPotential_iff hc

/-- **`thm:reach` (b), inputs without a potential, finitely many visited states.** On a
countable state space on which the chain visits only finitely many states outside the
success set, an input has no potential exactly when it stays unsolved with positive
probability. -/
theorem thm_reach_b_no_potential_visits {S Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
    {h : ℕ → Ω → S} {ν : PMF S} {P : S → PMF S} {G : Set S}
    [Countable S] (hc : IsMarkovChain Pr h ν P)
    {Z : Set S} (hν : ∀ s, ν s ≠ 0 → s ∈ Z)
    (hZ : ∀ s ∈ Z, s ∉ G → ∀ s', P s s' ≠ 0 → s' ∈ Z) (hfin : (Z \ G).Finite) :
    ¬ HasPotential P G ν ↔ 0 < Pr {ω | hitTime h G ω = ⊤} :=
  LoopTransformer.not_hasPotential_iff_of_finite_visits hc hν hZ hfin

/-- **`thm:reach` (b), consequence.** On a finite state space, the mass of the inputs
without a potential equals the mass of the inputs that stay unsolved with positive
probability. -/
theorem thm_reach_b_mass {S Ω X : Type*} [MeasurableSpace Ω]
    [Finite S] [MeasurableSpace X] (μ : Measure X)
    (κ : Kernel X Ω) (h : X → ℕ → Ω → S) (ν : X → PMF S) (P : X → S → PMF S) (G : X → Set S)
    (hc : ∀ x, IsMarkovChain (κ x) (h x) (ν x) (P x)) :
    μ {x | ¬ HasPotential (P x) (G x) (ν x)}
      = μ {x | 0 < κ x {ω | hitTime (h x) (G x) ω = ⊤}} :=
  LoopTransformer.measure_no_potential_eq μ κ h ν P G hc

/-- **`thm:reach` (b), consequence, finitely many visited states.** On a countable state
space on which, for every input, the chain visits only finitely many states outside the
success set, the mass of the inputs without a potential equals the mass of the inputs that
stay unsolved with positive probability. The finite sets `Z x \ G x` may depend on the
input and need not be bounded. -/
theorem thm_reach_b_mass_visits {S Ω X : Type*} [MeasurableSpace Ω]
    [Countable S] [MeasurableSpace X]
    (μ : Measure X) (κ : Kernel X Ω) (h : X → ℕ → Ω → S) (ν : X → PMF S) (P : X → S → PMF S)
    (G : X → Set S) (hc : ∀ x, IsMarkovChain (κ x) (h x) (ν x) (P x)) (Z : X → Set S)
    (hν : ∀ x s, ν x s ≠ 0 → s ∈ Z x)
    (hZ : ∀ x, ∀ s ∈ Z x, s ∉ G x → ∀ s', P x s s' ≠ 0 → s' ∈ Z x)
    (hfin : ∀ x, (Z x \ G x).Finite) :
    μ {x | ¬ HasPotential (P x) (G x) (ν x)}
      = μ {x | 0 < κ x {ω | hitTime (h x) (G x) ω = ⊤}} :=
  LoopTransformer.measure_no_potential_eq_of_finite_visits μ κ h ν P G hc Z hν hZ hfin

/-- **`thm:reach` (b), consequence.** The plateau `Q_∞` is at most the mass of the inputs
that stay unsolved with positive probability. No measurability of the success time is
needed. -/
theorem thm_reach_b_le {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure X) (κ : Kernel X Ω)
    [IsMarkovKernel κ] (T : X → Ω → ℕ∞) :
    unsolvedLimit μ κ T ≤ μ {x | 0 < κ x {ω | T x ω = ⊤}} :=
  LoopTransformer.unsolvedLimit_le_measure_pos μ κ T

/-- **`thm:reach` (b), consequence.** Equality holds if success does not depend on the
initial state: `Pr(T_x = ∞) ∈ {0, 1}` for almost every `x`. -/
theorem thm_reach_b_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure X) (κ : Kernel X Ω)
    [IsSFiniteKernel κ] (T : X → Ω → ℕ∞)
    (hT : ∀ H : ℕ, MeasurableSet {p : X × Ω | (H : ℕ∞) < T p.1 p.2})
    (h01 : ∀ᵐ x ∂μ, κ x {ω | T x ω = ⊤} = 0 ∨ κ x {ω | T x ω = ⊤} = 1) :
    unsolvedLimit μ κ T = μ {x | 0 < κ x {ω | T x ω = ⊤}} :=
  LoopTransformer.unsolvedLimit_eq_measure_pos μ κ T hT h01

/-- **`thm:reach` (b), consequence on a countable state space.** The plateau `Q_∞` is at
most the mass of the inputs without a potential. Neither finiteness of the state space nor
absorption nor any measurability beyond the chains themselves is needed. -/
theorem thm_reach_b_plateau_countable {S Ω X : Type*} [MeasurableSpace Ω]
    [Countable S] [MeasurableSpace X]
    (μ : Measure X) (κ : Kernel X Ω) (h : X → ℕ → Ω → S) (ν : X → PMF S) (P : X → S → PMF S)
    (G : X → Set S) (hc : ∀ x, IsMarkovChain (κ x) (h x) (ν x) (P x)) :
    unsolvedLimit μ κ (fun x => hitTime (h x) (G x))
      ≤ μ {x | ¬ HasPotential (P x) (G x) (ν x)} :=
  LoopTransformer.unsolvedLimit_le_measure_no_potential μ κ h ν P G hc

end ChainReach

/-! ## Sec. 4.1: sound propagation, Theorem `thm:reach` (c) (`Reach.Sound`) -/

section ReachSound

open MeasureTheory
open scoped ENNReal

/-- **`thm:reach` (c), success time on solvable inputs.** For the model that executes the
synchronous update `Γ` and whose readout decides a cell only when it has one candidate,
`T_x = D(x)` on the `ℛ`-solvable inputs. -/
theorem thm_reach_c_solvable {C D ι : Type*} {ρ : ι → Set (C × D) → Set (C × D)}
    {E₀ : Set (C × D)} {a : C → D} [Finite C] [Finite D] [Nonempty ι]
    (hρ : ∀ k, IsRule (trueFacts a) (ρ k)) (hE₀ : E₀ ⊆ trueFacts a) (hs : Solvable ρ E₀) :
    propTime ρ E₀ = depth ρ E₀ :=
  LoopTransformer.propTime_eq_depth hρ hE₀ hs

/-- **`thm:reach` (c), success time on the other inputs.** `T_x = ∞` outside the
`ℛ`-solvable class. -/
theorem thm_reach_c_unsolvable {C D ι : Type*} {ρ : ι → Set (C × D) → Set (C × D)}
    {E₀ : Set (C × D)} {a : C → D}
    (hρ : ∀ k, IsRule (trueFacts a) (ρ k)) (hE₀ : E₀ ⊆ trueFacts a)
    (hs : ¬ Solvable ρ E₀) : propTime ρ E₀ = ⊤ :=
  LoopTransformer.propTime_eq_top hρ hE₀ hs

/-- **`thm:reach` (c), statistical solvability.** `SS_H(μ) = μ(𝒞_ℛ ∩ {D ≤ H})` and
`SS_∞(μ) = μ(𝒞_ℛ)`. -/
theorem thm_reach_c_ss {C D ι : Type*}
    [Finite C] [Finite D] [Nonempty ι] {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ρ : X → ι → Set (C × D) → Set (C × D)) (E₀ : X → Set (C × D))
    (a : X → C → D) (hρ : ∀ x k, IsRule (trueFacts (a x)) (ρ x k))
    (hE₀ : ∀ x, E₀ x ⊆ trueFacts (a x)) :
    (∀ H : ℕ, μ {x | propTime (ρ x) (E₀ x) ≤ H}
        = μ ({x | Solvable (ρ x) (E₀ x)} ∩ {x | depth (ρ x) (E₀ x) ≤ H})) ∧
      μ {x | propTime (ρ x) (E₀ x) < ⊤} = μ {x | Solvable (ρ x) (E₀ x)} :=
  LoopTransformer.solvability_eq μ ρ E₀ a hρ hE₀

/-- **`thm:reach` (c), no potential outside the solvable class.** For the stopped
propagation model, inputs outside `𝒞_ℛ` have no potential. -/
theorem thm_reach_c_no_potential {C D ι : Type*} {ρ : ι → Set (C × D) → Set (C × D)}
    {E₀ : Set (C × D)} {a : C → D}
    (hρ : ∀ k, IsRule (trueFacts a) (ρ k)) (hE₀ : E₀ ⊆ trueFacts a) (hs : ¬ Solvable ρ E₀) :
    ¬ HasPotential (fun E => PMF.pure (propStep ρ E)) {E | Decided E} (PMF.pure E₀) :=
  LoopTransformer.not_hasPotential_of_not_solvable hρ hE₀ hs

/-- **`thm:reach` (c), no potential outside the solvable class, for a step map that follows
the synchronous update.** The step map `F` only has to send `Γ^t(E₀)` to `Γ^{t+1}(E₀)` as
long as `Γ^t(E₀)` is not decided; the stopped model and `Γ` itself do. Outside `𝒞_ℛ` the
deterministic chain `E ↦ F(E)` started at `E₀` has no potential. -/
theorem thm_reach_c_no_potential_step {C D ι : Type*} {ρ : ι → Set (C × D) → Set (C × D)}
    {E₀ : Set (C × D)} {a : C → D} {F : Set (C × D) → Set (C × D)}
    (hF : ∀ t, ¬ Decided (syncIter ρ E₀ t) → F (syncIter ρ E₀ t) = syncIter ρ E₀ (t + 1))
    (hρ : ∀ k, IsRule (trueFacts a) (ρ k)) (hE₀ : E₀ ⊆ trueFacts a) (hs : ¬ Solvable ρ E₀) :
    ¬ HasPotential (fun E => PMF.pure (F E)) {E | Decided E} (PMF.pure E₀) :=
  LoopTransformer.not_hasPotential_of_not_solvable_of_step hF hρ hE₀ hs

/-- **`thm:reach` (c), the potential inside the solvable class.** For every rate
`0 < r < 1`, `V(Γ^t) = r^{-(D - t)}` for `t < D` and `V = 0` on the decided states define a
potential. -/
theorem thm_reach_c_potential {C D ι : Type*} {ρ : ι → Set (C × D) → Set (C × D)}
    {E₀ : Set (C × D)} {a : C → D} [Finite C] [Finite D] [Nonempty ι]
    (hρ : ∀ k, IsRule (trueFacts a) (ρ k)) (hE₀ : E₀ ⊆ trueFacts a) (hs : Solvable ρ E₀)
    {r : ℝ≥0∞} (hr0 : 0 < r) (hr1 : r < 1) :
    IsPotential (fun E => PMF.pure (propStep ρ E)) {E | Decided E} (PMF.pure E₀) r
      (propPotential ρ E₀ r) :=
  LoopTransformer.propPotential_isPotential hρ hE₀ hs hr0 hr1

/-- **`thm:reach` (c), the potential inside the solvable class, for a step map that follows
the synchronous update.** The step map `F` only has to send `Γ^t(E₀)` to `Γ^{t+1}(E₀)` as
long as `Γ^t(E₀)` is not decided. For every rate `0 < r < 1`, `V(Γ^t) = r^{-(D - t)}` for
`t < D` and `V = 0` on the decided states define a potential of the chain `E ↦ F(E)`. -/
theorem thm_reach_c_potential_step {C D ι : Type*} {ρ : ι → Set (C × D) → Set (C × D)}
    {E₀ : Set (C × D)} {a : C → D} [Finite C] [Finite D] [Nonempty ι]
    {F : Set (C × D) → Set (C × D)}
    (hF : ∀ t, ¬ Decided (syncIter ρ E₀ t) → F (syncIter ρ E₀ t) = syncIter ρ E₀ (t + 1))
    (hρ : ∀ k, IsRule (trueFacts a) (ρ k)) (hE₀ : E₀ ⊆ trueFacts a) (hs : Solvable ρ E₀)
    {r : ℝ≥0∞} (hr0 : 0 < r) (hr1 : r < 1) :
    IsPotential (fun E => PMF.pure (F E)) {E | Decided E} (PMF.pure E₀) r
      (propPotential ρ E₀ r) :=
  LoopTransformer.propPotential_isPotential_of_step hF hρ hE₀ hs hr0 hr1

end ReachSound

/-! ## Sec. 5.1: types, coverage and transfer, Theorem `thm:types` (`Local.Coverage`) -/

section LocalCoverage

open MeasureTheory
open scoped ENNReal

/-- **`thm:types` (a), gap.** For every distribution `μ` and every `H`,
`Q_H(f̂; μ) ≤ Q*_H(μ) + Pr_{x∼μ}(x visits Δ by time H)` with `Δ = {σ | f̂ σ ≠ f* σ}`. -/
theorem thm_types_a {X I A Sig : Type*} (M : LocalModel X I A Sig)
    [MeasurableSpace X] (fstar fhat : Sig → A) (μ : Measure X)
    (H : ℕ) :
    M.unsolved fhat μ H
      ≤ M.unsolved fstar μ H + μ {x | M.Visits fstar x H {σ | fhat σ ≠ fstar σ}} :=
  LoopTransformer.LocalModel.unsolved_le_add_visits M fstar fhat μ H

/-- **`thm:types` (a), gap, converse inequality.** The gap of (a) is two-sided:
`Q*_H(μ) ≤ Q_H(f̂; μ) + Pr_{x∼μ}(x visits Δ by time H)`. -/
theorem thm_types_a_converse {X I A Sig : Type*} (M : LocalModel X I A Sig)
    [MeasurableSpace X] (fstar fhat : Sig → A)
    (μ : Measure X) (H : ℕ) :
    M.unsolved fstar μ H
      ≤ M.unsolved fhat μ H + μ {x | M.Visits fstar x H {σ | fhat σ ≠ fstar σ}} :=
  LoopTransformer.LocalModel.unsolved_ref_le_add_visits M fstar fhat μ H

/-- **`thm:types` (b), learning on an easy distribution.** With probability at least
`1 - (L̄ / p) e^{-pn}` over `n` independent inputs from `μe`, every rule that is consistent
with the training data agrees with the reference on `Σ_p`. -/
theorem thm_types_b {X I A Sig : Type*} (M : LocalModel X I A Sig)
    [MeasurableSpace X] (fstar : Sig → A) (μe : Measure X)
    [IsProbabilityMeasure μe] (H₀ n : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hmeas : ∀ σ, MeasurableSet {x | M.Visits fstar x H₀ {σ}}) :
    1 - M.meanTypes fstar μe H₀ / ENNReal.ofReal p * ENNReal.ofReal (Real.exp (-(p * n)))
      ≤ (Measure.pi fun _ : Fin n => μe)
          {ω | ∀ fhat : Sig → A, M.Consistent fstar H₀ ω fhat →
            ∀ σ ∈ M.frequentTypes fstar μe H₀ (ENNReal.ofReal p), fhat σ = fstar σ} :=
  LoopTransformer.LocalModel.coverage M fstar μe H₀ n hp0 hmeas

/-- **`thm:types` (b), observed types.** With probability at least `1 - |Σ_p| e^{-pn}` over
`n` independent inputs from `μe`, every type of `Σ_p` is visited by some training input. No
assumption on `p`; only the types of `Σ_p` need (null) measurable visit sets. -/
theorem thm_types_b_observed {X I A Sig : Type*} (M : LocalModel X I A Sig)
    [MeasurableSpace X] (fstar : Sig → A) (μe : Measure X)
    [IsProbabilityMeasure μe] (H₀ n : ℕ) {p : ℝ}
    (hmeas : ∀ σ ∈ M.frequentTypes fstar μe H₀ (ENNReal.ofReal p),
      NullMeasurableSet {x | M.Visits fstar x H₀ {σ}} μe) :
    1 - ((M.frequentTypes fstar μe H₀ (ENNReal.ofReal p)).encard : ℝ≥0∞)
        * ENNReal.ofReal (Real.exp (-(p * n)))
      ≤ (Measure.pi fun _ : Fin n => μe)
          {ω | ∀ σ ∈ M.frequentTypes fstar μe H₀ (ENNReal.ofReal p),
            ∃ j, M.Visits fstar (ω j) H₀ {σ}} :=
  LoopTransformer.LocalModel.coverage_observed M fstar μe H₀ n hmeas

/-- **`thm:types` (c), transfer to a hard distribution.** If `f̂` agrees with the
reference on `Σ_p`, then for every distribution `μh` and every `H`,
`Q_H(f̂; μh) ≤ Q*_H(μh) + Pr_{x∼μh}(x visits Σ ∖ Σ_p by time H)`. -/
theorem thm_types_c {X I A Sig : Type*} (M : LocalModel X I A Sig)
    [MeasurableSpace X] (fstar fhat : Sig → A) (μe : Measure X) (H₀ : ℕ)
    (p : ℝ≥0∞) (hagree : ∀ σ ∈ M.frequentTypes fstar μe H₀ p, fhat σ = fstar σ)
    (μh : Measure X) (H : ℕ) :
    M.unsolved fhat μh H
      ≤ M.unsolved fstar μh H + μh {x | M.Visits fstar x H (M.frequentTypes fstar μe H₀ p)ᶜ} :=
  LoopTransformer.LocalModel.transfer M fstar fhat μe H₀ p hagree μh H

/-- **`thm:types` (c), for an arbitrary set of covered types.** If `f̂` agrees with the
reference on a set `S` of types, then for every distribution `μ` and every `H`,
`Q_H(f̂; μ) ≤ Q*_H(μ) + Pr_{x∼μ}(x visits Σ ∖ S by time H)`. -/
theorem thm_types_c_set {X I A Sig : Type*} (M : LocalModel X I A Sig)
    [MeasurableSpace X] (fstar fhat : Sig → A)
    (S : Set Sig) (hagree : ∀ σ ∈ S, fhat σ = fstar σ) (μ : Measure X) (H : ℕ) :
    M.unsolved fhat μ H ≤ M.unsolved fstar μ H + μ {x | M.Visits fstar x H Sᶜ} :=
  LoopTransformer.LocalModel.unsolved_le_add_visits_compl M fstar fhat S hagree μ H

/-- **`thm:types` (b) and (c) together.** With probability at least `1 - (L̄ / p) e^{-pn}`
over the training inputs, every consistent rule satisfies the transfer bound for every hard
distribution and every `H`. -/
theorem thm_types_bc {X I A Sig : Type*} (M : LocalModel X I A Sig)
    [MeasurableSpace X] (fstar : Sig → A) (μe : Measure X)
    [IsProbabilityMeasure μe] (H₀ n : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hmeas : ∀ σ, MeasurableSet {x | M.Visits fstar x H₀ {σ}}) :
    1 - M.meanTypes fstar μe H₀ / ENNReal.ofReal p * ENNReal.ofReal (Real.exp (-(p * n)))
      ≤ (Measure.pi fun _ : Fin n => μe)
          {ω | ∀ fhat : Sig → A, M.Consistent fstar H₀ ω fhat →
            ∀ (μh : Measure X) (H : ℕ), M.unsolved fhat μh H ≤ M.unsolved fstar μh H
              + μh {x | M.Visits fstar x H
                  (M.frequentTypes fstar μe H₀ (ENNReal.ofReal p))ᶜ}} :=
  LoopTransformer.LocalModel.coverage_transfer M fstar μe H₀ n hp0 hmeas

/-- **`thm:types` (d), first half.** If inputs from `μe` visit the type `σ₀` with
probability `0` and `f'` differs from the reference only at `σ₀`, the training data are
almost surely the same under the two targets. -/
theorem thm_types_d_data {X I A Sig : Type*} (M : LocalModel X I A Sig)
    [MeasurableSpace X] (fstar f' : Sig → A) (σ₀ : Sig)
    (hf' : ∀ σ, σ ≠ σ₀ → f' σ = fstar σ) (μe : Measure X) [SigmaFinite μe]
    (H₀ n : ℕ) (hσ₀ : μe {x | M.Visits fstar x H₀ {σ₀}} = 0) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => μe),
      M.trainData f' H₀ ω = M.trainData fstar H₀ ω :=
  LoopTransformer.LocalModel.trainData_ae_eq M fstar f' σ₀ hf' μe H₀ n hσ₀

/-- **`thm:types` (d), first half, for a set of types.** If inputs from `μe` visit the set
of types on which `f'` differs from the reference with probability `0`, the training data
are almost surely the same under the two targets. The measure `μe` need not be a
probability measure. -/
theorem thm_types_d_data_set {X I A Sig : Type*} (M : LocalModel X I A Sig)
    [MeasurableSpace X] (fstar f' : Sig → A)
    (μe : Measure X) [SigmaFinite μe] (H₀ n : ℕ)
    (hΔ : μe {x | M.Visits fstar x H₀ {σ | f' σ ≠ fstar σ}} = 0) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => μe),
      M.trainData f' H₀ ω = M.trainData fstar H₀ ω :=
  LoopTransformer.LocalModel.trainData_ae_eq_of_visits_null M fstar f' μe H₀ n hΔ

/-- **`thm:types` (d), uncovered types cannot be learned.** For every (possibly
randomized) learner, the larger of the two error probabilities, under the targets `f*` and
`f'`, is at least half the probability that the two targets give different outputs after
`H` loops on a hard input. The probability is over the randomness `ξ ∼ π` of the learner,
the training inputs `ω ∼ μe^n` and the test input `x ∼ μh`. -/
theorem thm_types_d {X I A Sig : Type*} (M : LocalModel X I A Sig)
    [MeasurableSpace X] (fstar f' : Sig → A) (σ₀ : Sig)
    (hf' : ∀ σ, σ ≠ σ₀ → f' σ = fstar σ) (μe : Measure X) [IsProbabilityMeasure μe]
    (H₀ n : ℕ) (hσ₀ : μe {x | M.Visits fstar x H₀ {σ₀}} = 0)
    {Ξ : Type*} [MeasurableSpace Ξ] (π : Measure Ξ) [IsProbabilityMeasure π]
    (learner : Ξ → (Fin n → X) → (Fin n → Fin (H₀ + 1) → I → A) → Sig → A)
    (μh : Measure X) [SFinite μh] (H : ℕ) :
    μh {x | M.run fstar x H ≠ M.run f' x H} / 2
      ≤ max
        (((π.prod (Measure.pi fun _ : Fin n => μe)).prod μh)
          {z | M.run (learner z.1.1 z.1.2 (M.trainData fstar H₀ z.1.2)) z.2 H
            ≠ M.run fstar z.2 H})
        (((π.prod (Measure.pi fun _ : Fin n => μe)).prod μh)
          {z | M.run (learner z.1.1 z.1.2 (M.trainData f' H₀ z.1.2)) z.2 H
            ≠ M.run f' z.2 H}) :=
  LoopTransformer.LocalModel.uncovered_lower_bound M fstar f' σ₀ hf' μe H₀ n hσ₀ π learner μh H

/-- **`thm:types` (d), general form.** Let `f'` be a rule such that inputs from `μe` visit
the types on which `f'` and the reference differ with probability `0`, and let `out f x` be
any output computed from a rule and an input. For every (possibly randomized) learner, the
sum of the two error probabilities, under the targets `f*` and `f'`, is at least the mass
of the test inputs on which the two targets give different outputs. The test measure `μh`
need not be a probability measure. -/
theorem thm_types_d_sum {X I A Sig : Type*} (M : LocalModel X I A Sig)
    [MeasurableSpace X] (fstar f' : Sig → A)
    (μe : Measure X) [IsProbabilityMeasure μe] (H₀ n : ℕ)
    (hΔ : μe {x | M.Visits fstar x H₀ {σ | f' σ ≠ fstar σ}} = 0)
    {Ξ : Type*} [MeasurableSpace Ξ] (π : Measure Ξ) [IsProbabilityMeasure π]
    (learner : Ξ → (Fin n → X) → (Fin n → Fin (H₀ + 1) → I → A) → Sig → A)
    (μh : Measure X) [SFinite μh] {B : Type*} (out : (Sig → A) → X → B) :
    μh {x | out fstar x ≠ out f' x}
      ≤ ((π.prod (Measure.pi fun _ : Fin n => μe)).prod μh)
          {z | out (learner z.1.1 z.1.2 (M.trainData fstar H₀ z.1.2)) z.2 ≠ out fstar z.2}
        + ((π.prod (Measure.pi fun _ : Fin n => μe)).prod μh)
          {z | out (learner z.1.1 z.1.2 (M.trainData f' H₀ z.1.2)) z.2 ≠ out f' z.2} :=
  LoopTransformer.LocalModel.uncovered_lower_bound_add M fstar f' μe H₀ n hΔ π learner μh out

end LocalCoverage

/-! ## Sec. 5.2: weight tying, Theorem `thm:tied` (`Local.Tied`) -/

section LocalTied

open MeasureTheory
open scoped ENNReal

/-- **`thm:tied` (a).** For the untied model there is a choice of rules that is consistent
with the training data (inputs of depth at most `K`) and solves no input of depth greater
than `K`, for any number of layers `T`. -/
theorem thm_tied_a {X I D Sig ι : Type*} {M : LocalModel X I (Set D) Sig}
    {fstar : Sig → Set D} {ρ : X → ι → Set (I × D) → Set (I × D)} {a : X → I → D}
    {val : Sig → Set D} [Finite I] [Finite D] [Nonempty ι] (hM : IsPropagation M fstar ρ a val)
    (H₀ K : ℕ) {n : ℕ} (ω : Fin n → X)
    (hω : ∀ j, depth (ρ (ω j)) (toFacts (M.init (ω j))) ≤ K) :
    ∃ fhat : ℕ → Sig → Set D, M.ConsistentUntied fstar H₀ ω fhat ∧
      ∀ x, K < depth (ρ x) (toFacts (M.init x)) → ∀ T, ¬ M.Success x (M.runUntied fhat x T) :=
  LoopTransformer.untied_fails hM H₀ K ω hω

/-- **`thm:tied` (a), unsolved fraction.** For this consistent choice,
`Q_T(f̂; μ) ≥ μ(D(x) > K)` for every distribution `μ` and every number of layers `T`. -/
theorem thm_tied_a_mass {X I D Sig ι : Type*} {M : LocalModel X I (Set D) Sig}
    {fstar : Sig → Set D} {ρ : X → ι → Set (I × D) → Set (I × D)} {a : X → I → D}
    {val : Sig → Set D} [Finite I] [Finite D] [Nonempty ι] [MeasurableSpace X]
    (hM : IsPropagation M fstar ρ a val) (H₀ K : ℕ) {n : ℕ} (ω : Fin n → X)
    (hω : ∀ j, depth (ρ (ω j)) (toFacts (M.init (ω j))) ≤ K) :
    ∃ fhat : ℕ → Sig → Set D, M.ConsistentUntied fstar H₀ ω fhat ∧
      ∀ (μ : Measure X) (T : ℕ),
        μ {x | K < depth (ρ x) (toFacts (M.init x))} ≤ M.unsolvedUntied fhat μ T :=
  LoopTransformer.untied_unsolved_ge hM H₀ K ω hω

/-- **`thm:tied` (a), uniform form.** One choice of untied rules, which depends only on
`K`, is consistent with every training set of inputs of depth at most `K`, at every horizon
`H₀`. Its state after `T` layers is the reference state after `min T K` loops, so it solves
no input of depth greater than `K`, for any number of layers `T`. -/
theorem thm_tied_a_uniform {X I D Sig ι : Type*} {M : LocalModel X I (Set D) Sig}
    {fstar : Sig → Set D} {ρ : X → ι → Set (I × D) → Set (I × D)} {a : X → I → D}
    {val : Sig → Set D} [Finite I] [Finite D] [Nonempty ι]
    (hM : IsPropagation M fstar ρ a val) (K : ℕ) :
    ∃ fhat : ℕ → Sig → Set D,
      (∀ (H₀ : ℕ) {n : ℕ} (ω : Fin n → X),
        (∀ j, depth (ρ (ω j)) (toFacts (M.init (ω j))) ≤ K) →
          M.ConsistentUntied fstar H₀ ω fhat) ∧
      (∀ x T, M.runUntied fhat x T = M.run fstar x (min T K)) ∧
      ∀ x, K < depth (ρ x) (toFacts (M.init x)) → ∀ T, ¬ M.Success x (M.runUntied fhat x T) :=
  LoopTransformer.untied_fails_uniform hM K

/-- **`thm:tied` (a), unsolved fraction, uniform form.** For the rules of the uniform form,
`Q_T(f̂; μ) = Q*_{min T K}(μ) ≥ μ(D(x) > K)` for every distribution `μ` and every number of
layers `T`: more than `K` layers do not help. -/
theorem thm_tied_a_uniform_mass {X I D Sig ι : Type*} {M : LocalModel X I (Set D) Sig}
    {fstar : Sig → Set D} {ρ : X → ι → Set (I × D) → Set (I × D)} {a : X → I → D}
    {val : Sig → Set D} [Finite I] [Finite D] [Nonempty ι] [MeasurableSpace X]
    (hM : IsPropagation M fstar ρ a val) (K : ℕ) :
    ∃ fhat : ℕ → Sig → Set D,
      (∀ (H₀ : ℕ) {n : ℕ} (ω : Fin n → X),
        (∀ j, depth (ρ (ω j)) (toFacts (M.init (ω j))) ≤ K) →
          M.ConsistentUntied fstar H₀ ω fhat) ∧
      ∀ (μ : Measure X) (T : ℕ),
        M.unsolvedUntied fhat μ T = M.unsolved fstar μ (min T K) ∧
          μ {x | K < depth (ρ x) (toFacts (M.init x))} ≤ M.unsolvedUntied fhat μ T :=
  LoopTransformer.untied_unsolved_uniform hM K

/-- **`thm:tied` (b), pointwise.** If the tied rule `f̂` agrees with the reference on all
types that the reference trajectory of `x` visits, then `f̂` succeeds on `x` at the same
loop as the reference. -/
theorem thm_tied_b {X I D Sig : Type*}
    (M : LocalModel X I (Set D) Sig) (fstar fhat : Sig → Set D) (x : X)
    (hcov : ∀ H, ¬ M.Visits fstar x H {σ | fhat σ ≠ fstar σ}) :
    M.succTime fhat x = M.succTime fstar x :=
  LoopTransformer.tied_succTime_eq M fstar fhat x hcov

/-- **`thm:tied` (b), depth.** In a propagation model, if moreover the reference solves
`x`, then `f̂` solves `x` in `D(x)` loops, whatever the depth. -/
theorem thm_tied_b_depth {X I D Sig ι : Type*} {M : LocalModel X I (Set D) Sig}
    {fstar : Sig → Set D} {ρ : X → ι → Set (I × D) → Set (I × D)} {a : X → I → D}
    {val : Sig → Set D} [Finite I] [Finite D] [Nonempty ι]
    (hM : IsPropagation M fstar ρ a val) (fhat : Sig → Set D) (x : X)
    (hcov : ∀ H, ¬ M.Visits fstar x H {σ | fhat σ ≠ fstar σ})
    (hsolv : Solvable (ρ x) (toFacts (M.init x))) :
    M.succTime fhat x = depth (ρ x) (toFacts (M.init x)) :=
  LoopTransformer.tied_succTime_eq_depth hM fhat x hcov hsolv

/-- **`thm:tied` (b), finite horizon.** If the reference solves `x` within `H` loops and
`f̂` agrees with the reference on the types that `x` visits by time `H`, then `f̂` succeeds
on `x` at the same loop as the reference. -/
theorem thm_tied_b_horizon {X I D Sig : Type*}
    (M : LocalModel X I (Set D) Sig) (fstar fhat : Sig → Set D)
    (x : X) {H : ℕ} (hcov : ¬ M.Visits fstar x H {σ | fhat σ ≠ fstar σ})
    (hH : M.succTime fstar x ≤ H) :
    M.succTime fhat x = M.succTime fstar x :=
  LoopTransformer.tied_succTime_eq_of_le M fstar fhat x hcov hH

/-- **`thm:tied` (b), depth, finite horizon.** In a propagation model, if the reference
solves `x` and `f̂` agrees with the reference on the types that `x` visits during the
`D(x)` loops, then `f̂` solves `x` in `D(x)` loops. -/
theorem thm_tied_b_depth_horizon {X I D Sig ι : Type*} {M : LocalModel X I (Set D) Sig}
    {fstar : Sig → Set D} {ρ : X → ι → Set (I × D) → Set (I × D)} {a : X → I → D}
    {val : Sig → Set D} [Finite I] [Finite D] [Nonempty ι]
    (hM : IsPropagation M fstar ρ a val) (fhat : Sig → Set D) (x : X)
    (hsolv : Solvable (ρ x) (toFacts (M.init x)))
    (hcov : ¬ M.Visits fstar x (depth (ρ x) (toFacts (M.init x))) {σ | fhat σ ≠ fstar σ}) :
    M.succTime fhat x = depth (ρ x) (toFacts (M.init x)) :=
  LoopTransformer.tied_succTime_eq_depth_of_visits hM fhat x hsolv hcov

/-- **`thm:tied` (b), population form.** In a general model of local rules, up to the
inputs that visit an uncovered type by time `H`, the tied rule succeeds at the same loop as
the reference on every input that the reference solves within `H` loops. -/
theorem thm_tied_b_mass {X I Sig : Type*} {A : Type*} [MeasurableSpace X]
    (M : LocalModel X I A Sig) (fstar fhat : Sig → A) (μ : Measure X) (H : ℕ) :
    μ {x | M.succTime fstar x ≤ H ∧ M.succTime fhat x ≠ M.succTime fstar x}
      ≤ μ {x | M.Visits fstar x H {σ | fhat σ ≠ fstar σ}} :=
  LoopTransformer.tied_measure_succTime_ne_le M fstar fhat μ H

/-- **`thm:tied` (b), depth, population form.** In a propagation model, up to the inputs
that visit an uncovered type during their `D(x)` loops, the tied rule solves every solvable
input in `D(x)` loops. No horizon appears. -/
theorem thm_tied_b_depth_mass {X I D Sig ι : Type*} {M : LocalModel X I (Set D) Sig}
    {fstar : Sig → Set D} {ρ : X → ι → Set (I × D) → Set (I × D)} {a : X → I → D}
    {val : Sig → Set D} [Finite I] [Finite D] [Nonempty ι]
    [MeasurableSpace X] (hM : IsPropagation M fstar ρ a val) (fhat : Sig → Set D)
    (μ : Measure X) :
    μ {x | Solvable (ρ x) (toFacts (M.init x)) ∧
        M.succTime fhat x ≠ depth (ρ x) (toFacts (M.init x))}
      ≤ μ {x | M.Visits fstar x (depth (ρ x) (toFacts (M.init x)))
          {σ | fhat σ ≠ fstar σ}} :=
  LoopTransformer.tied_measure_succTime_ne_depth_le hM fhat μ

/-- **`thm:types` (b) and `thm:tied` (b) together.** With probability at least
`1 - (L̄ / p) e^{-pn}` over the training inputs, every consistent tied rule solves, in
`D(x)` loops, every solvable input `x` (of any depth) that visits only types of `Σ_p`
during its `D(x)` loops. -/
theorem thm_tied_b_coverage {X I D Sig ι : Type*} {M : LocalModel X I (Set D) Sig}
    {fstar : Sig → Set D} {ρ : X → ι → Set (I × D) → Set (I × D)} {a : X → I → D}
    {val : Sig → Set D} [Finite I] [Finite D] [Nonempty ι] [MeasurableSpace X]
    (hM : IsPropagation M fstar ρ a val) (μe : Measure X) [IsProbabilityMeasure μe]
    (H₀ n : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hmeas : ∀ σ, MeasurableSet {x | M.Visits fstar x H₀ {σ}}) :
    1 - M.meanTypes fstar μe H₀ / ENNReal.ofReal p * ENNReal.ofReal (Real.exp (-(p * n)))
      ≤ (Measure.pi fun _ : Fin n => μe)
          {ω | ∀ fhat : Sig → Set D, M.Consistent fstar H₀ ω fhat →
            ∀ x, Solvable (ρ x) (toFacts (M.init x)) →
              ¬ M.Visits fstar x (depth (ρ x) (toFacts (M.init x)))
                (M.frequentTypes fstar μe H₀ (ENNReal.ofReal p))ᶜ →
              M.succTime fhat x = depth (ρ x) (toFacts (M.init x))} :=
  LoopTransformer.tied_coverage_depth hM μe H₀ n hp0 hmeas

end LocalTied

/-! ## Setting of Sec. 4.1: the chain model is not vacuous (`Chain.Exists`) -/

section ChainExists

open MeasureTheory ProbabilityTheory

universe u

/-- **Markov chains exist.** Every initial law and every transition law on a countable
state space are realized by a Markov chain in the sense of `IsMarkovChain`, so the
hypotheses of `prop:potential` and `thm:reach` are not vacuous. -/
theorem lem_chain_exists {S : Type u} [Countable S] (ν : PMF S) (P : S → PMF S) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Pr : Measure Ω) (h : ℕ → Ω → S),
      IsMarkovChain Pr h ν P :=
  LoopTransformer.exists_isMarkovChain ν P

end ChainExists

end LoopTransformer.Challenge
