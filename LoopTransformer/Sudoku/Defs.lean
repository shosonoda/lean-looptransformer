import LoopTransformer.Rules.Defs

/-!
# Unit systems, the rules of singles propagation, reference propagation; Sudoku grids

Definition module for the Sudoku part of Section 2.2 ("Sudoku rules") and for the
statement of the construction theorem (Section 3.2).

The rules are defined for an abstract *unit system* (`UnitSystem C κ B N`): cells `C`,
digits `Fin N`, and for every kind `u : κ` a partition of the cells into units of `N` cells
(`unit u c : B` is the index of the unit of kind `u` that contains `c`). A filled grid has
to carry different digits within every unit. Sudoku is the instance with the three kinds
row, column and box (`Grid.units`); a Latin square has the two kinds row and column
(`UnitSystem.latinSquare`).

* A state is a set of facts `(c, d)`: "digit `d` is excluded from cell `c`".
* `UnitSystem.elim` is elimination `𝖤`, `UnitSystem.hid` is the hidden single rule `𝖧`,
  `UnitSystem.Phi = 𝖧 ∘ 𝖤` and `UnitSystem.Psi = 𝖤 ∘ 𝖧`.
* The reference propagation starts from `𝖤(G)` and applies `Ψ` once per round;
  `UnitSystem.singlesDepth` is the index `D_s(x)` of the last round that confirms a cell.
* Cells of an `N × N` Sudoku grid are pairs `(row, column) : Fin N × Fin N`. A `Grid N`
  fixes the boxes: a map from cells to `Fin N` whose fibers have `N` cells. `Grid.units` is
  its unit system.
-/

namespace LoopTransformer

/-- A unit system: cells `C`, `N` digits, and for every kind `u : κ` a partition of the
cells into units (indexed by `B`) with `N` cells each. Sudoku has the three kinds row,
column and box; a Latin square has two. -/
@[blueprint "def:unit-system"
  (statement := /-- A \emph{unit system} consists of a set $C$ of cells, $N$ digits and,
  for every kind $u\in\kappa$, a partition of the cells into \emph{units} of $N$ cells
  each; $u(c)$ denotes the unit of kind $u$ that contains the cell $c$. Sudoku has the
  three kinds row, column and box; a Latin square has the two kinds row and column. -/)]
structure UnitSystem (C κ B : Type*) (N : ℕ) where
  /-- `unit u c` is the index of the unit of kind `u` that contains the cell `c`. -/
  unit : κ → C → B
  /-- Every unit has `N` cells. -/
  unit_card : ∀ u c, Nat.card {c' : C // unit u c' = unit u c} = N

/-- The state `G(x)` that contains only the givens: in a given cell every digit other
than the given one is excluded. -/
@[blueprint "def:givens"
  (statement := /-- $G=G(x)$ is the state that contains only the givens: in a cell with a
  given digit, all other digits are excluded. -/)]
def givens {C : Type*} {N : ℕ} (x : C → Option (Fin N)) : Set (C × Fin N) :=
  {p | ∃ d, x p.1 = some d ∧ p.2 ≠ d}

namespace UnitSystem

variable {C κ B : Type*} {N : ℕ} (S : UnitSystem C κ B N)

/-- Two distinct cells are *peers* if they share a unit. -/
@[blueprint "def:peer"
  (statement := /-- Two distinct cells are \emph{peers} if they share a unit (for Sudoku:
  a row, a column or a box). -/)]
def Peer (c c' : C) : Prop := c ≠ c' ∧ ∃ u, S.unit u c = S.unit u c'

/-- Elimination `𝖤`: if a cell has a single candidate `d`, exclude `d` from every cell
that shares a unit with it. -/
@[blueprint "def:elim"
  (statement := /-- \emph{Elimination} $\mathsf E$: if a cell has a single candidate $d$,
  exclude $d$ from every cell that shares a unit (a row, column or box) with it. -/)]
def elim (E : Set (C × Fin N)) : Set (C × Fin N) :=
  E ∪ {p | ∃ c', S.Peer c' p.1 ∧ cands E c' = {p.2}}

/-- Hidden single `𝖧`: if within a unit the digit `d` has a single cell left, exclude all
other digits from that cell. -/
@[blueprint "def:hid"
  (statement := /-- \emph{Hidden single} $\mathsf H$: if within a unit (a row, column or
  box) the digit $d$ has a single cell left, exclude all other digits from that cell. -/)]
def hid (E : Set (C × Fin N)) : Set (C × Fin N) :=
  E ∪ {p | ∃ u d, d ≠ p.2 ∧ {c' | S.unit u c' = S.unit u p.1 ∧ d ∈ cands E c'} = {p.1}}

/-- `Φ = 𝖧 ∘ 𝖤`: one loop of the block. -/
@[blueprint "def:phi"
  (statement := /-- $\Phi=\mathsf H\circ\mathsf E$. -/)]
def Phi : Set (C × Fin N) → Set (C × Fin N) := S.hid ∘ S.elim

/-- `Ψ = 𝖤 ∘ 𝖧`: one round of the reference propagation. -/
@[blueprint "def:psi"
  (statement := /-- $\Psi=\mathsf E\circ\mathsf H$. -/)]
def Psi : Set (C × Fin N) → Set (C × Fin N) := S.elim ∘ S.hid

/-- A filled grid is *valid* if peers carry different digits. -/
@[blueprint "def:valid"
  (statement := /-- A filled grid $a$ is valid if peers carry different digits:
  $a(c)\ne a(c')$ whenever $c$ and $c'$ are peers. -/)]
def IsValid (a : C → Fin N) : Prop := ∀ c c', S.Peer c c' → a c ≠ a c'

/-- The singles rules as a family indexed by `Bool`: `false ↦ 𝖤`, `true ↦ 𝖧`. -/
@[blueprint "def:singles-rules"
  (statement := /-- The singles rules form the two-element family
  $\{\mathsf E,\mathsf H\}$ (elimination and hidden single). -/)]
def singlesRules : Bool → Set (C × Fin N) → Set (C × Fin N)
  | false => S.elim
  | true => S.hid

/-- `a` is a solution of the puzzle `x`: a valid filled grid that agrees with the givens. -/
@[blueprint "def:solution"
  (statement := /-- A \emph{solution} of a puzzle is a filled grid that agrees with the
  givens and in which cells sharing a unit (a row, column or box) carry different digits.
  A puzzle is \emph{solvable} if it has a solution. -/)]
def IsSolution (x : C → Option (Fin N)) (a : C → Fin N) : Prop :=
  S.IsValid a ∧ ∀ c d, x c = some d → a c = d

/-- The state `C_r = Ψ^r(𝖤(G))` of the reference propagation at the start of round `r + 1`. -/
@[blueprint "def:ref-state"
  (statement := /-- The \emph{reference propagation} starts from the givens with their
  digits removed from peers, $C_0=\mathsf E(G)$; one round confirms every cell that has a
  single candidate or is a hidden single and removes the confirmed digits from the peers,
  so $C_r=\Psi^r(\mathsf E(G))$ is the state at the start of round $r+1$. -/)]
def refState (x : C → Option (Fin N)) (r : ℕ) : Set (C × Fin N) :=
  S.Psi^[r] (S.elim (givens x))

/-- The cells confirmed by the reference propagation up to round `r`: the given cells for
`r = 0`, and the cells with one candidate in `𝖧(C_{r-1})` for `r ≥ 1`. -/
@[blueprint "def:confirmed"
  (statement := /-- The cells \emph{confirmed} by the reference up to round $r\ge1$ are the
  cells with one candidate in $\mathsf H(C_{r-1})$; up to round $0$ they are the given
  cells. -/)]
def confirmed (x : C → Option (Fin N)) : ℕ → Set C
  | 0 => {c | IsSingle (givens x) c}
  | r + 1 => {c | IsSingle (S.hid (S.refState x r)) c}

/-- `D_s(x)`: the index of the last round in which the reference propagation confirms a
cell (`0` if no cell is confirmed after the givens). -/
@[blueprint "def:singles-depth"
  (statement := /-- $D_{\mathrm s}(x)$ is the index of the last round in which the
  reference propagation confirms a cell. -/)]
noncomputable def singlesDepth (x : C → Option (Fin N)) : ℕ :=
  sSup {r | S.confirmed x r ≠ S.confirmed x (r - 1)}

end UnitSystem

/-! ## Sudoku grids -/

/-- The cells of an `N × N` grid: pairs (row, column). -/
@[blueprint "def:cell"
  (statement := /-- The cells of an $N\times N$ grid are the pairs
  $(\text{row},\text{column})\in[N]\times[N]$. -/)]
abbrev Cell (N : ℕ) : Type := Fin N × Fin N

/-- The digits of an `N × N` Sudoku. -/
@[blueprint "def:digit"
  (statement := /-- The digits of an $N\times N$ Sudoku are the elements of $[N]$. -/)]
abbrev Digit (N : ℕ) : Type := Fin N

/-- A Sudoku state: the set of facts `(c, d)` "digit `d` is excluded from cell `c`". -/
@[blueprint "def:sstate"
  (statement := /-- A Sudoku state is a set of facts $(c,d)$, read as ``digit $d$ is
  excluded from cell $c$''. States are ordered by inclusion. -/)]
abbrev SState (N : ℕ) : Type := Set (Cell N × Digit N)

/-- A puzzle: the given digits. -/
@[blueprint "def:puzzle"
  (statement := /-- A puzzle assigns to every cell either a given digit or nothing. -/)]
abbrev Puzzle (N : ℕ) : Type := Cell N → Option (Digit N)

/-- Every row of the `N × N` grid has `N` cells. -/
@[blueprint "lem:card-row"
  (statement := /-- Every row of the $N\times N$ grid has $N$ cells. -/)]
theorem card_row {N : ℕ} (r : Fin N) : Nat.card {c : Cell N // c.1 = r} = N := by
  have h : Finset.univ.filter (fun c : Cell N => c.1 = r)
      = ({r} : Finset (Fin N)) ×ˢ Finset.univ := by
    ext ⟨r', s⟩
    rw [Finset.mem_filter]
    simp [eq_comm]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, h]
  simp

/-- Every column of the `N × N` grid has `N` cells. -/
@[blueprint "lem:card-col"
  (statement := /-- Every column of the $N\times N$ grid has $N$ cells. -/)]
theorem card_col {N : ℕ} (s : Fin N) : Nat.card {c : Cell N // c.2 = s} = N := by
  have h : Finset.univ.filter (fun c : Cell N => c.2 = s)
      = Finset.univ ×ˢ ({s} : Finset (Fin N)) := by
    ext ⟨r, s'⟩
    rw [Finset.mem_filter]
    simp [eq_comm]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, h]
  simp

/-- The three kinds of units of a Sudoku grid. -/
@[blueprint "def:unit-kind"
  (statement := /-- There are three kinds of units: rows, columns and boxes. -/)]
inductive UnitKind : Type
  | row
  | col
  | box
  deriving DecidableEq

instance : Fintype UnitKind where
  elems := {.row, .col, .box}
  complete := by intro u; cases u <;> simp

/-- The box structure of an `N × N` Sudoku grid: every cell lies in one of `N` boxes, and
every box has `N` cells. (For `N = n²` the standard grid uses the `n × n` blocks.) -/
@[blueprint "def:grid"
  (statement := /-- An $N\times N$ Sudoku grid has cells $(r,c)\in[N]\times[N]$ and three
  kinds of units: rows, columns and boxes. The boxes are given by a map from cells to $[N]$
  each of whose fibers has $N$ cells (for $N=n^2$, the $n\times n$ blocks). -/)]
structure Grid (N : ℕ) where
  /-- The index of the box of a cell. -/
  box : Cell N → Fin N
  /-- Every box has `N` cells. -/
  box_card : ∀ b : Fin N, Nat.card {c : Cell N // box c = b} = N

namespace Grid

variable {N : ℕ} (G : Grid N)

/-- The index of the unit of kind `u` that contains the cell `c`. -/
@[blueprint "def:unit"
  (statement := /-- For a kind $u$ of unit and a cell $c$, $u(c)\in[N]$ is the index of the
  unit of kind $u$ that contains $c$: its row, its column or its box. -/)]
def unit : UnitKind → Cell N → Fin N
  | .row, c => c.1
  | .col, c => c.2
  | .box, c => G.box c

/-- Every row, column and box of a Sudoku grid has `N` cells. -/
@[blueprint "lem:grid-unit-card"
  (statement := /-- In an $N\times N$ Sudoku grid, the row, the column and the box of every
  cell have $N$ cells each. -/)]
theorem unit_card (u : UnitKind) (c : Cell N) :
    Nat.card {c' : Cell N // G.unit u c' = G.unit u c} = N := by
  cases u
  · exact card_row c.1
  · exact card_col c.2
  · exact G.box_card (G.box c)

/-- The unit system of a Sudoku grid: the rows, the columns and the boxes. -/
@[blueprint "def:grid-units"
  (statement := /-- The unit system of an $N\times N$ Sudoku grid: the cells are
  $[N]\times[N]$, there are three kinds of units (rows, columns and boxes), and every unit
  has $N$ cells. -/)]
def units : UnitSystem (Cell N) UnitKind (Fin N) N where
  unit := G.unit
  unit_card := G.unit_card

end Grid

/-! ## Latin squares -/

/-- The unit system of the Latin squares of side `N`: the rows (`false`) and the columns
(`true`), two kinds of units. -/
@[blueprint "def:latin-square"
  (statement := /-- The Latin squares of side $N$ form a unit system with two kinds of
  units: the cells are $[N]\times[N]$ and the units are the rows and the columns. -/)]
def UnitSystem.latinSquare (N : ℕ) : UnitSystem (Cell N) Bool (Fin N) N where
  unit u c := bif u then c.2 else c.1
  unit_card u c := by
    cases u
    · exact card_row c.1
    · exact card_col c.2

end LoopTransformer
