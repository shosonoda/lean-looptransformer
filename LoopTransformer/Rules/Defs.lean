import Mathlib
import Architect

/-!
# Rules, synchronous update, closure and depth

Definition module for Section 2.2 of the paper ("Rules, closure and depth").

A *state* is a set of facts `E : Set U`. For Sudoku a fact `(c, d)` says "digit `d` is
excluded from cell `c`"; the general vocabulary for facts of this shape (candidates, true
facts of an assignment, decided states) is at the end of the file.

The paper asks a rule to be inflationary, monotone and sound, and remarks that for the
Sudoku rules monotonicity and inflation hold (and are needed) only on the sound states.
`IsRule T ρ` is this relative notion: all three properties are required on the states
contained in the set `T` of true facts. Taking `T = Set.univ` gives rules that are
inflationary and monotone everywhere.
-/

namespace LoopTransformer

variable {U : Type*} {ι : Type*}

/-- A *rule* relative to the set `T` of true facts: a map on states that is inflationary,
monotone and sound on the sound states (the states contained in `T`). -/
@[blueprint "def:rule"
  (statement := /-- Let $\mathcal T\subseteq U$ be the set of true facts. A map $\rho$ on
  states is a \emph{rule} if, on the sound states (the states $E\subseteq\mathcal T$), it is
  \emph{inflationary} ($E\subseteq\rho(E)$), \emph{monotone} ($E\subseteq E'\subseteq\mathcal T$
  implies $\rho(E)\subseteq\rho(E')$) and \emph{sound} ($\rho(E)\subseteq\mathcal T$). -/)]
structure IsRule (T : Set U) (ρ : Set U → Set U) : Prop where
  /-- `E ⊆ ρ E` for every sound state `E`. -/
  inflationary : ∀ ⦃E : Set U⦄, E ⊆ T → E ⊆ ρ E
  /-- `ρ E ⊆ ρ E'` for sound states `E ⊆ E'`. -/
  monotone : ∀ ⦃E E' : Set U⦄, E ⊆ E' → E' ⊆ T → ρ E ⊆ ρ E'
  /-- `ρ` maps sound states to sound states. -/
  sound : ∀ ⦃E : Set U⦄, E ⊆ T → ρ E ⊆ T

/-- The synchronous update `Γ(E) = ⋃ₖ ρₖ(E)` of a family of rules. -/
@[blueprint "def:sync-update"
  (statement := /-- The \emph{synchronous update} of a family $\mathcal R=(\rho_k)_k$ is
  $\Gamma(E)=\bigcup_k\rho_k(E)$. -/)]
def syncUpdate (ρ : ι → Set U → Set U) (E : Set U) : Set U := ⋃ k, ρ k E

/-- The iterate `Γ^t(E₀)` of the synchronous update. -/
@[blueprint "def:sync-iter"
  (statement := /-- $\Gamma^t=\Gamma^t(E_0)$ is the state after $t$ synchronous rounds. -/)]
def syncIter (ρ : ι → Set U → Set U) (E₀ : Set U) (t : ℕ) : Set U := (syncUpdate ρ)^[t] E₀

/-- The closure `Γ^∞ = ⋃ₜ Γ^t(E₀)`. -/
@[blueprint "def:closure"
  (statement := /-- The \emph{closure} is $\Gamma^\infty=\bigcup_t\Gamma^t$. -/)]
def ruleClosure (ρ : ι → Set U → Set U) (E₀ : Set U) : Set U := ⋃ t, syncIter ρ E₀ t

/-- The depth `D(x) = min {t : Γ^{t+1} = Γ^t}` (and `0` if the iteration never stabilizes,
which cannot happen for rules on a finite set of facts). -/
@[blueprint "def:depth"
  (statement := /-- The \emph{depth} is $D(x)=\min\{t:\Gamma^{t+1}=\Gamma^t\}$. -/)]
noncomputable def depth (ρ : ι → Set U → Set U) (E₀ : Set U) : ℕ :=
  sInf {t | syncIter ρ E₀ (t + 1) = syncIter ρ E₀ t}

/-- The sequential run `E_{j+1} = ρ_{k_j}(E_j)` along a sequence `k` of indices, started at
`E₀` (the paper indexes the sequence from one: `E_j = ρ_{k_j}(E_{j-1})`). -/
@[blueprint "def:seq-run"
  (statement := /-- For a sequence of indices $k_1,k_2,\dots$ the \emph{sequential run} is
  $E_j=\rho_{k_j}(E_{j-1})$, started at $E_0$. -/)]
def seqRun (ρ : ι → Set U → Set U) (k : ℕ → ι) (E₀ : Set U) : ℕ → Set U
  | 0 => E₀
  | j + 1 => ρ (k j) (seqRun ρ k E₀ j)

/-- The *sweep* along a list of indices: the composition
`sweep ρ [i₁, …, i_m] = ρ_{i_m} ∘ ⋯ ∘ ρ_{i₁}` that applies the rules one after the other
(one loop of a model that executes the rules in sequence). -/
@[blueprint "def:sweep"
  (statement := /-- For a list $i_1,\dots,i_m$ of indices, the \emph{sweep} is the
  composition $\rho_{i_m}\circ\dots\circ\rho_{i_1}$: one loop that applies the rules one
  after the other. -/)]
def sweep (ρ : ι → Set U → Set U) : List ι → Set U → Set U
  | [] => id
  | i :: l => sweep ρ l ∘ ρ i

/-- A sequence of indices is *fair* if every index occurs infinitely often. -/
@[blueprint "def:fair"
  (statement := /-- A sequence of indices is \emph{fair} if every index occurs infinitely
  often. -/)]
def Fair (k : ℕ → ι) : Prop := ∀ i : ι, ∀ n : ℕ, ∃ m, n ≤ m ∧ k m = i

/-! ## Facts about cells and candidates -/

section Cells

variable {C D : Type*}

/-- The candidates of cell `c` in the state `E`: the values that are not excluded. -/
@[blueprint "def:cands"
  (statement := /-- A fact $(c,d)$ says that the value $d$ is excluded from the cell $c$.
  The \emph{candidates} of $c$ in the state $E$ are $\{d:(c,d)\notin E\}$. -/)]
def cands (E : Set (C × D)) (c : C) : Set D := {d | (c, d) ∉ E}

/-- The set `𝒯_a = {(c, d) : a c ≠ d}` of true facts of an assignment `a`. A state `E` is
*sound* for `a` if `E ⊆ trueFacts a`. -/
@[blueprint "def:true-facts"
  (statement := /-- For an assignment $a$ (the solution), $\mathcal T_a=\{(c,d):a(c)\neq d\}$
  is the set of \emph{true facts}; a state $E$ is \emph{sound} if $E\subseteq\mathcal T_a$. -/)]
def trueFacts (a : C → D) : Set (C × D) := {p | a p.1 ≠ p.2}

/-- Cell `c` has exactly one candidate in `E`. -/
@[blueprint "def:single"
  (statement := /-- A cell is \emph{single} in $E$ if it has exactly one candidate. -/)]
def IsSingle (E : Set (C × D)) (c : C) : Prop := ∃ d, cands E c = {d}

/-- Every cell has exactly one candidate. -/
@[blueprint "def:decided"
  (statement := /-- A state is \emph{decided} if every cell has exactly one candidate. -/)]
def Decided (E : Set (C × D)) : Prop := ∀ c, IsSingle E c

/-- The input is `ℛ`-solvable: the closure leaves one candidate in every cell. -/
@[blueprint "def:solvable"
  (statement := /-- The input is \emph{$\mathcal R$-solvable} if $\Gamma^\infty$ leaves one
  candidate in every cell; $\mathcal C_{\mathcal R}$ is the set of such inputs. -/)]
def Solvable (ρ : ι → Set (C × D) → Set (C × D)) (E₀ : Set (C × D)) : Prop :=
  Decided (ruleClosure ρ E₀)

/-- The success time of the propagation model that executes the synchronous update and
whose readout decides a cell only when it has one candidate: the first round at which the
state is decided (`⊤` if there is none). -/
@[blueprint "def:prop-time"
  (statement := /-- For the model that executes $\Gamma$ and whose readout decides a cell
  only when it has one candidate, the success time $T_x$ is the first $t$ at which every
  cell has one candidate in $\Gamma^t$ ($T_x=\infty$ if there is none). -/)]
noncomputable def propTime (ρ : ι → Set (C × D) → Set (C × D)) (E₀ : Set (C × D)) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : Decided (syncIter ρ E₀ t)), (t : ℕ∞)

end Cells

end LoopTransformer
