import LoopTransformer.Rules.Defs

/-!
# The model of local rules

Definition module for Section 5 of the paper ("Easy-to-hard generalization and weight
tying"): Theorems `thm:types` and `thm:tied`.

* `LocalModel X I A Sig`: inputs `X`, tokens `I`, values `A`, types `Sig`; the type map
  `type x s i` summarizes the neighbourhood of token `i` in the abstract state `s : I → A`;
  `init x` is the initial abstract state and `Success x s` says that the check succeeds
  (success is a function of the abstract state).
* A *local rule* is `f : Sig → A`; `update f x s i = f (type x s i)`.
* `runUntied f x t`: the state after `t` loops when the rule `f t` is used at loop `t`;
  successful states are frozen. `run f` is the tied model (the same rule at every loop).
* `succTime f x`: the first loop at which the check succeeds (`⊤` if never);
  `unsolved f μ H = μ {x | T_x > H}` is the unsolved fraction `Q_H(f; μ)`.
* `Visits fstar x H S'`: the input `x` visits the set of types `S'` by time `H` on the
  trajectory of the reference rule.
-/

namespace LoopTransformer

open MeasureTheory
open scoped ENNReal

/-- The model of local rules: a type map, an initial abstract state and a success
predicate on abstract states. -/
@[blueprint "def:local-model"
  (statement := /-- The abstract state is $\bar s\in A^{I}$, where $I$ is the set of
  tokens. A \emph{type} map $\operatorname{type}_i(x,\bar s)\in\Sigma$ summarizes the
  neighbourhood of token $i$. Success is a function of the abstract state, and every
  trajectory starts from the same initial state. -/)]
structure LocalModel (X I A Sig : Type*) where
  /-- The type of token `i` in the abstract state `s` on input `x`. -/
  type : X → (I → A) → I → Sig
  /-- The initial abstract state. -/
  init : X → I → A
  /-- The check succeeds on the abstract state. -/
  Success : X → (I → A) → Prop

namespace LocalModel

variable {X I A Sig : Type*} (M : LocalModel X I A Sig)

/-- The update `F_f(x, s)_i = f (type_i(x, s))` of a local rule `f`. -/
@[blueprint "def:local-update"
  (statement := /-- A \emph{local rule} is a function $f:\Sigma\to A$; it defines the
  update $F_f(x,\bar s)_i=f\bigl(\operatorname{type}_i(x,\bar s)\bigr)$. -/)]
def update (f : Sig → A) (x : X) (s : I → A) : I → A := fun i => f (M.type x s i)

/-- The state of the untied model after `t` loops: the rule `f t` is used at loop `t`, and
successful states are frozen. -/
@[blueprint "def:run-untied"
  (statement := /-- An \emph{untied} model has a separate rule $f_t$ for each time; its
  trajectory is $\bar s_{t+1}=F_{f_t}(x,\bar s_t)$, started at the initial state.
  Successful states are frozen. -/)]
noncomputable def runUntied (f : ℕ → Sig → A) (x : X) : ℕ → I → A
  | 0 => M.init x
  | t + 1 =>
    open Classical in
    if M.Success x (runUntied f x t) then runUntied f x t
    else M.update (f t) x (runUntied f x t)

/-- The state of the tied model after `t` loops: the same rule at every loop. -/
@[blueprint "def:run"
  (statement := /-- The trajectory of a rule $f$ is $\bar s_{t+1}=F_f(x,\bar s_t)$, started
  at the initial state; successful states are frozen. -/)]
noncomputable def run (f : Sig → A) (x : X) : ℕ → I → A := M.runUntied (fun _ => f) x

/-- The success time of the untied model. -/
@[blueprint "def:succ-time-untied"
  (statement := /-- The success time of an untied model $(f_t)_t$ on the input $x$ is the
  first loop at which the check succeeds on its trajectory ($\infty$ if there is none). -/)]
noncomputable def succTimeUntied (f : ℕ → Sig → A) (x : X) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : M.Success x (M.runUntied f x t)), (t : ℕ∞)

/-- The success time `T_x` of the tied model with rule `f`: the first loop at which the
check succeeds. -/
@[blueprint "def:succ-time"
  (statement := /-- The success time $T_x$ of a rule is the first loop at which the check
  succeeds on its trajectory ($\infty$ if there is none). -/)]
noncomputable def succTime (f : Sig → A) (x : X) : ℕ∞ := M.succTimeUntied (fun _ => f) x

/-- The unsolved fraction of the untied model: `μ {x | T_x > H}`. -/
@[blueprint "def:unsolved-untied"
  (statement := /-- The unsolved fraction of an untied model at horizon $H$ is
  $\mu\{x: T_x>H\}$, where $T_x$ is its success time. -/)]
noncomputable def unsolvedUntied [MeasurableSpace X] (f : ℕ → Sig → A) (μ : Measure X)
    (H : ℕ) : ℝ≥0∞ :=
  μ {x | (H : ℕ∞) < M.succTimeUntied f x}

/-- The unsolved fraction `Q_H(f; μ) = μ {x | T_x > H}` of the tied model. -/
@[blueprint "def:local-unsolved"
  (statement := /-- $Q_H(f;\mu)=\Pr_{x\sim\mu}(T_x>H)$ is the unsolved fraction of the
  rule $f$; $Q^*_H$ is that of the reference rule $f^*$. -/)]
noncomputable def unsolved [MeasurableSpace X] (f : Sig → A) (μ : Measure X) (H : ℕ) :
    ℝ≥0∞ :=
  μ {x | (H : ℕ∞) < M.succTime f x}

/-- On the trajectory of the reference rule `fstar`, the input `x` shows the type `σ` at
time `t`, where `t` is before the success time and before `H`. -/
@[blueprint "def:visits-at"
  (statement := /-- The input $x$ shows the type $\sigma$ at time $t$ (by time $H$) if
  $\operatorname{type}_i(x,\bar s^*_t)=\sigma$ for some token $i$, where
  $t<T^*_x\wedge H$. -/)]
def VisitsAt (fstar : Sig → A) (x : X) (H t : ℕ) (σ : Sig) : Prop :=
  (t : ℕ∞) < M.succTime fstar x ∧ t < H ∧ ∃ i, M.type x (M.run fstar x t) i = σ

/-- The input `x` visits the set of types `S'` by time `H`. -/
@[blueprint "def:visits"
  (statement := /-- The input $x$ \emph{visits} a set $\Sigma'\subseteq\Sigma$ by time $H$
  if $\operatorname{type}_i(x,\bar s^*_t)\in\Sigma'$ for some $i$ and some
  $t<T^*_x\wedge H$. -/)]
def Visits (fstar : Sig → A) (x : X) (H : ℕ) (S' : Set Sig) : Prop :=
  ∃ t, ∃ σ ∈ S', M.VisitsAt fstar x H t σ

/-- The rule `fhat` agrees with the reference on every type observed on the reference
trajectories (up to time `H₀`) of the training inputs `ω`. -/
@[blueprint "def:consistent"
  (statement := /-- The training data are $n$ inputs with their reference trajectories up
  to time $H_0$. A rule $\hat f$ is \emph{consistent} with them if it agrees with $f^*$ on
  every observed type. -/)]
def Consistent (fstar : Sig → A) (H₀ : ℕ) {n : ℕ} (ω : Fin n → X) (fhat : Sig → A) : Prop :=
  ∀ j σ, M.Visits fstar (ω j) H₀ {σ} → fhat σ = fstar σ

/-- The untied rules `fhat` agree with the reference on every observed pair of a type and a
time. -/
@[blueprint "def:consistent-untied"
  (statement := /-- Untied rules $(\hat f_t)_t$ are \emph{consistent} with the training
  data if they agree with $f^*$ on every observed pair of a type and a time. -/)]
def ConsistentUntied (fstar : Sig → A) (H₀ : ℕ) {n : ℕ} (ω : Fin n → X)
    (fhat : ℕ → Sig → A) : Prop :=
  ∀ j t σ, M.VisitsAt fstar (ω j) H₀ t σ → fhat t σ = fstar σ

/-- `Σ_p`: the types that an input from `μe` visits by time `H₀` with probability at least
`p`. -/
@[blueprint "def:frequent-types"
  (statement := /-- $\Sigma_p$ is the set of types that an input from $\mu_{\mathrm e}$
  visits by time $H_0$ with probability at least $p$. -/)]
def frequentTypes [MeasurableSpace X] (fstar : Sig → A) (μe : Measure X) (H₀ : ℕ)
    (p : ℝ≥0∞) : Set Sig :=
  {σ | p ≤ μe {x | M.Visits fstar x H₀ {σ}}}

/-- `L̄`: the expected number of distinct types that one input from `μe` visits by time
`H₀`. -/
@[blueprint "def:mean-types"
  (statement := /-- $\bar L$ is the expected number of distinct types that one input from
  $\mu_{\mathrm e}$ visits by time $H_0$. -/)]
noncomputable def meanTypes [MeasurableSpace X] (fstar : Sig → A) (μe : Measure X)
    (H₀ : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ({σ | M.Visits fstar x H₀ {σ}}.encard : ℝ≥0∞) ∂μe

/-- The training data generated by the target rule `f`: the trajectories up to time `H₀`
of the inputs `ω`. -/
@[blueprint "def:train-data"
  (statement := /-- Under a target rule $f$, the training data are the inputs together
  with their trajectories under $f$ up to time $H_0$. -/)]
noncomputable def trainData (f : Sig → A) (H₀ : ℕ) {n : ℕ} (ω : Fin n → X) :
    Fin n → Fin (H₀ + 1) → I → A :=
  fun j t => M.run f (ω j) t

end LocalModel

/-! ## Propagation models -/

section Propagation

variable {X I D Sig ι : Type*}

/-- The set of facts of an abstract state whose value at a token is the set of excluded
values. -/
@[blueprint "def:to-facts"
  (statement := /-- A state that stores at every token $i$ a set $s_i\subseteq D$ of
  excluded values is identified with the set of facts $\{(i,d): d\in s_i\}$. -/)]
def toFacts (s : I → Set D) : Set (I × D) := {p | p.2 ∈ s p.1}

/-- The local model `M` with reference rule `fstar` is a *propagation model*: the value of
a token is its set of excluded values, on sound states one loop of the reference is the
synchronous update of the rules `ρ x` (which are rules for the solution `a x`), the initial
state is sound, success means that every token has one candidate, and the type of a token
includes its own value (`val`). -/
@[blueprint "def:propagation-model"
  (statement := /-- The reference $f^*$ is the \emph{synchronous update of a family of
  rules}: the value of a token is its set of excluded values, and on sound states
  $F_{f^*}(x,\cdot)$ is the synchronous update $\Gamma$ of a family of rules for the
  solution of $x$; the initial state is sound, success means that every token has one
  candidate, and a type includes the token's own value, so that the rule $\mathrm{id}$
  that leaves the value unchanged is well defined. -/)]
structure IsPropagation (M : LocalModel X I (Set D) Sig) (fstar : Sig → Set D)
    (ρ : X → ι → Set (I × D) → Set (I × D)) (a : X → I → D) (val : Sig → Set D) : Prop where
  /-- The rules are inflationary, monotone and sound for the solution. -/
  rule : ∀ x k, IsRule (trueFacts (a x)) (ρ x k)
  /-- The initial state is sound. -/
  init_sound : ∀ x, toFacts (M.init x) ⊆ trueFacts (a x)
  /-- On sound states one loop of the reference is the synchronous update. -/
  update_eq : ∀ x s, toFacts s ⊆ trueFacts (a x) →
    toFacts (M.update fstar x s) = syncUpdate (ρ x) (toFacts s)
  /-- Success means that every token has one candidate. -/
  success_iff : ∀ x s, M.Success x s ↔ Decided (toFacts s)
  /-- The type of a token includes its own value. -/
  val_type : ∀ x s i, val (M.type x s i) = s i

end Propagation

end LoopTransformer
