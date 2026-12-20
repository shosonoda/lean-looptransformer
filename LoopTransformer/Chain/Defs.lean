import Mathlib
import Architect

/-!
# Markov chains with a success set, hitting times and potentials

Definition module for Section 4.1 of the paper ("Reach and potential") and for
Proposition `prop:potential` and Theorem `thm:reach` (a), (b).

For a fixed input `x` the process `(h_t)` is a Markov chain on a state space `S` with initial
law `ν`, transition `P` and a success set `G`. The success time only looks at the path up to
the first visit of `G`, so the transitions out of `G` play no role: `G` need not be absorbing
(for the stopped process it is, see `Absorbing`).

* `IsMarkovChain Pr h ν P`: the process `h : ℕ → Ω → S` on the probability space `(Ω, Pr)` is
  a time-homogeneous Markov chain with initial law `ν` and transition `P`, in the sense that
  its finite-dimensional laws are given by the product formula. The theorems hold for every
  such realization.
* `hitTime h G`: the first time at which the process is in `G` (`⊤` if never).
* `IsPotential P G ν ρ V`: `V` is a potential with rate `ρ`. Potentials take values in
  `[0, ∞]`; the condition `ν V < ∞` forces finiteness on the states reachable from `ν`. The
  drift inequality `P V ≤ ρ V` is required outside `G` only.
* `survival P G t s`: the probability that the chain started at `s` has not reached `G` up
  to time `t`, computed from `P` by the backward recursion; `expMoment P G r s` is
  `E_s[r^T]` for `s ∉ G` (and `0` on `G`), written as `1 + (r - 1) ∑ₜ r^t Pr_s(T > t)`.
* `unsolvedFraction μ κ T H`: the unsolved fraction `Q_H = E_{x∼μ} Pr(T_x > H)`.
-/

namespace LoopTransformer

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {S Ω X : Type*}

/-- The process `h` on `(Ω, Pr)` is a time-homogeneous Markov chain with initial law `ν` and
transition `P`: the probability of every finite path is given by the product formula. -/
@[blueprint "def:markov-chain"
  (statement := /-- A process $(h_t)_{t\ge0}$ on a probability space is a \emph{Markov
  chain} with initial law $\nu$ and transition $P$ if
  $\Pr(h_0=s_0,\dots,h_t=s_t)=\nu(s_0)\prod_{i<t}P(s_i,s_{i+1})$ for every finite path. -/)]
structure IsMarkovChain [MeasurableSpace Ω] (Pr : Measure Ω) (h : ℕ → Ω → S) (ν : PMF S)
    (P : S → PMF S) : Prop where
  /-- The events `{h t = s}` are measurable. -/
  measurable : ∀ t s, MeasurableSet {ω | h t ω = s}
  /-- The law of `h 0` is `ν`. -/
  init : ∀ s, Pr {ω | h 0 ω = s} = ν s
  /-- One more step of a path multiplies its probability by the transition probability. -/
  step : ∀ (t : ℕ) (p : ℕ → S),
    Pr {ω | ∀ i ≤ t + 1, h i ω = p i} = Pr {ω | ∀ i ≤ t, h i ω = p i} * P (p t) (p (t + 1))

/-- The set `G` is absorbing for the transition `P`. The results on the success time do not
assume it; it holds for the stopped process. -/
@[blueprint "def:absorbing"
  (statement := /-- The success set $G$ is \emph{absorbing}: $P(s,G)=1$ for $s\in G$. -/)]
def Absorbing (P : S → PMF S) (G : Set S) : Prop := ∀ s ∈ G, ∀ s' ∉ G, P s s' = 0

/-- The hitting time of `G`: the first `t` with `h t ω ∈ G`, and `⊤` if there is none. -/
@[blueprint "def:hit-time"
  (statement := /-- $T$ is the first time $t$ at which $h_t\in G$ (the first loop at which
  the check succeeds), and $T=\infty$ if there is none. -/)]
noncomputable def hitTime (h : ℕ → Ω → S) (G : Set S) (ω : Ω) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : h t ω ∈ G), (t : ℕ∞)

/-- `V` is a potential with rate `ρ` for the chain `(P, ν)` and the success set `G`:
`V = 0` on `G`, `V ≥ 1` outside `G`, `P V ≤ ρ V` outside `G` and `ν V < ∞`.

The drift inequality is required outside the success set only: the success time does not
depend on what the chain does after its first visit of `G`. When `G` is absorbing, the
inequality then holds at every state (`IsPotential.drift_of_absorbing`). -/
@[blueprint "def:potential"
  (statement := /-- A \emph{potential} with rate $\rho$ is a function $V:S\to[0,\infty]$
  with $V=0$ on $G$, $V\ge1$ outside $G$, $PV\le\rho\,V$ on $S\setminus G$ and
  $\nu V<\infty$. (Values $+\infty$ are allowed; $\nu V<\infty$ makes $V$ finite on the
  states reachable from $\nu$. The drift inequality $PV\le\rho\,V$ is required on
  $S\setminus G$ only; when $G$ is absorbing this is the same as requiring it on all of
  $S$.) -/)]
structure IsPotential (P : S → PMF S) (G : Set S) (ν : PMF S) (ρ : ℝ≥0∞) (V : S → ℝ≥0∞) :
    Prop where
  /-- `V = 0` on the success set. -/
  zero_on : ∀ s ∈ G, V s = 0
  /-- `V ≥ 1` outside the success set. -/
  one_le : ∀ s ∉ G, 1 ≤ V s
  /-- The drift inequality `P V ≤ ρ V` outside the success set. -/
  drift : ∀ s ∉ G, ∑' s', P s s' * V s' ≤ ρ * V s
  /-- `ν V < ∞`. -/
  integrable : ∑' s, ν s * V s ≠ ∞

/-- A potential exists: there are a rate `ρ < 1` and a potential with that rate. -/
@[blueprint "def:has-potential"
  (statement := /-- A potential \emph{exists} if there is a potential with some rate
  $\rho<1$. -/)]
def HasPotential (P : S → PMF S) (G : Set S) (ν : PMF S) : Prop :=
  ∃ ρ : ℝ≥0∞, ρ < 1 ∧ ∃ V, IsPotential P G ν ρ V

/-- The time `T` has a geometric tail under `Pr`. -/
@[blueprint "def:geometric-tail"
  (statement := /-- $T$ has a \emph{geometric tail} if $\Pr(T>t)\le C\,q^t$ for all $t$,
  with constants $C<\infty$ and $q<1$ (equivalently $\Pr(T>t)\le Ce^{-ct}$ with
  $c>0$). -/)]
def HasGeometricTail [MeasurableSpace Ω] (Pr : Measure Ω) (T : Ω → ℕ∞) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ q : ℝ≥0∞, q < 1 ∧ ∀ t : ℕ, Pr {ω | (t : ℕ∞) < T ω} ≤ C * q ^ t

/-- `survival P G t s = Pr_s(T > t)`: the probability that the chain started at `s` is
outside `G` at the times `0, …, t`, by the backward recursion. -/
@[blueprint "def:survival"
  (statement := /-- $u_t(s)=\Pr_s(T>t)$ is defined by $u_0(s)=\mathbf 1\{s\notin G\}$ and
  $u_{t+1}(s)=\mathbf 1\{s\notin G\}\sum_{s'}P(s,s')\,u_t(s')$. -/)]
noncomputable def survival (P : S → PMF S) (G : Set S) : ℕ → S → ℝ≥0∞
  | 0, s => open Classical in if s ∈ G then 0 else 1
  | t + 1, s => open Classical in if s ∈ G then 0 else ∑' s', P s s' * survival P G t s'

/-- `expMoment P G r s = E_s[r^T]` for `s ∉ G`, and `0` for `s ∈ G`. For `s ∉ G` we have
`T ≥ 1` and `r^T = 1 + (r - 1) ∑_{t < T} r^t`, which gives the formula in terms of the
survival probabilities. -/
@[blueprint "def:exp-moment"
  (statement := /-- For $r\ge1$ let $V_r(s)=\mathbb E_s[r^{T}]
  =1+(r-1)\sum_{t\ge0}r^t\Pr_s(T>t)$ for $s\notin G$ and $V_r=0$ on $G$. -/)]
noncomputable def expMoment (P : S → PMF S) (G : Set S) (r : ℝ≥0∞) (s : S) : ℝ≥0∞ :=
  open Classical in
  if s ∈ G then 0 else 1 + (r - 1) * ∑' t : ℕ, r ^ t * survival P G t s

/-- The unsolved fraction `Q_H = E_{x∼μ} Pr(T_x > H)`; `κ x` is the law of the run on
input `x` and `T x` its success time. -/
@[blueprint "def:unsolved-fraction"
  (statement := /-- For a budget of $H$ loops the \emph{unsolved fraction} is
  $Q_H(\theta;\mu)=\mathbb E_{x\sim\mu}\Pr_{\nu_x}(T_x>H)$, and the \emph{statistical
  solvability} is $\mathrm{SS}_H=1-Q_H$. -/)]
noncomputable def unsolvedFraction [MeasurableSpace X] [MeasurableSpace Ω] (μ : Measure X)
    (κ : Kernel X Ω) (T : X → Ω → ℕ∞) (H : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, κ x {ω | (H : ℕ∞) < T x ω} ∂μ

/-- The limit `Q_∞ = E_{x∼μ} Pr(T_x = ∞)` of the unsolved fraction. -/
@[blueprint "def:unsolved-limit"
  (statement := /-- $Q_\infty(\theta;\mu)=\mathbb E_{x\sim\mu}\Pr_{\nu_x}(T_x=\infty)$. -/)]
noncomputable def unsolvedLimit [MeasurableSpace X] [MeasurableSpace Ω] (μ : Measure X)
    (κ : Kernel X Ω) (T : X → Ω → ℕ∞) : ℝ≥0∞ :=
  ∫⁻ x, κ x {ω | T x ω = ⊤} ∂μ

end LoopTransformer
