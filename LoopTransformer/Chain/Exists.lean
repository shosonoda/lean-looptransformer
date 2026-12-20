import LoopTransformer.Chain.Defs
import LoopTransformer.ToMathlib.TauCeti.MarkovChain

/-!
# Existence of Markov chains

`IsMarkovChain Pr h ν P` (in `Chain/Defs.lean`) is an abstract description of a realization
of a Markov chain: a process on some probability space with the product formula for finite
paths. This file shows that the description is not vacuous: every initial law `ν` and every
transition law `P` on a countable state space are realized, on the path space `ℕ → S` with
the coordinate process, by the path law of the chain (the Ionescu–Tulcea measure
`TauCeti.Probability.markovChainLaw`).
-/

namespace LoopTransformer

open MeasureTheory ProbabilityTheory

universe u

/-- The transition law `P` on a countable state space, as a kernel `s ↦ (P s).toMeasure`. -/
@[blueprint "def:pmf-kernel"
  (statement := /-- For a transition law $P$ on a countable state space $S$ with
  measurable singletons, the \emph{kernel of $P$} is the kernel $s\mapsto P(s,\cdot)$
  from $S$ to $S$. -/)]
noncomputable def pmfKernel {S : Type u} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : S → PMF S) : Kernel S S :=
  Kernel.ofFunOfCountable fun s => (P s).toMeasure

/-- The kernel of a transition law is a Markov kernel. -/
instance pmfKernel.instIsMarkovKernel {S : Type u} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : S → PMF S) : IsMarkovKernel (pmfKernel P) :=
  ⟨fun s => inferInstanceAs (IsProbabilityMeasure (P s).toMeasure)⟩

/-- The kernel of a transition law gives the mass `P s s'` to the singleton `{s'}`. -/
@[blueprint "lem:pmf-kernel-apply-singleton"
  (statement := /-- For a transition law $P$ on a countable state space $S$ with
  measurable singletons and all states $s,s'$, the kernel of $P$ gives the mass
  $P(s,s')$ to the singleton $\{s'\}$ from the state $s$. -/)]
theorem pmfKernel_apply_singleton {S : Type u} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (P : S → PMF S) (s s' : S) :
    pmfKernel P s {s'} = P s s' :=
  (P s).toMeasure_apply_singleton s' (measurableSet_singleton s')

/-- The mass that the path law of a chain gives to a finite path of the coordinate process:
the initial weight times the product of the transition weights. -/
@[blueprint "lem:markov-chain-law-path-apply"
  (statement := /-- Let $S$ be a measurable space with measurable singletons, $\mu$ a
  probability measure on $S$ and $\kappa$ a Markov kernel from $S$ to $S$. Under the path
  law on $S^{\mathbb N}$ of the chain with initial law $\mu$ and kernel $\kappa$, the
  event $\{\omega:\omega_i=p_i\ (i\le t)\}$ has mass
  $\mu(\{p_0\})\prod_{i<t}\kappa(p_i,\{p_{i+1}\})$, for every $t$ and every path
  $(p_i)_{i\ge0}$ in $S$. -/)]
theorem markovChainLaw_path_apply {S : Type u} [MeasurableSpace S] [MeasurableSingletonClass S]
    (μ : Measure S) [IsProbabilityMeasure μ] (κ : Kernel S S) [IsMarkovKernel κ] (t : ℕ)
    (p : ℕ → S) :
    TauCeti.Probability.markovChainLaw μ κ {ω | ∀ i ≤ t, ω i = p i}
      = μ {p 0} * ∏ i : Fin t, κ (p i) {p (i + 1)} := by
  /-- Step 1: the path event is the preimage of the singleton $\{(p_0,\dots,p_t)\}$ under
  the prefix map $\omega\mapsto(\omega_0,\dots,\omega_t)$. -/
  have hset : {ω : ℕ → S | ∀ i ≤ t, ω i = p i}
      = (fun (x : ℕ → S) (i : Fin (t + 1)) => x i.1) ⁻¹' {fun i : Fin (t + 1) => p i.1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
    exact ⟨fun h i => h i.1 (Nat.lt_succ_iff.1 i.2), fun h i hi => h ⟨i, Nat.lt_succ_iff.2 hi⟩⟩
  /-- Step 2: the prefix map is measurable and the singleton is measurable, so the mass of
  the event is the mass of the singleton under the law of the prefix, which is given by the
  product formula for the path law. -/
  rw [hset, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _),
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  simp

/-- On a countable state space with measurable singletons, the coordinate process on the path
space is a Markov chain under the path law of the chain. -/
@[blueprint "lem:is-markov-chain-markov-chain-law"
  (statement := /-- Let $S$ be a countable state space with measurable singletons. For
  every initial law $\nu$ and every transition law $P$ on $S$, the coordinate process on
  the path space $S^{\mathbb N}$ is a Markov chain with initial law $\nu$ and transition
  $P$ under the path law of the chain with initial law $\nu$ and kernel
  $s\mapsto P(s,\cdot)$. -/)]
theorem isMarkovChain_markovChainLaw {S : Type u} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (ν : PMF S) (P : S → PMF S) :
    IsMarkovChain (TauCeti.Probability.markovChainLaw ν.toMeasure (pmfKernel P))
      (fun (t : ℕ) (ω : ℕ → S) => ω t) ν P where
  measurable t s := (measurableSet_singleton s).preimage (measurable_pi_apply t)
  init s := by
    /-- Step 1: $\{\omega_0=s\}$ is the event of the path of length $0$ through $s$, of mass
    $\nu(s)$ by the product formula. -/
    have hset : {ω : ℕ → S | ω 0 = s} = {ω | ∀ i ≤ 0, ω i = (fun _ => s) i} := by
      ext ω
      simp
    rw [hset, markovChainLaw_path_apply]
    simp [PMF.toMeasure_apply_singleton]
  step t p := by
    /-- Step 2: by the product formula on both sides, the path of length $t+1$ has one more
    factor, the last one, which is $P(p_t,p_{t+1})$. -/
    rw [markovChainLaw_path_apply, markovChainLaw_path_apply, Fin.prod_univ_castSucc, mul_assoc]
    simp [pmfKernel_apply_singleton]

/-- **Markov chains exist.** Every initial law and every transition law on a countable state
space are realized by a Markov chain. -/
@[blueprint "lem:chain-exists"
  (statement := /-- For every initial law $\nu$ and every transition law $P$ on a countable
  state space $S$ there are a probability space and a process $(h_t)_{t\ge0}$ on it that
  is a Markov chain with initial law $\nu$ and transition law $P$: one can take the path
  space $S^{\mathbb N}$ with the coordinate process and the path law of the chain. -/)]
theorem exists_isMarkovChain {S : Type u} [Countable S] (ν : PMF S) (P : S → PMF S) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Pr : Measure Ω) (h : ℕ → Ω → S),
      IsMarkovChain Pr h ν P := by
  /-- Step 1: give $S$ the discrete $\sigma$-algebra; then every singleton is measurable. -/
  let : MeasurableSpace S := ⊤
  have : MeasurableSingletonClass S := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  /-- Step 2: on the path space $S^{\mathbb N}$ with the product $\sigma$-algebra, the
  coordinate process is a Markov chain with initial law $\nu$ and transition law $P$ under
  the path law of the chain with initial law $\nu$ and kernel $s\mapsto P(s,\cdot)$. -/
  exact ⟨ℕ → S, inferInstance, TauCeti.Probability.markovChainLaw ν.toMeasure (pmfKernel P),
    fun t ω => ω t, isMarkovChain_markovChainLaw ν P⟩

end LoopTransformer
