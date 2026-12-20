import LoopTransformer.Chain.Defs

/-!
# The drift criterion (Proposition `prop:potential`)

* `measure_hitTime_gt`: for every realization of the chain, `Pr(T > t) = ∑ₛ ν(s) u_t(s)`
  with the survival probabilities `u_t = survival P G t`.
* `tail_le_of_potential`: Proposition `prop:potential` (a); `tail_le_of_drift` is the same
  bound from the two conditions that the proof uses (`V ≥ 1` and `P V ≤ ρ V` outside `G`).
* `expMoment_isPotential`: Proposition `prop:potential` (b).
* `IsPotential.drift_of_absorbing`: for an absorbing success set the drift inequality of a
  potential holds at every state.

The success set `G` is not assumed to be absorbing.
-/

namespace LoopTransformer

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

variable {S Ω X : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {h : ℕ → Ω → S} {ν : PMF S}
  {P : S → PMF S} {G : Set S}

/-! ## The law of the hitting time -/

/-- A realization of a Markov chain on a countable state space lives on a probability
space. -/
@[blueprint "lem:is-markov-chain-is-probability-measure"
  (statement := /-- If a process $(h_t)_{t\ge0}$ on a measure space $(\Omega,\Pr)$ with
  values in a countable state space $S$ is a Markov chain with initial law $\nu$ and
  transition $P$, then $\Pr$ is a probability measure: $\Pr(\Omega)=1$. -/)]
theorem IsMarkovChain.isProbabilityMeasure [Countable S] (hc : IsMarkovChain Pr h ν P) :
    IsProbabilityMeasure Pr := by
  refine ⟨?_⟩
  have hU : (Set.univ : Set Ω) = ⋃ s, {ω | h 0 ω = s} := by
    ext ω
    simp
  have hd : Pairwise (Function.onFun Disjoint fun s => {ω | h 0 ω = s}) := by
    intro s s' hss
    refine Set.disjoint_left.mpr ?_
    intro ω h1 h2
    exact hss (h1.symm.trans h2)
  rw [hU, measure_iUnion hd (hc.measurable 0)]
  simp_rw [hc.init]
  exact ν.tsum_coe

/-- The event that the chain is in a given set at time `t` is measurable. -/
@[blueprint "lem:is-markov-chain-measurable-set-mem"
  (statement := /-- For a Markov chain $(h_t)_{t\ge0}$ on a countable state space $S$,
  every time $t$ and every set $A\subseteq S$, the event $\{h_t\in A\}$ is measurable. -/)]
theorem IsMarkovChain.measurableSet_mem [Countable S] (hc : IsMarkovChain Pr h ν P) (t : ℕ)
    (A : Set S) : MeasurableSet {ω | h t ω ∈ A} := by
  have : {ω | h t ω ∈ A} = ⋃ s ∈ A, {ω | h t ω = s} := by
    ext ω
    simp
  rw [this]
  exact MeasurableSet.biUnion A.to_countable fun s _ => hc.measurable t s

/-- The event that the chain follows a given path up to time `m` is measurable. -/
@[blueprint "lem:is-markov-chain-measurable-set-path"
  (statement := /-- For a Markov chain $(h_t)_{t\ge0}$ on a state space $S$, every $m$ and
  every path $(p_i)_{i\ge0}$ in $S$, the event $\{h_i=p_i\ (i\le m)\}$ is measurable. -/)]
theorem IsMarkovChain.measurableSet_path (hc : IsMarkovChain Pr h ν P) (m : ℕ) (p : ℕ → S) :
    MeasurableSet {ω | ∀ i ≤ m, h i ω = p i} := by
  have : {ω | ∀ i ≤ m, h i ω = p i} = ⋂ i, ⋂ (_ : i ≤ m), {ω | h i ω = p i} := by
    ext ω
    simp
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hc.measurable i (p i)

/-- The event that the chain is outside `G` at the times `m < j ≤ n` is measurable. -/
@[blueprint "lem:is-markov-chain-measurable-set-avoid"
  (statement := /-- For a Markov chain $(h_t)_{t\ge0}$ on a countable state space $S$,
  every set $G\subseteq S$ and all $m,n$, the event $\{h_j\notin G\ (m<j\le n)\}$ is
  measurable. -/)]
theorem IsMarkovChain.measurableSet_avoid [Countable S] (hc : IsMarkovChain Pr h ν P)
    (G : Set S) (m n : ℕ) : MeasurableSet {ω | ∀ j, m < j → j ≤ n → h j ω ∉ G} := by
  have : {ω | ∀ j, m < j → j ≤ n → h j ω ∉ G}
      = ⋂ j, ⋂ (_ : m < j), ⋂ (_ : j ≤ n), {ω | h j ω ∈ G}ᶜ := by
    ext ω
    simp
  rw [this]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => (hc.measurableSet_mem j G).compl

omit [MeasurableSpace Ω] in
/-- The hitting time exceeds `t` exactly when the chain is outside `G` at times `0, …, t`. -/
@[blueprint "lem:lt-hit-time-iff"
  (statement := /-- For every process $(h_t)_{t\ge0}$ with values in $S$, every set
  $G\subseteq S$, every time $t$ and every outcome $\omega$, we have $T(\omega)>t$ if and
  only if $h_i(\omega)\notin G$ for all $i\le t$. -/)]
theorem lt_hitTime_iff (h : ℕ → Ω → S) (G : Set S) (t : ℕ) (ω : Ω) :
    (t : ℕ∞) < hitTime h G ω ↔ ∀ i ≤ t, h i ω ∉ G := by
  constructor
  · intro hlt i hi hmem
    have h1 : hitTime h G ω ≤ (i : ℕ∞) := iInf₂_le i hmem
    have h2 : (i : ℕ∞) ≤ t := by exact_mod_cast hi
    exact absurd (lt_of_lt_of_le hlt (h1.trans h2)) (lt_irrefl _)
  · intro hall
    have h1 : (t : ℕ∞) + 1 ≤ hitTime h G ω := by
      refine le_iInf₂ fun i hmem => ?_
      have hti : t < i := by
        by_contra hcon
        exact hall i (not_lt.mp hcon) hmem
      exact_mod_cast hti
    exact lt_of_lt_of_le ((ENat.lt_add_one_iff (ENat.natCast_ne_top t)).mpr le_rfl) h1

/-- The event `{T > t}` is measurable. -/
@[blueprint "lem:is-markov-chain-measurable-set-lt-hit-time"
  (statement := /-- For a Markov chain $(h_t)_{t\ge0}$ on a countable state space $S$,
  every set $G\subseteq S$ and every time $t$, the event $\{T>t\}$ is measurable. -/)]
theorem IsMarkovChain.measurableSet_lt_hitTime [Countable S] (hc : IsMarkovChain Pr h ν P)
    (G : Set S) (t : ℕ) : MeasurableSet {ω | (t : ℕ∞) < hitTime h G ω} := by
  have hset : {ω | (t : ℕ∞) < hitTime h G ω}
      = ⋂ i, ⋂ (_ : i ≤ t), {ω | h i ω ∈ G}ᶜ := by
    ext ω
    simp [lt_hitTime_iff]
  rw [hset]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (hc.measurableSet_mem i G).compl

/-- The survival probability vanishes on the success set. -/
@[blueprint "lem:survival-of-mem"
  (statement := /-- If $s\in G$, then $u_t(s)=0$ for all $t$. -/)]
theorem survival_of_mem {s : S} (hs : s ∈ G) (t : ℕ) : survival P G t s = 0 := by
  cases t <;> simp [survival, hs]

/-- Outside the success set the survival probability at time `0` is `1`. -/
@[blueprint "lem:survival-zero-of-not-mem"
  (statement := /-- If $s\notin G$, then $u_0(s)=1$. -/)]
theorem survival_zero_of_notMem {s : S} (hs : s ∉ G) : survival P G 0 s = 1 := by
  simp [survival, hs]

/-- Outside the success set the survival probabilities satisfy the first-step recursion. -/
@[blueprint "lem:survival-succ-of-not-mem"
  (statement := /-- If $s\notin G$, then $u_{t+1}(s)=\sum_{s'}P(s,s')\,u_t(s')$ for all
  $t$. -/)]
theorem survival_succ_of_notMem {s : S} (hs : s ∉ G) (t : ℕ) :
    survival P G (t + 1) s = ∑' s', P s s' * survival P G t s' := by
  simp [survival, hs]

/-- The survival probabilities are at most `1`. -/
@[blueprint "lem:survival-le-one"
  (statement := /-- $u_t(s)\le1$ for all $t$ and all states $s$. -/)]
theorem survival_le_one (P : S → PMF S) (G : Set S) (t : ℕ) (s : S) :
    survival P G t s ≤ 1 := by
  induction t generalizing s with
  | zero =>
    by_cases hs : s ∈ G
    · rw [survival_of_mem hs]
      exact zero_le
    · rw [survival_zero_of_notMem hs]
  | succ t ih =>
    by_cases hs : s ∈ G
    · rw [survival_of_mem hs]
      exact zero_le
    · rw [survival_succ_of_notMem hs]
      calc ∑' s', P s s' * survival P G t s' ≤ ∑' s', P s s' * 1 :=
            ENNReal.tsum_le_tsum fun s' => by gcongr; exact ih s'
        _ = 1 := by simp_rw [mul_one]; exact (P s).tsum_coe

/-- Markov property: after a path ending at `p m ∉ G`, the chain avoids `G` for `t` more
steps with probability `survival P G t (p m)`. -/
@[blueprint "lem:is-markov-chain-measure-path-avoid"
  (statement := /-- Let $(h_t)_{t\ge0}$ be a Markov chain on a countable state space $S$
  with transition $P$, and let $G\subseteq S$. For all $t$, $m$ and every path
  $(p_i)_{i\ge0}$ in $S$ with $p_m\notin G$,
  $\Pr\bigl(h_i=p_i\ (i\le m),\ h_j\notin G\ (m<j\le m+t)\bigr)
  =\Pr\bigl(h_i=p_i\ (i\le m)\bigr)\,u_t(p_m)$. -/)]
theorem IsMarkovChain.measure_path_avoid [Countable S] (hc : IsMarkovChain Pr h ν P)
    (G : Set S) (t : ℕ) : ∀ (m : ℕ) (p : ℕ → S), p m ∉ G →
      Pr {ω | (∀ i ≤ m, h i ω = p i) ∧ ∀ j, m < j → j ≤ m + t → h j ω ∉ G}
        = Pr {ω | ∀ i ≤ m, h i ω = p i} * survival P G t (p m) := by
  induction t with
  | zero =>
    intro m p hp
    have hset : {ω | (∀ i ≤ m, h i ω = p i) ∧ ∀ j, m < j → j ≤ m + 0 → h j ω ∉ G}
        = {ω | ∀ i ≤ m, h i ω = p i} := by
      ext ω
      refine ⟨fun hω => hω.1, fun hω => ⟨hω, fun j h1 h2 => ?_⟩⟩
      omega
    rw [hset, survival_zero_of_notMem hp, mul_one]
  | succ t ih =>
    intro m p hp
    -- decompose the event over the value `s'` of `h (m + 1)`
    let B : S → Set Ω := fun s' =>
      {ω | (∀ i ≤ m, h i ω = p i) ∧ h (m + 1) ω = s' ∧
        ∀ j, m < j → j ≤ m + (t + 1) → h j ω ∉ G}
    have hset : {ω | (∀ i ≤ m, h i ω = p i) ∧ ∀ j, m < j → j ≤ m + (t + 1) → h j ω ∉ G}
        = ⋃ s', B s' := by
      ext ω
      simp [B]
    have hd : Pairwise (Function.onFun Disjoint B) := by
      intro s s' hss
      refine Set.disjoint_left.mpr ?_
      intro ω h1 h2
      exact hss (h1.2.1.symm.trans h2.2.1)
    have hm : ∀ s', MeasurableSet (B s') := fun s' =>
      (hc.measurableSet_path m p).inter
        ((hc.measurable (m + 1) s').inter (hc.measurableSet_avoid G m (m + (t + 1))))
    have hB : ∀ s', Pr (B s')
        = Pr {ω | ∀ i ≤ m, h i ω = p i} * (P (p m) s' * survival P G t s') := by
      intro s'
      by_cases hs' : s' ∈ G
      · have hempty : B s' = ∅ := by
          ext ω
          simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ h1 h2
          exact h2 (m + 1) (by omega) (by omega) (h1 ▸ hs')
        rw [hempty, measure_empty, survival_of_mem hs', mul_zero, mul_zero]
      · have hp' : Function.update p (m + 1) s' (m + 1) ∉ G := by
          rw [Function.update_self]
          exact hs'
        have hpm : ∀ i ≤ m, Function.update p (m + 1) s' i = p i := fun i hi =>
          Function.update_of_ne (by omega) _ _
        have hB' : B s' = {ω | (∀ i ≤ m + 1, h i ω = Function.update p (m + 1) s' i) ∧
            ∀ j, m + 1 < j → j ≤ m + 1 + t → h j ω ∉ G} := by
          ext ω
          simp only [B, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨h1, h2, h3⟩
            refine ⟨fun i hi => ?_, fun j hj1 hj2 => h3 j (by omega) (by omega)⟩
            rcases Nat.lt_or_ge i (m + 1) with hi' | hi'
            · rw [hpm i (by omega)]
              exact h1 i (by omega)
            · obtain rfl : i = m + 1 := by omega
              rw [Function.update_self]
              exact h2
          · rintro ⟨h1, h2⟩
            have h3 : h (m + 1) ω = s' := by
              rw [h1 (m + 1) le_rfl, Function.update_self]
            refine ⟨fun i hi => ?_, h3, fun j hj1 hj2 => ?_⟩
            · rw [h1 i (by omega), hpm i hi]
            · rcases Nat.lt_or_ge (m + 1) j with hj | hj
              · exact h2 j hj (by omega)
              · obtain rfl : j = m + 1 := by omega
                rw [h3]
                exact hs'
        have hpre : {ω | ∀ i ≤ m, h i ω = Function.update p (m + 1) s' i}
            = {ω | ∀ i ≤ m, h i ω = p i} := by
          ext ω
          simp only [Set.mem_ofPred_eq]
          exact forall₂_congr fun i hi => by rw [hpm i hi]
        rw [hB', ih (m + 1) _ hp', hc.step m, hpre, hpm m le_rfl, Function.update_self,
          mul_assoc]
    rw [hset, measure_iUnion hd hm, survival_succ_of_notMem hp, ← ENNReal.tsum_mul_left]
    exact tsum_congr hB

/-- For every realization of the chain, the tail of the hitting time is given by the
survival probabilities: `Pr(T > t) = ∑ₛ ν(s) Pr_s(T > t)`. -/
@[blueprint "lem:hit-time-tail"
  (statement := /-- For every realization of the chain,
  $\Pr_\nu(T>t)=\sum_s\nu(s)\,u_t(s)$, where $u_t(s)=\Pr_s(T>t)$ is the survival
  probability. -/)]
theorem measure_hitTime_gt [Countable S] (hc : IsMarkovChain Pr h ν P) (G : Set S) (t : ℕ) :
    Pr {ω | (t : ℕ∞) < hitTime h G ω} = ∑' s, ν s * survival P G t s := by
  /-- Step 1: $\{T>t\}=\{h_i\notin G\ (i\le t)\}$ is the disjoint union over $s$ of the
  events $B_s=\{h_0=s,\ h_i\notin G\ (i\le t)\}$, so $\Pr(T>t)=\sum_s\Pr(B_s)$. -/
  let B : S → Set Ω := fun s =>
    {ω | (∀ i ≤ 0, h i ω = s) ∧ h 0 ω ∉ G ∧ ∀ j, 0 < j → j ≤ 0 + t → h j ω ∉ G}
  have hset : {ω | (t : ℕ∞) < hitTime h G ω} = ⋃ s, B s := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, lt_hitTime_iff, B]
    constructor
    · intro hω
      exact ⟨h 0 ω, by simp, hω 0 (Nat.zero_le t), fun j _ hj => hω j (by omega)⟩
    · rintro ⟨s, -, h2, h3⟩ i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact h2
      · exact h3 i hi0 (by omega)
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro s s' hss
    refine Set.disjoint_left.mpr ?_
    intro ω h1 h2
    exact hss ((h1.1 0 le_rfl).symm.trans (h2.1 0 le_rfl))
  have hm : ∀ s, MeasurableSet (B s) := fun s =>
    (hc.measurableSet_path 0 fun _ => s).inter
      ((hc.measurableSet_mem 0 G).compl.inter (hc.measurableSet_avoid G 0 (0 + t)))
  /-- Step 2: $\Pr(B_s)=\nu(s)\,u_t(s)$. For $s\in G$ both sides vanish; for $s\notin G$
  this is the Markov property for the path $(s)$ of length $0$. -/
  have hB : ∀ s, Pr (B s) = ν s * survival P G t s := by
    intro s
    by_cases hs : s ∈ G
    · have hempty : B s = ∅ := by
        ext ω
        simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        exact absurd (h1 0 le_rfl ▸ hs) h2
      rw [hempty, measure_empty, survival_of_mem hs, mul_zero]
    · have hB' : B s = {ω | (∀ i ≤ 0, h i ω = (fun _ => s) i) ∧
          ∀ j, 0 < j → j ≤ 0 + t → h j ω ∉ G} := by
        ext ω
        simp only [B, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, -, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          exact ⟨h1, by rw [h1 0 le_rfl]; exact hs, h3⟩
      have hinit : {ω | ∀ i ≤ 0, h i ω = (fun _ => s) i} = {ω | h 0 ω = s} := by
        ext ω
        simp
      rw [hB', hc.measure_path_avoid G t 0 (fun _ => s) hs, hinit, hc.init]
  rw [hset, measure_iUnion hd hm]
  exact tsum_congr hB

/-! ## Proposition `prop:potential` -/

/-- If `V ≥ 1` and `P V ≤ ρ V` outside `G`, then `Pr_s(T > t) ≤ ρ^t V(s)` for all `s`, `t`. -/
@[blueprint "lem:survival-le-of-drift"
  (statement := /-- Let $\rho\in[0,\infty]$ and $V:S\to[0,\infty]$ satisfy $V\ge1$ and
  $PV\le\rho\,V$ on $S\setminus G$. Then $u_t(s)\le\rho^t\,V(s)$ for all $t$ and all
  states $s$. -/)]
theorem survival_le_of_drift {ρ : ℝ≥0∞} {V : S → ℝ≥0∞} (h1 : ∀ s ∉ G, 1 ≤ V s)
    (hd : ∀ s ∉ G, ∑' s', P s s' * V s' ≤ ρ * V s) (t : ℕ) (s : S) :
    survival P G t s ≤ ρ ^ t * V s := by
  induction t generalizing s with
  | zero =>
    by_cases hs : s ∈ G
    · rw [survival_of_mem hs]
      exact zero_le
    · rw [survival_zero_of_notMem hs, pow_zero, one_mul]
      exact h1 s hs
  | succ t ih =>
    by_cases hs : s ∈ G
    · rw [survival_of_mem hs]
      exact zero_le
    · rw [survival_succ_of_notMem hs]
      calc ∑' s', P s s' * survival P G t s'
          ≤ ∑' s', P s s' * (ρ ^ t * V s') :=
            ENNReal.tsum_le_tsum fun s' => by gcongr; exact ih s'
        _ = ρ ^ t * ∑' s', P s s' * V s' := by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun s' => by ring
        _ ≤ ρ ^ t * (ρ * V s) := by gcongr; exact hd s hs
        _ = ρ ^ (t + 1) * V s := by ring

/-- **Proposition `prop:potential` (a), from the drift alone.** If `V ≥ 1` and `P V ≤ ρ V`
outside `G`, then `Pr_ν(T > t) ≤ ρ^t ν V` for all `t`. Neither `V = 0` on `G` nor `ν V < ∞`
nor any condition on the transitions out of `G` is used. -/
@[blueprint "prop:potential-a-drift"
  (statement := /-- Let $\rho\in[0,\infty]$ and $V:S\to[0,\infty]$ satisfy $V\ge1$ and
  $PV\le\rho\,V$ on $S\setminus G$. Then $\Pr_\nu(T>t)\le\rho^t\,\nu V$ for all $t$.
  (Neither $V=0$ on $G$ nor $\nu V<\infty$ is needed, and $G$ need not be absorbing.) -/)]
theorem tail_le_of_drift [Countable S] (hc : IsMarkovChain Pr h ν P) {ρ : ℝ≥0∞}
    {V : S → ℝ≥0∞} (h1 : ∀ s ∉ G, 1 ≤ V s) (hd : ∀ s ∉ G, ∑' s', P s s' * V s' ≤ ρ * V s)
    (t : ℕ) : Pr {ω | (t : ℕ∞) < hitTime h G ω} ≤ ρ ^ t * ∑' s, ν s * V s := by
  /-- Step 1: by induction on $t$, $u_t(s)=\Pr_s(T>t)\le\rho^t V(s)$ for every state $s$:
  both $u_0$ and $u_{t+1}$ vanish on $G$, $u_0=1\le V$ outside $G$ and, for $s\notin G$,
  $u_{t+1}(s)=\sum_{s'}P(s,s')u_t(s')\le\rho^t\,PV(s)\le\rho^{t+1}V(s)$. The drift
  inequality is used at states $s\notin G$ only. -/
  have hsurv : ∀ s, survival P G t s ≤ ρ ^ t * V s := survival_le_of_drift h1 hd t
  /-- Step 2: sum against $\nu$:
  $\Pr_\nu(T>t)=\sum_s\nu(s)u_t(s)\le\rho^t\sum_s\nu(s)V(s)$. -/
  rw [measure_hitTime_gt hc G t]
  calc ∑' s, ν s * survival P G t s
      ≤ ∑' s, ν s * (ρ ^ t * V s) :=
        ENNReal.tsum_le_tsum fun s => by gcongr; exact hsurv s
    _ = ρ ^ t * ∑' s, ν s * V s := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun s => by ring

/-- **Proposition `prop:potential` (a).** If `V` is a potential with rate `ρ`, then
`Pr_ν(T > t) ≤ ρ^t ν V` for all `t`. -/
@[blueprint "prop:potential-a"
  (statement := /-- If $V$ is a potential with rate $\rho$, then
  $\Pr_\nu(T>t)\le\rho^t\,\nu V$ for all $t$. -/)]
theorem tail_le_of_potential [Countable S] (hc : IsMarkovChain Pr h ν P) {ρ : ℝ≥0∞}
    {V : S → ℝ≥0∞} (hV : IsPotential P G ν ρ V) (t : ℕ) :
    Pr {ω | (t : ℕ∞) < hitTime h G ω} ≤ ρ ^ t * ∑' s, ν s * V s := by
  /-- Step 1: a potential satisfies $V\ge1$ and $PV\le\rho\,V$ on $S\setminus G$, so
  Proposition~\ref{prop:potential-a-drift} applies: $u_t(s)=\Pr_s(T>t)\le\rho^tV(s)$ by
  induction on $t$, and summing against $\nu$ gives the claim. -/
  exact tail_le_of_drift hc hV.one_le hV.drift t

/-- For an absorbing success set the drift inequality of a potential holds at every state:
the definition of a potential agrees with the one that requires `P V ≤ ρ V` everywhere. -/
@[blueprint "lem:potential-absorbing"
  (statement := /-- Assume that $G$ is absorbing and let $V$ be a potential with rate
  $\rho$. Then $PV\le\rho\,V$ at every state: for an absorbing success set, requiring the
  drift inequality on $S\setminus G$ is the same as requiring it on all of $S$. -/)]
theorem IsPotential.drift_of_absorbing {ρ : ℝ≥0∞} {V : S → ℝ≥0∞} (hG : Absorbing P G)
    (hV : IsPotential P G ν ρ V) (s : S) : ∑' s', P s s' * V s' ≤ ρ * V s := by
  by_cases hs : s ∈ G
  · /-- Step 1 (on $G$): $G$ is absorbing and $V=0$ on $G$, so every term of
    $PV(s)=\sum_{s'}P(s,s')V(s')$ vanishes for $s\in G$. -/
    have hzero : ∑' s', P s s' * V s' = 0 := by
      rw [ENNReal.tsum_eq_zero]
      intro s'
      by_cases hs' : s' ∈ G
      · rw [hV.zero_on s' hs', mul_zero]
      · rw [hG s hs s' hs', zero_mul]
    rw [hzero]
    exact zero_le
  · /-- Step 2 (off $G$): this is the drift inequality of the definition. -/
    exact hV.drift s hs

/-- On the success set the exponential moment is `0`. -/
@[blueprint "lem:exp-moment-of-mem"
  (statement := /-- If $s\in G$, then $V_r(s)=0$ for every $r\in[0,\infty]$. -/)]
theorem expMoment_of_mem {s : S} (hs : s ∈ G) (r : ℝ≥0∞) : expMoment P G r s = 0 := by
  simp [expMoment, hs]

/-- For every state, `V_r = u_0 + (r - 1) ∑ₜ r^t u_t` with `u_t = survival P G t`. -/
@[blueprint "lem:exp-moment-eq"
  (statement := /-- For every $r\in[0,\infty]$ and every state $s$,
  $V_r(s)=u_0(s)+(r-1)\sum_{t\ge0}r^t\,u_t(s)$, where $r-1$ is read as $0$ when $r<1$. -/)]
theorem expMoment_eq (P : S → PMF S) (G : Set S) (r : ℝ≥0∞) (s : S) :
    expMoment P G r s
      = survival P G 0 s + (r - 1) * ∑' t : ℕ, r ^ t * survival P G t s := by
  by_cases hs : s ∈ G
  · simp [expMoment, hs, survival_of_mem hs]
  · simp [expMoment, hs, survival_zero_of_notMem hs]

/-- First-step identity for `W = ∑ₜ r^t u_t`: `P W (s) = ∑ₜ r^t u_{t+1}(s)` for `s ∉ G`. -/
@[blueprint "lem:tsum-mul-tsum-pow-mul-survival"
  (statement := /-- If $s\notin G$, then for every $r\in[0,\infty]$,
  $\sum_{s'}P(s,s')\sum_{t\ge0}r^t\,u_t(s')=\sum_{t\ge0}r^t\,u_{t+1}(s)$. -/)]
theorem tsum_mul_tsum_pow_mul_survival {s : S} (hs : s ∉ G) (r : ℝ≥0∞) :
    ∑' s', P s s' * ∑' t : ℕ, r ^ t * survival P G t s'
      = ∑' t : ℕ, r ^ t * survival P G (t + 1) s := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun t => ?_
  rw [survival_succ_of_notMem hs, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun s' => by ring

/-- **Proposition `prop:potential` (b).** If `Pr_ν(T > t) ≤ C q^t` for all `t` and
`1 < r < 1/q`, then `V(s) = E_s[r^T]` for `s ∉ G` and `V = 0` on `G` is a potential with
rate `1/r`: `V ≥ 1` outside `G`, `P V ≤ r⁻¹ V` outside `G` and `ν V < ∞`. The success set
need not be absorbing. -/
@[blueprint "prop:potential-b"
  (statement := /-- If $\Pr_\nu(T>t)\le Ce^{-ct}$ for all $t$ and $1<r<e^c$, then
  $V(s)=\mathbb E_s[r^{T}]$ for $s\notin G$ and $V=0$ on $G$ satisfies $V\ge1$ outside
  $G$, $PV\le r^{-1}V$ on $S\setminus G$ and $\nu V<\infty$: it is a potential with rate
  $r^{-1}$ (with values in $[0,\infty]$, finite on the states reachable from $\nu$). The
  success set $G$ need not be absorbing. -/)]
theorem expMoment_isPotential [Countable S] (hc : IsMarkovChain Pr h ν P)
    {C q r : ℝ≥0∞} (hC : C ≠ ∞) (hr : 1 < r) (hr' : r ≠ ∞)
    (hrq : r * q < 1) (htail : ∀ t : ℕ, Pr {ω | (t : ℕ∞) < hitTime h G ω} ≤ C * q ^ t) :
    IsPotential P G ν r⁻¹ (expMoment P G r) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  refine ⟨fun s hs => expMoment_of_mem hs r, fun s hs => ?_, fun s hs => ?_, ?_⟩
  · simp [expMoment, hs]
  · /-- Step 1 (drift at $s\notin G$): let $W=\sum_t r^tu_t$ and
    $U=\sum_t r^tu_{t+1}(s)$. Then $W(s)=1+rU$ and, by the first-step recursion and
    Tonelli, $PW(s)=U$. -/
    set U : ℝ≥0∞ := ∑' t : ℕ, r ^ t * survival P G (t + 1) s with hU
    have hW : ∑' t : ℕ, r ^ t * survival P G t s = 1 + r * U := by
      rw [tsum_eq_zero_add' ENNReal.summable, pow_zero, one_mul,
        survival_zero_of_notMem hs, hU, ← ENNReal.tsum_mul_left]
      congr 1
      exact tsum_congr fun t => by ring
    have hPW : ∑' s', P s s' * ∑' t : ℕ, r ^ t * survival P G t s' = U :=
      tsum_mul_tsum_pow_mul_survival hs r
    have hP0 : ∑' s', P s s' * survival P G 0 s' ≤ 1 := by
      rw [← survival_succ_of_notMem hs]
      exact survival_le_one P G 1 s
    /-- Step 2: since $V_r=u_0+(r-1)W$, we get
    $PV_r(s)=Pu_0(s)+(r-1)U\le1+(r-1)U=r^{-1}\bigl(1+(r-1)(1+rU)\bigr)=r^{-1}V_r(s)$. -/
    calc ∑' s', P s s' * expMoment P G r s'
        = ∑' s', (P s s' * survival P G 0 s'
            + (r - 1) * (P s s' * ∑' t : ℕ, r ^ t * survival P G t s')) :=
          tsum_congr fun s' => by rw [expMoment_eq]; ring
      _ = ∑' s', P s s' * survival P G 0 s' + (r - 1) * U := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, hPW]
      _ ≤ 1 + (r - 1) * U := by gcongr
      _ = r⁻¹ * (r + (r - 1) * (r * U)) := by
          rw [mul_add, ENNReal.inv_mul_cancel hr0 hr']
          congr 1
          calc (r - 1) * U = (r - 1) * (r⁻¹ * r * U) := by
                rw [ENNReal.inv_mul_cancel hr0 hr', one_mul]
            _ = r⁻¹ * ((r - 1) * (r * U)) := by ring
      _ = r⁻¹ * expMoment P G r s := by
          have hmul : (r - 1) * (1 + r * U) = r - 1 + (r - 1) * (r * U) := by ring
          rw [expMoment_eq, survival_zero_of_notMem hs, hW, hmul, ← add_assoc,
            add_tsub_cancel_of_le hr.le]
  · /-- Step 3 (integrability): by Tonelli and the formula for the tail,
    $\nu W=\sum_t r^t\Pr_\nu(T>t)\le C\sum_t(rq)^t=C(1-rq)^{-1}<\infty$. -/
    have hνW : ∑' s, ν s * ∑' t : ℕ, r ^ t * survival P G t s
        = ∑' t : ℕ, r ^ t * Pr {ω | (t : ℕ∞) < hitTime h G ω} := by
      simp_rw [← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun t => ?_
      rw [measure_hitTime_gt hc G t, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun s => by ring
    have hbound : ∑' s, ν s * ∑' t : ℕ, r ^ t * survival P G t s ≤ C * (1 - r * q)⁻¹ := by
      rw [hνW]
      calc ∑' t : ℕ, r ^ t * Pr {ω | (t : ℕ∞) < hitTime h G ω}
          ≤ ∑' t : ℕ, C * (r * q) ^ t := by
            refine ENNReal.tsum_le_tsum fun t => ?_
            calc r ^ t * Pr {ω | (t : ℕ∞) < hitTime h G ω}
                ≤ r ^ t * (C * q ^ t) := by gcongr; exact htail t
              _ = C * (r * q) ^ t := by rw [mul_pow]; ring
        _ = C * (1 - r * q)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hfin : C * (1 - r * q)⁻¹ ≠ ∞ :=
      ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hrq).ne')
    /-- Step 4: $\nu V_r\le\sum_s\nu(s)\bigl(1+(r-1)W(s)\bigr)=1+(r-1)\,\nu W<\infty$. -/
    have hle : ∑' s, ν s * expMoment P G r s
        ≤ 1 + (r - 1) * ∑' s, ν s * ∑' t : ℕ, r ^ t * survival P G t s := by
      calc ∑' s, ν s * expMoment P G r s
          ≤ ∑' s, (ν s + (r - 1) * (ν s * ∑' t : ℕ, r ^ t * survival P G t s)) := by
            refine ENNReal.tsum_le_tsum fun s => ?_
            rw [expMoment_eq]
            calc ν s * (survival P G 0 s + (r - 1) * ∑' t : ℕ, r ^ t * survival P G t s)
                ≤ ν s * (1 + (r - 1) * ∑' t : ℕ, r ^ t * survival P G t s) := by
                  gcongr
                  exact survival_le_one P G 0 s
              _ = ν s + (r - 1) * (ν s * ∑' t : ℕ, r ^ t * survival P G t s) := by ring
        _ = 1 + (r - 1) * ∑' s, ν s * ∑' t : ℕ, r ^ t * survival P G t s := by
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ν.tsum_coe]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ?_⟩) hle
    exact ENNReal.mul_ne_top (ENNReal.sub_ne_top hr') (ne_top_of_le_ne_top hfin hbound)

end LoopTransformer
