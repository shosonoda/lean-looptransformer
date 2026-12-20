import LoopTransformer.Chain.Potential

/-!
# Theorem `thm:reach` (a), (b): the curve converges, and the equivalence on finite state spaces

* `unsolvedFraction_antitone`, `unsolvedFraction_tendsto`: Theorem `thm:reach` (a).
* `hasGeometricTail_iff_hasPotential`: on a countable state space the success time has a
  geometric tail if and only if a potential exists; either implies almost sure success
  (`measure_hitTime_lt_top_eq_one_of_hasGeometricTail`).
* `reach_tfae`: Theorem `thm:reach` (b): almost sure success, a geometric tail and the
  existence of a potential are equivalent on a finite state space.
  `reach_tfae_of_finite_visits` is the same equivalence on a countable state space on which
  the chain visits only finitely many states outside the success set.
* `not_hasPotential_iff`, `measure_no_potential_eq`, `unsolvedLimit_le_measure_pos`,
  `unsolvedLimit_eq_measure_pos`: the consequences for the plateau (the first two also in the
  form `_of_finite_visits`, where the finite set of visited states may depend on the input).
  `unsolvedLimit_le_measure_no_potential`: on a countable state space the plateau is at most
  the mass of the inputs without a potential.

The success set `G` is not assumed to be absorbing: the success time and the survival
probabilities do not depend on the transitions out of `G`.

The helper lemmas on the survival probabilities `u_t = survival P G t` (`survival_antitone`,
the semigroup inequality `survival_add_le` and the geometric decay `survival_mul_pow_le` on a
set closed under the transitions from states outside `G`) hold on every state space;
finiteness enters only through `exists_survival_le`.
-/

namespace LoopTransformer

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

variable {S Ω X : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {h : ℕ → Ω → S} {ν : PMF S}
  {P : S → PMF S} {G : Set S}

/-! ## Events of the form `{H < T}` and `{T = ⊤}` -/

/-- The event `{T = ⊤}` is the intersection of the events `{H < T}`. -/
@[blueprint "lem:set-of-eq-top-eq-iinter-nat-cast-lt"
  (statement := /-- For every function $T$ with values in $\mathbb N\cup\{\infty\}$,
  $\{T=\infty\}=\bigcap_{H\in\mathbb N}\{T>H\}$. -/)]
theorem setOf_eq_top_eq_iInter_natCast_lt {α : Type*} (T : α → ℕ∞) :
    {a | T a = ⊤} = ⋂ H : ℕ, {a | (H : ℕ∞) < T a} := by
  ext a
  simp [ENat.eq_top_iff_forall_gt]

/-- The events `{H < T}` decrease in `H`. -/
@[blueprint "lem:antitone-set-of-nat-cast-lt"
  (statement := /-- For every function $T$ with values in $\mathbb N\cup\{\infty\}$, the
  sets $\{T>H\}$ decrease in $H\in\mathbb N$. -/)]
theorem antitone_setOf_natCast_lt {α : Type*} (T : α → ℕ∞) :
    Antitone fun H : ℕ => {a | (H : ℕ∞) < T a} := by
  intro H H' hHH' a (ha : (H' : ℕ∞) < T a)
  exact lt_of_le_of_lt (Nat.cast_le.mpr hHH') ha

/-- The probability of `{H < T x}` is a measurable function of the input `x`. -/
@[blueprint "lem:measurable-kernel-nat-cast-lt"
  (statement := /-- Let $\kappa$ be an s-finite kernel from $X$ to $\Omega$ and let
  $T_x(\omega)\in\mathbb N\cup\{\infty\}$ be such that the set
  $\{(x,\omega):T_x(\omega)>H\}$ is measurable in $X\times\Omega$ for every $H$. Then
  $x\mapsto\kappa_x(T_x>H)$ is measurable for every $H$. -/)]
theorem measurable_kernel_natCast_lt [MeasurableSpace X] (κ : Kernel X Ω) [IsSFiniteKernel κ]
    (T : X → Ω → ℕ∞) (hT : ∀ H : ℕ, MeasurableSet {p : X × Ω | (H : ℕ∞) < T p.1 p.2})
    (H : ℕ) : Measurable fun x => κ x {ω | (H : ℕ∞) < T x ω} :=
  Kernel.measurable_kernel_prodMk_left (hT H)

/-- The probability of `{T x = ⊤}` is a measurable function of the input `x`. -/
@[blueprint "lem:measurable-kernel-eq-top"
  (statement := /-- Let $\kappa$ be an s-finite kernel from $X$ to $\Omega$ and let
  $T_x(\omega)\in\mathbb N\cup\{\infty\}$ be such that the set
  $\{(x,\omega):T_x(\omega)>H\}$ is measurable in $X\times\Omega$ for every $H$. Then
  $x\mapsto\kappa_x(T_x=\infty)$ is measurable. -/)]
theorem measurable_kernel_eq_top [MeasurableSpace X] (κ : Kernel X Ω) [IsSFiniteKernel κ]
    (T : X → Ω → ℕ∞) (hT : ∀ H : ℕ, MeasurableSet {p : X × Ω | (H : ℕ∞) < T p.1 p.2}) :
    Measurable fun x => κ x {ω | T x ω = ⊤} := by
  have hmeas : MeasurableSet {p : X × Ω | T p.1 p.2 = ⊤} := by
    rw [setOf_eq_top_eq_iInter_natCast_lt]
    exact MeasurableSet.iInter hT
  exact Kernel.measurable_kernel_prodMk_left hmeas

/-! ## Theorem `thm:reach` (a) -/

/-- **Theorem `thm:reach` (a), monotonicity.** `Q_H` decreases in `H`. -/
@[blueprint "thm:reach-a-antitone"
  (statement := /-- $Q_H(\theta;\mu)$ decreases in $H$. -/)]
theorem unsolvedFraction_antitone [MeasurableSpace X] (μ : Measure X) (κ : Kernel X Ω)
    (T : X → Ω → ℕ∞) : Antitone (unsolvedFraction μ κ T) := by
  intro H H' hHH'
  exact lintegral_mono fun x => measure_mono (antitone_setOf_natCast_lt (T x) hHH')

/-- **Theorem `thm:reach` (a), limit.** `Q_H` converges to
`Q_∞ = E_{x∼μ} Pr(T_x = ∞)`. -/
@[blueprint "thm:reach-a"
  (statement := /-- $Q_H(\theta;\mu)$ converges, as $H\to\infty$, to
  $Q_\infty(\theta;\mu)=\mathbb E_{x\sim\mu}\Pr_{\nu_x}(T_x=\infty)$. -/)]
theorem unsolvedFraction_tendsto [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (κ : Kernel X Ω) [IsFiniteKernel κ] (T : X → Ω → ℕ∞)
    (hT : ∀ H : ℕ, MeasurableSet {p : X × Ω | (H : ℕ∞) < T p.1 p.2}) :
    Tendsto (unsolvedFraction μ κ T) atTop (𝓝 (unsolvedLimit μ κ T)) := by
  /-- Step 1: for every input $x$ the events $\{T_x>H\}$ are measurable and decrease to
  $\{T_x=\infty\}$, so $\Pr(T_x>H)\to\Pr(T_x=\infty)$ by continuity from above. -/
  have hpt : ∀ x, Tendsto (fun H : ℕ => κ x {ω | (H : ℕ∞) < T x ω}) atTop
      (𝓝 (κ x {ω | T x ω = ⊤})) := by
    intro x
    rw [setOf_eq_top_eq_iInter_natCast_lt]
    exact tendsto_measure_iInter_atTop
      (fun H => (measurable_prodMk_left (hT H)).nullMeasurableSet)
      (antitone_setOf_natCast_lt (T x)) ⟨0, measure_ne_top _ _⟩
  /-- Step 2: the first term is finite, $Q_0\le\|\kappa\|\,\mu(X)<\infty$. -/
  have h0 : ∫⁻ x, κ x {ω | ((0 : ℕ) : ℕ∞) < T x ω} ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun x => Kernel.measure_le_bound κ x _)
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (Kernel.bound_lt_top κ).ne (measure_ne_top _ _)
  /-- Step 3: monotone convergence for the decreasing sequence of measurable functions
  $x\mapsto\Pr(T_x>H)$. -/
  exact lintegral_tendsto_of_tendsto_of_antitone
    (fun H => (measurable_kernel_natCast_lt κ T hT H).aemeasurable)
    (ae_of_all _ fun x H H' hHH' => measure_mono (antitone_setOf_natCast_lt (T x) hHH')) h0
    (ae_of_all _ hpt)

/-! ## Geometric tails -/

/-- A time with a geometric tail is finite almost surely. -/
@[blueprint "lem:geometric-tail-finite"
  (statement := /-- If a function $T$ with values in $\mathbb N\cup\{\infty\}$ on a measure
  space $(\Omega,\Pr)$ has a geometric tail, then $\Pr(T=\infty)=0$. (No measurability of
  $T$ is needed.) -/)]
theorem measure_eq_top_eq_zero_of_hasGeometricTail {T : Ω → ℕ∞}
    (hT : HasGeometricTail Pr T) : Pr {ω | T ω = ⊤} = 0 := by
  obtain ⟨C, hC, q, hq, htail⟩ := hT
  /-- Step 1: $\Pr(T=\infty)\le\Pr(T>t)\le Cq^t$ for every $t$, and $Cq^t\to0$. -/
  have hlim : Tendsto (fun t : ℕ => C * q ^ t) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (Or.inr hC)
  refine le_antisymm (ge_of_tendsto' hlim fun t => ?_) zero_le
  refine (measure_mono fun ω (hω : T ω = ⊤) => ?_).trans (htail t)
  change (t : ℕ∞) < T ω
  rw [hω]
  exact ENat.natCast_lt_top t

/-! ## The hitting time of a chain -/

/-- The event `{T = ⊤}` is measurable for a chain on a countable state space. -/
@[blueprint "lem:is-markov-chain-measurable-set-hit-time-eq-top"
  (statement := /-- For a Markov chain $(h_t)_{t\ge0}$ on a countable state space $S$ and
  every set $G\subseteq S$, the event $\{T=\infty\}$ is measurable. -/)]
theorem IsMarkovChain.measurableSet_hitTime_eq_top [Countable S]
    (hc : IsMarkovChain Pr h ν P) (G : Set S) : MeasurableSet {ω | hitTime h G ω = ⊤} := by
  rw [setOf_eq_top_eq_iInter_natCast_lt]
  exact MeasurableSet.iInter fun t => hc.measurableSet_lt_hitTime G t

/-- Success is almost sure exactly when `{T = ⊤}` is a null event. -/
@[blueprint "lem:measure-hit-time-lt-top-eq-one-iff"
  (statement := /-- For a Markov chain $(h_t)_{t\ge0}$ on a countable state space $S$ and
  every set $G\subseteq S$, $\Pr_\nu(T<\infty)=1$ if and only if
  $\Pr_\nu(T=\infty)=0$. -/)]
theorem measure_hitTime_lt_top_eq_one_iff [Countable S] (hc : IsMarkovChain Pr h ν P)
    (G : Set S) : Pr {ω | hitTime h G ω < ⊤} = 1 ↔ Pr {ω | hitTime h G ω = ⊤} = 0 := by
  have := hc.isProbabilityMeasure
  have heq : {ω | hitTime h G ω < ⊤} = {ω | hitTime h G ω = ⊤}ᶜ := by
    ext ω
    simp [lt_top_iff_ne_top]
  rw [heq]
  exact prob_compl_eq_one_iff (hc.measurableSet_hitTime_eq_top G)

/-! ## The survival probabilities -/

/-- The survival probability decreases in one step. -/
@[blueprint "lem:survival-succ-le"
  (statement := /-- $u_{t+1}(s)\le u_t(s)$ for all $t$ and all states $s$. -/)]
theorem survival_succ_le (P : S → PMF S) (G : Set S) (t : ℕ) (s : S) :
    survival P G (t + 1) s ≤ survival P G t s := by
  by_cases hs : s ∈ G
  · simp [survival_of_mem hs]
  induction t generalizing s with
  | zero =>
    rw [survival_zero_of_notMem hs]
    exact survival_le_one P G 1 s
  | succ t ih =>
    rw [survival_succ_of_notMem hs, survival_succ_of_notMem hs]
    refine ENNReal.tsum_le_tsum fun s' => ?_
    by_cases hs' : s' ∈ G
    · simp [survival_of_mem hs']
    · exact mul_le_mul_right (ih s' hs') _

/-- The survival probability decreases in time. -/
@[blueprint "lem:survival-antitone"
  (statement := /-- For every state $s$, $u_t(s)$ decreases in $t$. -/)]
theorem survival_antitone (P : S → PMF S) (G : Set S) (s : S) :
    Antitone fun t => survival P G t s :=
  antitone_nat_of_succ_le fun t => survival_succ_le P G t s

/-- Semigroup inequality: on a set `Z` closed under the transitions from states outside `G`,
a uniform bound `c` on the survival probability at time `t₀` gives `u_{a + t₀} ≤ c u_a` on
`Z`. -/
@[blueprint "lem:survival-add-le"
  (statement := /-- Let $Z\subseteq S$ be closed under the transitions from states outside
  $G$ ($s\in Z\setminus G$ and $P(s,s')>0$ imply $s'\in Z$), and let $c\in[0,\infty]$ and
  $t_0$ satisfy $u_{t_0}\le c$ on $Z$. Then $u_{a+t_0}(s)\le c\,u_a(s)$ for all $a$ and all
  $s\in Z$. -/)]
theorem survival_add_le {Z : Set S} (hZ : ∀ s ∈ Z, s ∉ G → ∀ s', P s s' ≠ 0 → s' ∈ Z)
    {c : ℝ≥0∞} {t₀ : ℕ} (ht₀ : ∀ s ∈ Z, survival P G t₀ s ≤ c) (a : ℕ) :
    ∀ s ∈ Z, survival P G (a + t₀) s ≤ c * survival P G a s := by
  induction a with
  | zero =>
    intro s hs
    by_cases hsG : s ∈ G
    · simp [survival_of_mem hsG]
    · simpa [survival_zero_of_notMem hsG] using ht₀ s hs
  | succ a ih =>
    intro s hs
    by_cases hsG : s ∈ G
    · simp [survival_of_mem hsG]
    rw [add_right_comm, survival_succ_of_notMem hsG, survival_succ_of_notMem hsG,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun s' => ?_
    by_cases hss' : P s s' = 0
    · simp [hss']
    · rw [mul_left_comm]
      exact mul_le_mul_right (ih s' (hZ s hs hsG s' hss')) _

/-- Geometric decay: on a set `Z` closed under the transitions from states outside `G`, a
uniform bound `q ^ t₀` on the survival probability at a time `t₀ > 0` gives
`u_t q^{t₀} ≤ q^t` on `Z` for all `t`. -/
@[blueprint "lem:survival-mul-pow-le"
  (statement := /-- Let $Z\subseteq S$ be closed under the transitions from states outside
  $G$ ($s\in Z\setminus G$ and $P(s,s')>0$ imply $s'\in Z$), and let $q\le1$ and
  $t_0\ge1$ satisfy $u_{t_0}\le q^{t_0}$ on $Z$. Then $u_t(s)\,q^{t_0}\le q^t$ for all $t$
  and all $s\in Z$. -/)]
theorem survival_mul_pow_le {Z : Set S} (hZ : ∀ s ∈ Z, s ∉ G → ∀ s', P s s' ≠ 0 → s' ∈ Z)
    {q : ℝ≥0∞} (hq : q ≤ 1) {t₀ : ℕ} (ht₀pos : 0 < t₀)
    (ht₀ : ∀ s ∈ Z, survival P G t₀ s ≤ q ^ t₀) (t : ℕ) :
    ∀ s ∈ Z, survival P G t s * q ^ t₀ ≤ q ^ t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro s hs
    rcases le_or_gt t t₀ with htt₀ | htt₀
    · calc survival P G t s * q ^ t₀ ≤ 1 * q ^ t₀ :=
            mul_le_mul_left (survival_le_one P G t s) _
        _ = q ^ t₀ := one_mul _
        _ ≤ q ^ t := pow_le_pow_of_le_one zero_le hq htt₀
    · obtain ⟨a, rfl⟩ : ∃ a, t = a + t₀ := ⟨t - t₀, by omega⟩
      calc survival P G (a + t₀) s * q ^ t₀
          ≤ q ^ t₀ * survival P G a s * q ^ t₀ :=
            mul_le_mul_left (survival_add_le hZ ht₀ a s hs) _
        _ = q ^ t₀ * (survival P G a s * q ^ t₀) := mul_assoc _ _ _
        _ ≤ q ^ t₀ * q ^ a := mul_le_mul_right (ih a (by omega) s hs) _
        _ = q ^ (a + t₀) := by rw [← pow_add, add_comm]

/-- The states with `inf_t u_t = 0` are closed under the transitions from states outside
`G`. -/
@[blueprint "lem:iinf-survival-eq-zero-of-transition"
  (statement := /-- If $s\notin G$, $\inf_t u_t(s)=0$ and $P(s,s')>0$, then
  $\inf_t u_t(s')=0$. -/)]
theorem iInf_survival_eq_zero_of_transition {s s' : S} (hsG : s ∉ G)
    (hs : ⨅ t, survival P G t s = 0) (hss' : P s s' ≠ 0) :
    ⨅ t, survival P G t s' = 0 := by
  have hle : P s s' * ⨅ t, survival P G t s' ≤ ⨅ t, survival P G t s := by
    refine le_iInf fun t => ?_
    calc P s s' * ⨅ t, survival P G t s'
        ≤ P s s' * survival P G t s' := mul_le_mul_right (iInf_le _ t) _
      _ ≤ ∑' s'', P s s'' * survival P G t s'' :=
          ENNReal.le_tsum (f := fun s'' => P s s'' * survival P G t s'') s'
      _ = survival P G (t + 1) s := (survival_succ_of_notMem hsG t).symm
      _ ≤ survival P G t s := survival_succ_le P G t s
  rw [hs, nonpos_iff_eq_zero, mul_eq_zero] at hle
  exact hle.resolve_left hss'

/-- On a set `Z` with finitely many states outside `G`, the survival probabilities are
uniformly small at some positive time on the states with `inf_t u_t = 0`. -/
@[blueprint "lem:exists-survival-le"
  (statement := /-- Let $Z\subseteq S$ be such that $Z\setminus G$ is finite (for example
  $Z=S$ with $S$ finite), and let $c>0$. Then there is $t_0\ge1$ such that
  $u_{t_0}(s)\le c$ for every state $s\in Z$ with $\inf_t u_t(s)=0$. -/)]
theorem exists_survival_le (P : S → PMF S) (G : Set S) {Z : Set S} (hZ : (Z \ G).Finite)
    {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ t₀, 0 < t₀ ∧ ∀ s ∈ Z, ⨅ t, survival P G t s = 0 → survival P G t₀ s ≤ c := by
  have hex : ∀ s, ∃ t, ⨅ t, survival P G t s = 0 → survival P G t s < c := by
    intro s
    by_cases hs : ⨅ t, survival P G t s = 0
    · obtain ⟨t, ht⟩ := iInf_lt_iff.mp (hs ▸ hc)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun hs' => absurd hs' hs⟩
  choose τ hτ using hex
  obtain ⟨N, hN⟩ := (hZ.image τ).bddAbove
  refine ⟨N + 1, Nat.succ_pos N, fun s hsZ hs => ?_⟩
  by_cases hsG : s ∈ G
  · rw [survival_of_mem hsG]
    exact zero_le
  · exact (survival_antitone P G s
      ((hN (Set.mem_image_of_mem τ ⟨hsZ, hsG⟩)).trans (Nat.le_succ N))).trans (hτ s hs).le

/-- If success is almost sure, then `inf_t u_t = 0` on the support of the initial law. -/
@[blueprint "lem:iinf-survival-eq-zero-of-measure-eq-zero"
  (statement := /-- For a Markov chain on a countable state space $S$ with initial law
  $\nu$, if $\Pr_\nu(T=\infty)=0$, then $\inf_t u_t(s)=0$ for every state $s$ with
  $\nu(s)>0$. -/)]
theorem iInf_survival_eq_zero_of_measure_eq_zero [Countable S] (hc : IsMarkovChain Pr h ν P)
    (h0 : Pr {ω | hitTime h G ω = ⊤} = 0) {s : S} (hs : ν s ≠ 0) :
    ⨅ t, survival P G t s = 0 := by
  have := hc.isProbabilityMeasure
  have hle : ν s * ⨅ t, survival P G t s ≤ ⨅ t : ℕ, Pr {ω | (t : ℕ∞) < hitTime h G ω} := by
    refine le_iInf fun t => ?_
    calc ν s * ⨅ t, survival P G t s
        ≤ ν s * survival P G t s := mul_le_mul_right (iInf_le _ t) _
      _ ≤ ∑' s, ν s * survival P G t s :=
          ENNReal.le_tsum (f := fun s => ν s * survival P G t s) s
      _ = Pr {ω | (t : ℕ∞) < hitTime h G ω} := (measure_hitTime_gt hc G t).symm
  rw [← (antitone_setOf_natCast_lt (hitTime h G)).measure_iInter
    (fun t => (hc.measurableSet_lt_hitTime G t).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩, ← setOf_eq_top_eq_iInter_natCast_lt, h0, nonpos_iff_eq_zero,
    mul_eq_zero] at hle
  exact hle.resolve_left hs

/-! ## Theorem `thm:reach` (b) -/

/-- **`thm:reach` (b) on a countable state space.** The success time has a geometric tail
if and only if a potential exists. -/
@[blueprint "thm:reach-b-countable"
  (statement := /-- On a countable state space the success time has a geometric tail if and
  only if a potential exists. (Finiteness of the state space is used only for the
  implication from almost sure success to a geometric tail, and $G$ need not be
  absorbing.) -/)]
theorem hasGeometricTail_iff_hasPotential [Countable S] (hc : IsMarkovChain Pr h ν P) :
    HasGeometricTail Pr (hitTime h G) ↔ HasPotential P G ν := by
  constructor
  · /-- Step 1, a geometric tail gives a potential: by
    Proposition~\ref{prop:potential-b}, with any $1<r<q^{-1}$. -/
    rintro ⟨C, hC, q, hq, htail⟩
    obtain ⟨r, hr1, hrq⟩ := exists_between (ENNReal.one_lt_inv.mpr hq)
    have hr' : r ≠ ∞ := (hrq.trans_le le_top).ne
    have hrq' : r * q < 1 := by
      rw [← one_div] at hrq
      exact (ENNReal.lt_div_iff_mul_lt (Or.inr hr')
        (Or.inl (hq.trans ENNReal.one_lt_top).ne)).mp hrq
    exact ⟨r⁻¹, ENNReal.inv_lt_one.mpr hr1, expMoment P G r,
      expMoment_isPotential hc hC hr1 hr' hrq' htail⟩
  · /-- Step 2, a potential gives a geometric tail: by
    Proposition~\ref{prop:potential-a}, with $C=\nu V$ and $q=\rho$. -/
    rintro ⟨ρ, hρ, V, hV⟩
    exact ⟨∑' s, ν s * V s, hV.integrable, ρ, hρ, fun t =>
      (tail_le_of_potential hc hV t).trans_eq (mul_comm _ _)⟩

/-- **`thm:reach` (b) on a countable state space.** A geometric tail of the success time
implies almost sure success. -/
@[blueprint "thm:reach-b-countable-tail"
  (statement := /-- On a countable state space, if the success time has a geometric tail,
  then $\Pr_\nu(T<\infty)=1$. -/)]
theorem measure_hitTime_lt_top_eq_one_of_hasGeometricTail [Countable S]
    (hc : IsMarkovChain Pr h ν P) (hT : HasGeometricTail Pr (hitTime h G)) :
    Pr {ω | hitTime h G ω < ⊤} = 1 :=
  (measure_hitTime_lt_top_eq_one_iff hc G).mpr (measure_eq_top_eq_zero_of_hasGeometricTail hT)

/-- **`thm:reach` (b) on a countable state space.** If a potential exists, success is almost
sure. -/
@[blueprint "thm:reach-b-countable-potential"
  (statement := /-- On a countable state space, if a potential exists, then
  $\Pr_\nu(T<\infty)=1$. -/)]
theorem measure_hitTime_lt_top_eq_one_of_hasPotential [Countable S]
    (hc : IsMarkovChain Pr h ν P) (hV : HasPotential P G ν) :
    Pr {ω | hitTime h G ω < ⊤} = 1 :=
  measure_hitTime_lt_top_eq_one_of_hasGeometricTail hc
    ((hasGeometricTail_iff_hasPotential hc).mpr hV)

/-- **`thm:reach` (b) on a countable state space.** An input that stays unsolved with
positive probability has no potential. -/
@[blueprint "thm:reach-b-countable-no-potential"
  (statement := /-- On a countable state space, if $\Pr_\nu(T=\infty)>0$, then there is no
  potential. (The converse needs the finiteness assumption of
  Theorem~\ref{thm:reach-b-visits}.) -/)]
theorem not_hasPotential_of_measure_pos [Countable S] (hc : IsMarkovChain Pr h ν P)
    (hpos : 0 < Pr {ω | hitTime h G ω = ⊤}) : ¬ HasPotential P G ν := fun hV =>
  hpos.ne' ((measure_hitTime_lt_top_eq_one_iff hc G).mp
    (measure_hitTime_lt_top_eq_one_of_hasPotential hc hV))

/-- **Theorem `thm:reach` (b), finitely many visited states.** On a countable state space on
which the chain visits only finitely many states outside the success set (there is a set
`Z` that contains the support of `ν`, is closed under the transitions from states outside
`G`, and has finitely many states outside `G`), the following are equivalent: (i) the
success time is finite almost surely; (ii) it has a geometric tail; (iii) a potential
exists. -/
@[blueprint "thm:reach-b-visits"
  (statement := /-- Let $S$ be countable and let $Z\subseteq S$ contain the support of
  $\nu$, be closed under the transitions from states outside $G$ ($s\in Z\setminus G$ and
  $P(s,s')>0$ imply $s'\in Z$) and be such that $Z\setminus G$ is finite: the chain visits
  only finitely many states outside the success set. The following are equivalent:
  (i) $\Pr_\nu(T<\infty)=1$; (ii) $T$ has a geometric tail; (iii) a potential exists. -/)]
theorem reach_tfae_of_finite_visits [Countable S] (hc : IsMarkovChain Pr h ν P) {Z : Set S}
    (hν : ∀ s, ν s ≠ 0 → s ∈ Z) (hZ : ∀ s ∈ Z, s ∉ G → ∀ s', P s s' ≠ 0 → s' ∈ Z)
    (hfin : (Z \ G).Finite) :
    List.TFAE [Pr {ω | hitTime h G ω < ⊤} = 1, HasGeometricTail Pr (hitTime h G),
      HasPotential P G ν] := by
  /-- Step 1, (ii) $\Leftrightarrow$ (iii): this is Theorem~\ref{thm:reach-b-countable}
  (Proposition~\ref{prop:potential-a} and Proposition~\ref{prop:potential-b}). -/
  tfae_have 2 ↔ 3 := hasGeometricTail_iff_hasPotential hc
  /-- Step 2, (ii) $\Rightarrow$ (i): $\Pr(T=\infty)\le\Pr(T>t)\le Cq^t\to0$. -/
  tfae_have 2 → 1 := measure_hitTime_lt_top_eq_one_of_hasGeometricTail hc
  /-- Step 3, (i) $\Rightarrow$ (ii): the only place where the finiteness of
  $Z\setminus G$ is used. -/
  tfae_have 1 → 2 := by
    intro h1
    rw [measure_hitTime_lt_top_eq_one_iff hc] at h1
    /-- Step 3a: let $u_t(s)=\Pr_s(T>t)$ and $Z_0=\{s\in Z:\inf_tu_t(s)=0\}$. The set $Z_0$
    contains the support of $\nu$, because
    $\nu(s)\inf_tu_t(s)\le\inf_t\Pr(T>t)=\Pr(T=\infty)=0$, and it is closed under the
    transitions from states outside $G$, because $P(s,s')\,u_t(s')\le u_{t+1}(s)$ for
    $s\notin G$. -/
    have hν' : ∀ s, ν s ≠ 0 → s ∈ Z ∩ {s | ⨅ t, survival P G t s = 0} := fun s hs =>
      ⟨hν s hs, iInf_survival_eq_zero_of_measure_eq_zero hc h1 hs⟩
    have hZ' : ∀ s ∈ Z ∩ {s | ⨅ t, survival P G t s = 0}, s ∉ G → ∀ s', P s s' ≠ 0 →
        s' ∈ Z ∩ {s | ⨅ t, survival P G t s = 0} := fun s hs hsG s' hss' =>
      ⟨hZ s hs.1 hsG s' hss', iInf_survival_eq_zero_of_transition hsG hs.2 hss'⟩
    /-- Step 3b: since $Z\setminus G$ is finite, $u_t$ decreases in $t$ and $u_t=0$ on
    $G$, there is $t_0\ge1$ with $u_{t_0}\le\frac12$ on $Z_0$. -/
    obtain ⟨t₀, ht₀pos, ht₀⟩ := exists_survival_le P G hfin (c := 2⁻¹) (by simp)
    /-- Step 3c: let $q=2^{-1/t_0}<1$, so that $q^{t_0}=\frac12$. The semigroup inequality
    $u_{a+t_0}\le\frac12u_a$ on $Z_0$ gives $\frac12u_t\le q^t$ on $Z_0$ for all $t$. -/
    obtain ⟨q, hq1, hqt₀⟩ : ∃ q : ℝ≥0∞, q < 1 ∧ q ^ t₀ = 2⁻¹ := by
      refine ⟨(2⁻¹ : ℝ≥0∞) ^ ((t₀ : ℝ)⁻¹), ENNReal.rpow_lt_one (by simp) (by positivity), ?_⟩
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by positivity),
        ENNReal.rpow_one]
    have hdecay : ∀ t, ∀ s ∈ Z ∩ {s | ⨅ t, survival P G t s = 0},
        survival P G t s * 2⁻¹ ≤ q ^ t :=
      fun t s hs => hqt₀ ▸ survival_mul_pow_le (G := G) hZ' hq1.le ht₀pos
        (fun s hs => (ht₀ s hs.1 hs.2).trans_eq hqt₀.symm) t s hs
    /-- Step 3d: sum over the initial state:
    $\Pr(T>t)=\sum_s\nu(s)u_t(s)\le2\,q^t$. -/
    refine ⟨2, by simp, q, hq1, fun t => ?_⟩
    have hsum : Pr {ω | (t : ℕ∞) < hitTime h G ω} * 2⁻¹ ≤ q ^ t := by
      rw [measure_hitTime_gt hc G t, ← ENNReal.tsum_mul_right]
      calc ∑' s, ν s * survival P G t s * 2⁻¹
          ≤ ∑' s, ν s * q ^ t := by
            refine ENNReal.tsum_le_tsum fun s => ?_
            by_cases hs : ν s = 0
            · simp [hs]
            · rw [mul_assoc]
              exact mul_le_mul_right (hdecay t s (hν' s hs)) _
        _ = q ^ t := by rw [ENNReal.tsum_mul_right, ν.tsum_coe, one_mul]
    calc Pr {ω | (t : ℕ∞) < hitTime h G ω}
        = Pr {ω | (t : ℕ∞) < hitTime h G ω} * 2⁻¹ * 2 := by
          rw [mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
      _ ≤ q ^ t * 2 := mul_le_mul_left hsum _
      _ = 2 * q ^ t := mul_comm _ _
  tfae_finish

/-- **Theorem `thm:reach` (b).** On a finite state space the following are equivalent:
(i) the success time is finite almost surely; (ii) it has a geometric tail; (iii) a
potential exists. -/
@[blueprint "thm:reach-b"
  (statement := /-- Assume that $S_x$ is finite. The following are equivalent:
  (i) $\Pr_{\nu_x}(T_x<\infty)=1$; (ii) $T_x$ has a geometric tail; (iii) a potential for
  $x$ exists. -/)]
theorem reach_tfae [Finite S] (hc : IsMarkovChain Pr h ν P) :
    List.TFAE [Pr {ω | hitTime h G ω < ⊤} = 1, HasGeometricTail Pr (hitTime h G),
      HasPotential P G ν] := by
  /-- Step 1: apply Theorem~\ref{thm:reach-b-visits} with $Z=S$, which is finite. The
  equivalence of (ii) and (iii) is Theorem~\ref{thm:reach-b-countable} and does not use the
  finiteness; (ii) implies (i) because $\Pr(T=\infty)\le Cq^t\to0$; the finiteness is used
  for (i) $\Rightarrow$ (ii) only. -/
  exact reach_tfae_of_finite_visits hc (Z := Set.univ) (fun s _ => Set.mem_univ s)
    (fun _ _ _ s' _ => Set.mem_univ s') (Set.toFinite _)

/-- An input has no potential exactly when it stays unsolved with positive probability, on a
countable state space on which the chain visits only finitely many states outside the
success set. -/
@[blueprint "thm:reach-b-no-potential-visits"
  (statement := /-- Let $S$ be countable and let $Z\subseteq S$ contain the support of
  $\nu$, be closed under the transitions from states outside $G$ and be such that
  $Z\setminus G$ is finite. Then there is no potential if and only if
  $\Pr_\nu(T=\infty)>0$. -/)]
theorem not_hasPotential_iff_of_finite_visits [Countable S] (hc : IsMarkovChain Pr h ν P)
    {Z : Set S} (hν : ∀ s, ν s ≠ 0 → s ∈ Z)
    (hZ : ∀ s ∈ Z, s ∉ G → ∀ s', P s s' ≠ 0 → s' ∈ Z) (hfin : (Z \ G).Finite) :
    ¬ HasPotential P G ν ↔ 0 < Pr {ω | hitTime h G ω = ⊤} := by
  /-- Step 1: by Theorem~\ref{thm:reach-b-visits}, a potential exists if and only if
  $\Pr(T<\infty)=1$, that is, $\Pr(T=\infty)=0$. -/
  have h13 : Pr {ω | hitTime h G ω < ⊤} = 1 ↔ HasPotential P G ν :=
    (reach_tfae_of_finite_visits hc hν hZ hfin).out 1 3
  rw [← h13, measure_hitTime_lt_top_eq_one_iff hc, pos_iff_ne_zero]

/-- An input has no potential exactly when it stays unsolved with positive probability. -/
@[blueprint "thm:reach-b-no-potential"
  (statement := /-- On a finite state space, an input has no potential if and only if
  $\Pr_{\nu_x}(T_x=\infty)>0$. -/)]
theorem not_hasPotential_iff [Finite S] (hc : IsMarkovChain Pr h ν P) :
    ¬ HasPotential P G ν ↔ 0 < Pr {ω | hitTime h G ω = ⊤} := by
  /-- Step 1: by Theorem~\ref{thm:reach-b}, a potential exists if and only if
  $\Pr(T<\infty)=1$, that is, $\Pr(T=\infty)=0$. -/
  have h13 : Pr {ω | hitTime h G ω < ⊤} = 1 ↔ HasPotential P G ν :=
    (reach_tfae hc).out 1 3
  rw [← h13, measure_hitTime_lt_top_eq_one_iff hc, pos_iff_ne_zero]

/-- **Theorem `thm:reach` (b), consequence, finitely many visited states.** On a countable
state space on which, for every input, the chain visits only finitely many states outside
the success set, the mass of the inputs without a potential equals the mass of the inputs
that stay unsolved with positive probability. The state space is common to all inputs; the
finite sets `Z x \ G x` may depend on the input and need not be bounded. -/
@[blueprint "thm:reach-b-mass-visits"
  (statement := /-- Let $S$ be countable and, for every input $x$, let $Z_x\subseteq S$
  contain the support of $\nu_x$, be closed under the transitions of $P_x$ from states
  outside $G_x$ and be such that $Z_x\setminus G_x$ is finite (the sets $Z_x$ may depend on
  $x$ and need not be bounded). Then
  $\mu\{x:\text{no potential}\}=\mu\{x:\Pr_{\nu_x}(T_x=\infty)>0\}$. -/)]
theorem measure_no_potential_eq_of_finite_visits [Countable S] [MeasurableSpace X]
    (μ : Measure X) (κ : Kernel X Ω) (h : X → ℕ → Ω → S) (ν : X → PMF S) (P : X → S → PMF S)
    (G : X → Set S) (hc : ∀ x, IsMarkovChain (κ x) (h x) (ν x) (P x)) (Z : X → Set S)
    (hν : ∀ x s, ν x s ≠ 0 → s ∈ Z x)
    (hZ : ∀ x, ∀ s ∈ Z x, s ∉ G x → ∀ s', P x s s' ≠ 0 → s' ∈ Z x)
    (hfin : ∀ x, (Z x \ G x).Finite) :
    μ {x | ¬ HasPotential (P x) (G x) (ν x)}
      = μ {x | 0 < κ x {ω | hitTime (h x) (G x) ω = ⊤}} :=
  congrArg μ (Set.ext fun x =>
    not_hasPotential_iff_of_finite_visits (hc x) (hν x) (hZ x) (hfin x))

/-- **Theorem `thm:reach` (b), consequence.** The mass of the inputs without a potential
equals the mass of the inputs that stay unsolved with positive probability. -/
@[blueprint "thm:reach-b-mass"
  (statement := /-- Consequently
  $\mu\{x:\text{no potential}\}=\mu\{x:\Pr_{\nu_x}(T_x=\infty)>0\}$. -/)]
theorem measure_no_potential_eq [Finite S] [MeasurableSpace X] (μ : Measure X)
    (κ : Kernel X Ω) (h : X → ℕ → Ω → S) (ν : X → PMF S) (P : X → S → PMF S) (G : X → Set S)
    (hc : ∀ x, IsMarkovChain (κ x) (h x) (ν x) (P x)) :
    μ {x | ¬ HasPotential (P x) (G x) (ν x)}
      = μ {x | 0 < κ x {ω | hitTime (h x) (G x) ω = ⊤}} :=
  congrArg μ (Set.ext fun x => not_hasPotential_iff (hc x))

/-- **Theorem `thm:reach` (b), consequence.** The plateau `Q_∞` is at most the mass of the
inputs that stay unsolved with positive probability. No measurability of the success time is
needed. -/
@[blueprint "thm:reach-b-le"
  (statement := /-- $\mu\{x:\Pr_{\nu_x}(T_x=\infty)>0\}\ge Q_\infty$. (This holds for every
  family of times $T_x$ with values in $\mathbb N\cup\{\infty\}$, without any measurability
  assumption.) -/)]
theorem unsolvedLimit_le_measure_pos [MeasurableSpace X] (μ : Measure X) (κ : Kernel X Ω)
    [IsMarkovKernel κ] (T : X → Ω → ℕ∞) :
    unsolvedLimit μ κ T ≤ μ {x | 0 < κ x {ω | T x ω = ⊤}} := by
  /-- Step 1: $\Pr(T_x=\infty)\le\mathbf 1\{\Pr(T_x=\infty)>0\}$ for every $x$. -/
  have hle : ∀ x, κ x {ω | T x ω = ⊤}
      ≤ Set.indicator {x | 0 < κ x {ω | T x ω = ⊤}} 1 x := by
    intro x
    by_cases hx : 0 < κ x {ω | T x ω = ⊤}
    · rw [Set.indicator_of_mem (by exact hx)]
      exact prob_le_one
    · rw [Set.indicator_of_notMem (by exact hx)]
      exact not_lt.mp hx
  /-- Step 2: integrate; the integral of the indicator of a set is at most the measure of
  the set (with equality when the set is measurable). -/
  calc unsolvedLimit μ κ T
      ≤ ∫⁻ x, Set.indicator {x | 0 < κ x {ω | T x ω = ⊤}} 1 x ∂μ := lintegral_mono hle
    _ ≤ μ {x | 0 < κ x {ω | T x ω = ⊤}} := lintegral_indicator_one_le _

/-- **Theorem `thm:reach` (b), consequence.** Equality holds if success does not depend on
the initial state: `Pr(T_x = ∞) ∈ {0, 1}` for almost every `x`. -/
@[blueprint "thm:reach-b-eq"
  (statement := /-- Equality holds if success does not depend on the initial state, that
  is, if $\Pr_{\nu_x}(T_x=\infty)\in\{0,1\}$ for $\mu$-almost every $x$. -/)]
theorem unsolvedLimit_eq_measure_pos [MeasurableSpace X] (μ : Measure X) (κ : Kernel X Ω)
    [IsSFiniteKernel κ] (T : X → Ω → ℕ∞)
    (hT : ∀ H : ℕ, MeasurableSet {p : X × Ω | (H : ℕ∞) < T p.1 p.2})
    (h01 : ∀ᵐ x ∂μ, κ x {ω | T x ω = ⊤} = 0 ∨ κ x {ω | T x ω = ⊤} = 1) :
    unsolvedLimit μ κ T = μ {x | 0 < κ x {ω | T x ω = ⊤}} := by
  /-- Step 1: $\Pr(T_x=\infty)=\mathbf 1\{\Pr(T_x=\infty)>0\}$ for almost every $x$. -/
  have heq : (fun x => κ x {ω | T x ω = ⊤})
      =ᵐ[μ] Set.indicator {x | 0 < κ x {ω | T x ω = ⊤}} 1 := by
    filter_upwards [h01] with x hx
    rcases hx with hx | hx
    · rw [Set.indicator_of_notMem (by simp [hx]), hx]
    · rw [Set.indicator_of_mem (by simp [hx]), hx]
      rfl
  /-- Step 2: integrate; the set $\{x:\Pr(T_x=\infty)>0\}$ is measurable. -/
  have hmeas : MeasurableSet {x | 0 < κ x {ω | T x ω = ⊤}} :=
    measurableSet_lt measurable_const (measurable_kernel_eq_top κ T hT)
  calc unsolvedLimit μ κ T
      = ∫⁻ x, Set.indicator {x | 0 < κ x {ω | T x ω = ⊤}} 1 x ∂μ := lintegral_congr_ae heq
    _ = μ {x | 0 < κ x {ω | T x ω = ⊤}} := lintegral_indicator_one hmeas

/-- **Theorem `thm:reach` (b), consequence on a countable state space.** The plateau `Q_∞`
is at most the mass of the inputs without a potential. Neither finiteness of the state space
nor absorption nor any measurability beyond the chains themselves is needed. -/
@[blueprint "thm:reach-b-plateau-countable"
  (statement := /-- On a countable state space,
  $Q_\infty\le\mu\{x:\Pr_{\nu_x}(T_x=\infty)>0\}\le\mu\{x:\text{no potential}\}$: the
  plateau is at most the mass of the inputs without a potential. (No finiteness is needed
  for this inequality, and $G_x$ need not be absorbing.) -/)]
theorem unsolvedLimit_le_measure_no_potential [Countable S] [MeasurableSpace X]
    (μ : Measure X) (κ : Kernel X Ω) (h : X → ℕ → Ω → S) (ν : X → PMF S) (P : X → S → PMF S)
    (G : X → Set S) (hc : ∀ x, IsMarkovChain (κ x) (h x) (ν x) (P x)) :
    unsolvedLimit μ κ (fun x => hitTime (h x) (G x))
      ≤ μ {x | ¬ HasPotential (P x) (G x) (ν x)} := by
  /-- Step 1: every $\kappa_x$ is a probability measure, because it carries a Markov
  chain. -/
  have : IsMarkovKernel κ := ⟨fun x => (hc x).isProbabilityMeasure⟩
  /-- Step 2: $Q_\infty\le\mu\{x:\Pr(T_x=\infty)>0\}$ by Theorem~\ref{thm:reach-b-le}, and an
  input with $\Pr(T_x=\infty)>0$ has no potential by
  Theorem~\ref{thm:reach-b-countable-no-potential}. -/
  calc unsolvedLimit μ κ (fun x => hitTime (h x) (G x))
      ≤ μ {x | 0 < κ x {ω | hitTime (h x) (G x) ω = ⊤}} :=
        unsolvedLimit_le_measure_pos μ κ _
    _ ≤ μ {x | ¬ HasPotential (P x) (G x) (ν x)} :=
        measure_mono fun x hx => not_hasPotential_of_measure_pos (hc x) hx

end LoopTransformer
