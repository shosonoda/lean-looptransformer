import LoopTransformer.Local.Defs
import LoopTransformer.ToMathlib.IIDCover

/-!
# Coverage of types (Theorem `thm:types`)

(a) the gap between a learned rule and the reference is bounded by the probability of
visiting a type on which they disagree; (b) types that an easy input visits with
probability at least `p` are covered by `n` samples with probability at least
`1 - (L̄ / p) e^{-pn}`; (c) transfer to a hard distribution, for every number of loops;
(d) a type that easy inputs never visit cannot be learned.

Each part has a more general form from which the statement of the paper is derived:
the gap is two-sided (`unsolved_ref_le_add_visits`); with probability at least
`1 - |Σ_p| e^{-pn}` every type of `Σ_p` is observed (`coverage_observed`); the transfer
bound holds for any set of covered types (`unsolved_le_add_visits_compl`); and in (d) the
rule `f'` may differ from the reference on any set of types that easy inputs almost surely
do not visit, for any output computed from the rule (`uncovered_lower_bound_add`).
-/

namespace LoopTransformer

open MeasureTheory
open scoped ENNReal

namespace LocalModel

variable {X I A Sig : Type*} (M : LocalModel X I A Sig)

/-! ## Frozen runs and the success time -/

/-- One loop of the untied run from a successful state: the state is frozen. -/
@[blueprint "lem:run-untied-succ-of-success"
  (statement := /-- Let $\bar s_t$ be the trajectory of untied rules $(f_t)_t$ on $x$. If
  the check succeeds on $\bar s_t$, then $\bar s_{t+1}=\bar s_t$. -/)]
theorem runUntied_succ_of_success {f : ℕ → Sig → A} {x : X} {t : ℕ}
    (h : M.Success x (M.runUntied f x t)) : M.runUntied f x (t + 1) = M.runUntied f x t := by
  rw [runUntied, ite_eq_left h]

/-- One loop of the untied run from an unsuccessful state: the rule `f t` is applied. -/
@[blueprint "lem:run-untied-succ-of-not-success"
  (statement := /-- Let $\bar s_t$ be the trajectory of untied rules $(f_t)_t$ on $x$. If
  the check fails on $\bar s_t$, then $\bar s_{t+1}=F_{f_t}(x,\bar s_t)$. -/)]
theorem runUntied_succ_of_not_success {f : ℕ → Sig → A} {x : X} {t : ℕ}
    (h : ¬ M.Success x (M.runUntied f x t)) :
    M.runUntied f x (t + 1) = M.update (f t) x (M.runUntied f x t) := by
  rw [runUntied, ite_eq_right h]

/-- Success persists along the untied run. -/
@[blueprint "lem:success-run-untied-of-le"
  (statement := /-- Let $\bar s_t$ be the trajectory of untied rules $(f_t)_t$ on $x$. If
  the check succeeds on $\bar s_t$ and $t\le t'$, then it succeeds on $\bar s_{t'}$. -/)]
theorem success_runUntied_of_le {f : ℕ → Sig → A} {x : X} {t t' : ℕ}
    (h : M.Success x (M.runUntied f x t)) (htt' : t ≤ t') :
    M.Success x (M.runUntied f x t') := by
  induction t', htt' using Nat.le_induction with
  | base => exact h
  | succ k _ ih => rw [M.runUntied_succ_of_success ih]; exact ih

/-- A successful state of the untied run is frozen at all later times. -/
@[blueprint "lem:run-untied-eq-of-success"
  (statement := /-- Let $\bar s_t$ be the trajectory of untied rules $(f_t)_t$ on $x$. If
  the check succeeds on $\bar s_t$ and $t\le t'$, then $\bar s_{t'}=\bar s_t$. -/)]
theorem runUntied_eq_of_success {f : ℕ → Sig → A} {x : X} {t t' : ℕ}
    (h : M.Success x (M.runUntied f x t)) (htt' : t ≤ t') :
    M.runUntied f x t' = M.runUntied f x t := by
  induction t', htt' using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [M.runUntied_succ_of_success (M.success_runUntied_of_le h hk), ih]

/-- Time `t` is before the success time of the untied run iff the check fails at time `t`. -/
@[blueprint "lem:lt-succ-time-untied-iff"
  (statement := /-- Let $\bar s_t$ be the trajectory of untied rules $(f_t)_t$ on $x$ and
  $T_x$ its success time. Then $t<T_x$ if and only if the check fails on $\bar s_t$. -/)]
theorem lt_succTimeUntied_iff {f : ℕ → Sig → A} {x : X} {t : ℕ} :
    (t : ℕ∞) < M.succTimeUntied f x ↔ ¬ M.Success x (M.runUntied f x t) := by
  constructor
  · intro hlt hs
    exact absurd (iInf₂_le t hs) (not_le.mpr hlt)
  · intro hs
    have h1 : ((t + 1 : ℕ) : ℕ∞) ≤ M.succTimeUntied f x := by
      refine le_iInf₂ fun t' ht' => ?_
      have htt' : t < t' := by
        by_contra hle
        exact hs (M.success_runUntied_of_le ht' (not_lt.mp hle))
      exact_mod_cast htt'
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self t) h1

/-- The success time of the untied run is at most `t` iff the check succeeds at time `t`. -/
@[blueprint "lem:succ-time-untied-le-iff"
  (statement := /-- Let $\bar s_t$ be the trajectory of untied rules $(f_t)_t$ on $x$ and
  $T_x$ its success time. Then $T_x\le t$ if and only if the check succeeds on
  $\bar s_t$. -/)]
theorem succTimeUntied_le_iff {f : ℕ → Sig → A} {x : X} {t : ℕ} :
    M.succTimeUntied f x ≤ t ↔ M.Success x (M.runUntied f x t) := by
  rw [← not_lt, M.lt_succTimeUntied_iff, not_not]

/-- One loop of the tied run from a successful state: the state is frozen. -/
@[blueprint "lem:run-succ-of-success"
  (statement := /-- Let $\bar s_t$ be the trajectory of a rule $f$ on $x$. If the check
  succeeds on $\bar s_t$, then $\bar s_{t+1}=\bar s_t$. -/)]
theorem run_succ_of_success {f : Sig → A} {x : X} {t : ℕ} (h : M.Success x (M.run f x t)) :
    M.run f x (t + 1) = M.run f x t :=
  M.runUntied_succ_of_success h

/-- One loop of the tied run from an unsuccessful state: the rule `f` is applied. -/
@[blueprint "lem:run-succ-of-not-success"
  (statement := /-- Let $\bar s_t$ be the trajectory of a rule $f$ on $x$. If the check
  fails on $\bar s_t$, then $\bar s_{t+1}=F_f(x,\bar s_t)$. -/)]
theorem run_succ_of_not_success {f : Sig → A} {x : X} {t : ℕ}
    (h : ¬ M.Success x (M.run f x t)) : M.run f x (t + 1) = M.update f x (M.run f x t) :=
  M.runUntied_succ_of_not_success h

/-- Success persists along the tied run. -/
@[blueprint "lem:success-run-of-le"
  (statement := /-- Let $\bar s_t$ be the trajectory of a rule $f$ on $x$. If the check
  succeeds on $\bar s_t$ and $t\le t'$, then it succeeds on $\bar s_{t'}$. -/)]
theorem success_run_of_le {f : Sig → A} {x : X} {t t' : ℕ} (h : M.Success x (M.run f x t))
    (htt' : t ≤ t') : M.Success x (M.run f x t') :=
  M.success_runUntied_of_le h htt'

/-- A successful state of the tied run is frozen at all later times. -/
@[blueprint "lem:run-eq-of-success"
  (statement := /-- Let $\bar s_t$ be the trajectory of a rule $f$ on $x$. If the check
  succeeds on $\bar s_t$ and $t\le t'$, then $\bar s_{t'}=\bar s_t$. -/)]
theorem run_eq_of_success {f : Sig → A} {x : X} {t t' : ℕ} (h : M.Success x (M.run f x t))
    (htt' : t ≤ t') : M.run f x t' = M.run f x t :=
  M.runUntied_eq_of_success h htt'

/-- Time `t` is before the success time of the tied run iff the check fails at time `t`. -/
@[blueprint "lem:lt-succ-time-iff"
  (statement := /-- Let $\bar s_t$ be the trajectory of a rule $f$ on $x$ and $T_x$ its
  success time. Then $t<T_x$ if and only if the check fails on $\bar s_t$. -/)]
theorem lt_succTime_iff {f : Sig → A} {x : X} {t : ℕ} :
    (t : ℕ∞) < M.succTime f x ↔ ¬ M.Success x (M.run f x t) :=
  M.lt_succTimeUntied_iff

/-- The success time of the tied run is at most `t` iff the check succeeds at time `t`. -/
@[blueprint "lem:succ-time-le-iff"
  (statement := /-- Let $\bar s_t$ be the trajectory of a rule $f$ on $x$ and $T_x$ its
  success time. Then $T_x\le t$ if and only if the check succeeds on $\bar s_t$. -/)]
theorem succTime_le_iff {f : Sig → A} {x : X} {t : ℕ} :
    M.succTime f x ≤ t ↔ M.Success x (M.run f x t) :=
  M.succTimeUntied_le_iff

/-- `Visits` is monotone in the set of types. -/
@[blueprint "lem:visits-mono"
  (statement := /-- If $x$ visits $\Sigma'$ by time $H$ and $\Sigma'\subseteq\Sigma''$,
  then $x$ visits $\Sigma''$ by time $H$. -/)]
theorem Visits.mono {M : LocalModel X I A Sig} {fstar : Sig → A} {x : X} {H : ℕ}
    {S T : Set Sig} (h : M.Visits fstar x H S) (hST : S ⊆ T) : M.Visits fstar x H T := by
  obtain ⟨t, σ, hσ, hv⟩ := h
  exact ⟨t, σ, hST hσ, hv⟩

/-- Visiting the singleton `{σ}` means showing the type `σ` at some time. -/
@[blueprint "lem:visits-singleton-iff"
  (statement := /-- The input $x$ visits $\{\sigma\}$ by time $H$ if and only if $x$ shows
  the type $\sigma$ at some time $t$ (by time $H$). -/)]
theorem visits_singleton_iff {fstar : Sig → A} {x : X} {H : ℕ} {σ : Sig} :
    M.Visits fstar x H {σ} ↔ ∃ t, M.VisitsAt fstar x H t σ := by
  simp [Visits]

/-! ## (a) Gap -/

/-- Coupling, untied form: if the rule `fhat t` agrees with `fstar` on every type that `x`
shows at time `t` (before success and before `H`), the untied trajectory of `fhat` is the
reference trajectory up to time `H`. -/
@[blueprint "lem:run-untied-eq-run-of-agree"
  (statement := /-- Let $\hat s_t$ be the trajectory of untied rules $(\hat f_t)_t$ on $x$.
  If $\hat f_t(\sigma)=f^*(\sigma)$ whenever $x$ shows the type $\sigma$ at time $t$ (by
  time $H$), then $\hat s_t=\bar s^*_t$ for all $t\le H$. -/)]
theorem runUntied_eq_run_of_agree (fstar : Sig → A) (fhat : ℕ → Sig → A) (x : X) (H : ℕ)
    (hx : ∀ t σ, M.VisitsAt fstar x H t σ → fhat t σ = fstar σ) (t : ℕ) (ht : t ≤ H) :
    M.runUntied fhat x t = M.run fstar x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih (Nat.le_of_succ_le ht)
    by_cases hs : M.Success x (M.run fstar x t)
    · rw [M.run_succ_of_success hs, M.runUntied_succ_of_success (by rw [ih']; exact hs), ih']
    · rw [M.run_succ_of_not_success hs,
        M.runUntied_succ_of_not_success (by rw [ih']; exact hs), ih']
      funext i
      exact hx t _ ⟨M.lt_succTime_iff.mpr hs, Nat.lt_of_succ_le ht, i, rfl⟩

/-- If `x` does not visit, by time `H`, a type on which `fhat` and `fstar` disagree, the
two trajectories coincide up to time `H`. -/
@[blueprint "lem:types-coupling"
  (statement := /-- If $x$ does not visit $\Delta=\{\sigma:\hat f(\sigma)\neq
  f^*(\sigma)\}$ by time $H$, then $\hat s_t=\bar s^*_t$ for all $t\le H$. -/)]
theorem run_eq_of_not_visits (fstar fhat : Sig → A) (x : X) (H : ℕ)
    (hx : ¬ M.Visits fstar x H {σ | fhat σ ≠ fstar σ}) (t : ℕ) (ht : t ≤ H) :
    M.run fhat x t = M.run fstar x t := by
  refine M.runUntied_eq_run_of_agree fstar (fun _ => fhat) x H (fun t' σ hv => ?_) t ht
  by_contra hne
  exact hx ⟨t', σ, hne, hv⟩

/-- Under the coupling the two success times agree up to the horizon: for `t ≤ H`, the
rule `fhat` has succeeded by time `t` iff the reference has. -/
@[blueprint "lem:succ-time-le-iff-of-not-visits"
  (statement := /-- Let $\hat T_x$ be the success time of $\hat f$. If $x$ does not visit
  $\Delta=\{\sigma:\hat f(\sigma)\neq f^*(\sigma)\}$ by time $H$, then for every $t\le H$,
  $\hat T_x\le t$ if and only if $T^*_x\le t$. -/)]
theorem succTime_le_iff_of_not_visits (fstar fhat : Sig → A) (x : X) (H : ℕ)
    (hx : ¬ M.Visits fstar x H {σ | fhat σ ≠ fstar σ}) {t : ℕ} (ht : t ≤ H) :
    M.succTime fhat x ≤ t ↔ M.succTime fstar x ≤ t := by
  rw [M.succTime_le_iff, M.succTime_le_iff, M.run_eq_of_not_visits fstar fhat x H hx t ht]

/-- The pointwise form of (a): an input that the reference solves within `H` loops and
that does not visit a type of disagreement is solved by `fhat` within `H` loops. -/
@[blueprint "lem:succ-time-le-of-not-visits"
  (statement := /-- Let $\hat T_x$ be the success time of $\hat f$. If $x$ does not visit
  $\Delta=\{\sigma:\hat f(\sigma)\neq f^*(\sigma)\}$ by time $H$ and $T^*_x\le H$, then
  $\hat T_x\le H$. -/)]
theorem succTime_le_of_not_visits (fstar fhat : Sig → A) (x : X) (H : ℕ)
    (hx : ¬ M.Visits fstar x H {σ | fhat σ ≠ fstar σ})
    (hstar : M.succTime fstar x ≤ H) : M.succTime fhat x ≤ H :=
  (M.succTime_le_iff_of_not_visits fstar fhat x H hx le_rfl).mpr hstar

/-- If `x` never visits a type of disagreement, `fhat` and `fstar` have the same success
time. -/
@[blueprint "lem:succ-time-eq-of-forall-not-visits"
  (statement := /-- Let $\hat T_x$ be the success time of $\hat f$. If, for every $H$, $x$
  does not visit $\Delta=\{\sigma:\hat f(\sigma)\neq f^*(\sigma)\}$ by time $H$, then
  $\hat T_x=T^*_x$. -/)]
theorem succTime_eq_of_forall_not_visits (fstar fhat : Sig → A) (x : X)
    (hx : ∀ H, ¬ M.Visits fstar x H {σ | fhat σ ≠ fstar σ}) :
    M.succTime fhat x = M.succTime fstar x := by
  have hrun : ∀ t, M.run fhat x t = M.run fstar x t := fun t =>
    M.run_eq_of_not_visits fstar fhat x t (hx t) t le_rfl
  change (⨅ (t : ℕ) (_ : M.Success x (M.run fhat x t)), (t : ℕ∞))
    = ⨅ (t : ℕ) (_ : M.Success x (M.run fstar x t)), (t : ℕ∞)
  simp only [hrun]

/-- **Theorem `thm:types` (a), gap.** For every distribution `μ` and every `H`,
`Q_H(f̂; μ) ≤ Q*_H(μ) + Pr_{x∼μ}(x visits Δ by time H)`. -/
@[blueprint "thm:types-a"
  (statement := /-- \emph{Gap.} For every distribution $\mu$ and every $H$,
  $Q_H(\hat f;\mu)\le Q^*_H(\mu)+\Pr_{x\sim\mu}\bigl(x\text{ visits }\Delta\text{ by time }H
  \bigr)$, where $\Delta=\{\sigma:\hat f(\sigma)\neq f^*(\sigma)\}$. -/)]
theorem unsolved_le_add_visits [MeasurableSpace X] (fstar fhat : Sig → A) (μ : Measure X)
    (H : ℕ) :
    M.unsolved fhat μ H
      ≤ M.unsolved fstar μ H + μ {x | M.Visits fstar x H {σ | fhat σ ≠ fstar σ}} := by
  /-- Step 1: $\{\hat T_x>H\}\subseteq\{T^*_x>H\}\cup\{x\text{ visits }\Delta\}$, by the
  coupling. -/
  have hsub : {x | (H : ℕ∞) < M.succTime fhat x}
      ⊆ {x | (H : ℕ∞) < M.succTime fstar x}
        ∪ {x | M.Visits fstar x H {σ | fhat σ ≠ fstar σ}} := by
    intro x hx
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    exact absurd (M.succTime_le_of_not_visits fstar fhat x H hnot.2 (not_lt.mp hnot.1))
      (not_le.mpr hx)
  /-- Step 2: monotonicity and subadditivity of the (outer) measure. -/
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- **Theorem `thm:types` (a), gap, converse inequality.** The gap of (a) is two-sided:
`Q*_H(μ) ≤ Q_H(f̂; μ) + Pr_{x∼μ}(x visits Δ by time H)`. -/
@[blueprint "thm:types-a-converse"
  (statement := /-- The gap of (a) is two-sided. For every distribution $\mu$ and every
  $H$, $Q^*_H(\mu)\le Q_H(\hat f;\mu)+\Pr_{x\sim\mu}\bigl(x\text{ visits }\Delta\text{ by
  time }H\bigr)$. With (a), for a probability distribution $\mu$,
  $|Q_H(\hat f;\mu)-Q^*_H(\mu)|\le\Pr_{x\sim\mu}(x\text{ visits }\Delta\text{ by time
  }H)$. -/)]
theorem unsolved_ref_le_add_visits [MeasurableSpace X] (fstar fhat : Sig → A)
    (μ : Measure X) (H : ℕ) :
    M.unsolved fstar μ H
      ≤ M.unsolved fhat μ H + μ {x | M.Visits fstar x H {σ | fhat σ ≠ fstar σ}} := by
  /-- Step 1: $\{T^*_x>H\}\subseteq\{\hat T_x>H\}\cup\{x\text{ visits }\Delta\}$, because
  the coupling (Lemma~\ref{lem:succ-time-le-iff-of-not-visits}) is symmetric: on an input
  that does not visit $\Delta$, $\hat T_x\le H$ implies $T^*_x\le H$. -/
  have hsub : {x | (H : ℕ∞) < M.succTime fstar x}
      ⊆ {x | (H : ℕ∞) < M.succTime fhat x}
        ∪ {x | M.Visits fstar x H {σ | fhat σ ≠ fstar σ}} := by
    intro x hx
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    exact absurd ((M.succTime_le_iff_of_not_visits fstar fhat x H hnot.2 le_rfl).mp
      (not_lt.mp hnot.1)) (not_le.mpr hx)
  /-- Step 2: monotonicity and subadditivity of the (outer) measure. -/
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-! ## (b) Learning on an easy distribution -/

/-- Counting the frequent types: `|Σ_p| · p ≤ L̄`. -/
@[blueprint "lem:encard-frequent-types-mul-le"
  (statement := /-- Let $\mu_{\mathrm e}$ be a measure on the inputs and $p\in[0,\infty]$.
  If, for every type $\sigma\in\Sigma_p$, the set of inputs that visit $\{\sigma\}$ by time
  $H_0$ is measurable up to a $\mu_{\mathrm e}$-null set, then
  $|\Sigma_p|\cdot p\le\bar L$. -/)]
theorem encard_frequentTypes_mul_le [MeasurableSpace X] (fstar : Sig → A) (μe : Measure X)
    (H₀ : ℕ) (p : ℝ≥0∞)
    (hmeas : ∀ σ ∈ M.frequentTypes fstar μe H₀ p,
      NullMeasurableSet {x | M.Visits fstar x H₀ {σ}} μe) :
    ((M.frequentTypes fstar μe H₀ p).encard : ℝ≥0∞) * p ≤ M.meanTypes fstar μe H₀ := by
  classical
  /-- Step 1: for a finite $F'\subseteq\Sigma_p$,
  $p\,|F'|\le\sum_{\sigma\in F'}\mu_{\mathrm e}(\text{visit }\sigma)
  =\int\#\{\sigma\in F'\text{ visited by }x\}\,d\mu_{\mathrm e}\le\bar L$. -/
  have hfinset : ∀ F' : Finset Sig, (F' : Set Sig) ⊆ M.frequentTypes fstar μe H₀ p →
      (F'.card : ℝ≥0∞) * p ≤ M.meanTypes fstar μe H₀ := by
    intro F' hF'
    calc (F'.card : ℝ≥0∞) * p = ∑ σ ∈ F', p := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ F', μe {x | M.Visits fstar x H₀ {σ}} :=
          Finset.sum_le_sum fun σ hσ => hF' hσ
      _ = ∑ σ ∈ F', ∫⁻ x, {x | M.Visits fstar x H₀ {σ}}.indicator 1 x ∂μe := by
          refine Finset.sum_congr rfl fun σ hσ => ?_
          rw [lintegral_indicator_one₀ (hmeas σ (hF' hσ))]
      _ = ∫⁻ x, ∑ σ ∈ F', {x | M.Visits fstar x H₀ {σ}}.indicator 1 x ∂μe := by
          rw [lintegral_finsetSum']
          intro σ hσ
          exact aemeasurable_one.indicator₀ (hmeas σ (hF' hσ))
      _ ≤ M.meanTypes fstar μe H₀ := by
          refine lintegral_mono fun x => ?_
          have h1 : ∑ σ ∈ F', {x | M.Visits fstar x H₀ {σ}}.indicator (1 : X → ℝ≥0∞) x
              = ((F'.filter fun σ => M.Visits fstar x H₀ {σ}).card : ℝ≥0∞) := by
            simp [Set.indicator_apply]
          have h2 : ((F'.filter fun σ => M.Visits fstar x H₀ {σ} : Finset Sig) : Set Sig)
              ⊆ {σ | M.Visits fstar x H₀ {σ}} := by
            intro σ hσ
            exact (Finset.mem_filter.mp hσ).2
          have h3 := Set.encard_le_encard h2
          rw [Set.encard_coe_eq_coe_finsetCard] at h3
          rw [h1, ← ENat.toENNReal_coe]
          exact ENat.toENNReal_le.mpr h3
  /-- Step 2: if $\Sigma_p$ is finite, take $F'=\Sigma_p$; if it is infinite (and $p>0$),
  Step 1 with $|F'|=m$ for every $m$ gives $\bar L=\infty$. -/
  by_cases hfin : (M.frequentTypes fstar μe H₀ p).Finite
  · have h := hfinset hfin.toFinset (by rw [hfin.coe_toFinset])
    rwa [hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
  · rcases eq_or_ne p 0 with rfl | hp
    · rw [mul_zero]
      exact zero_le
    · have htop : M.meanTypes fstar μe H₀ = ⊤ := by
        by_contra hne
        obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hne hp)
        obtain ⟨F', hF', hcard⟩ := Set.Infinite.exists_subset_card_eq hfin m
        have h := hfinset F' hF'
        rw [hcard] at h
        have hp' : p ≠ ⊤ := by
          rintro rfl
          rcases Nat.eq_zero_or_pos m with rfl | hm0
          · simp at hm
          · rw [ENNReal.mul_top (by exact_mod_cast hm0.ne')] at h
            exact hne (top_le_iff.mp h)
        exact absurd h (not_le.mpr ((ENNReal.div_lt_iff (Or.inl hp) (Or.inl hp')).mp hm))
      rw [htop]
      exact le_top

/-- **Theorem `thm:types` (b), observed types.** With probability at least
`1 - |Σ_p| e^{-pn}` over `n` independent inputs from `μe`, every type of `Σ_p` is visited
by some training input. No assumption on `p`; only the types of `Σ_p` need (null)
measurable visit sets. -/
@[blueprint "thm:types-b-observed"
  (statement := /-- Let the training data be $n$ independent inputs from the probability
  distribution $\mu_{\mathrm e}$, let $p$ be real and suppose that for every
  $\sigma\in\Sigma_p$ the set of inputs that visit $\{\sigma\}$ by time $H_0$ is measurable
  up to a $\mu_{\mathrm e}$-null set. With probability at least
  $1-|\Sigma_p|\,e^{-pn}$, every type of $\Sigma_p$ is visited by some training input by
  time $H_0$. (This implies (b): $|\Sigma_p|\le\bar L/p$, and a consistent rule agrees with
  $f^*$ on every observed type.) -/)]
theorem coverage_observed [MeasurableSpace X] (fstar : Sig → A) (μe : Measure X)
    [IsProbabilityMeasure μe] (H₀ n : ℕ) {p : ℝ}
    (hmeas : ∀ σ ∈ M.frequentTypes fstar μe H₀ (ENNReal.ofReal p),
      NullMeasurableSet {x | M.Visits fstar x H₀ {σ}} μe) :
    1 - ((M.frequentTypes fstar μe H₀ (ENNReal.ofReal p)).encard : ℝ≥0∞)
        * ENNReal.ofReal (Real.exp (-(p * n)))
      ≤ (Measure.pi fun _ : Fin n => μe)
          {ω | ∀ σ ∈ M.frequentTypes fstar μe H₀ (ENNReal.ofReal p),
            ∃ j, M.Visits fstar (ω j) H₀ {σ}} := by
  have he0 : ENNReal.ofReal (Real.exp (-(p * n))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  /-- Step 0: if $\Sigma_p$ is infinite the bound is trivial. -/
  by_cases hfin : (M.frequentTypes fstar μe H₀ (ENNReal.ofReal p)).Finite
  swap
  · rw [Set.Infinite.encard_eq hfin, ENat.toENNReal_top, ENNReal.top_mul he0,
      tsub_eq_zero_of_le le_top]
    exact zero_le
  rw [hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
  /-- Step 1: a type $\sigma\in\Sigma_p$ is missed by all $n$ inputs with probability at
  most $e^{-pn}$ (Lemma~\ref{lem:pi-forall-not-mem-le-exp}, applied to a measurable subset
  of the visit set with the same measure). -/
  have hmiss : ∀ σ ∈ hfin.toFinset, (Measure.pi fun _ : Fin n => μe)
      {ω | ∀ j, ¬ M.Visits fstar (ω j) H₀ {σ}}
        ≤ ENNReal.ofReal (Real.exp (-(p * n))) := by
    intro σ hσ
    have hσ' : ENNReal.ofReal p ≤ μe {x | M.Visits fstar x H₀ {σ}} :=
      hfin.mem_toFinset.mp hσ
    obtain ⟨V, hVsub, hVm, hVae⟩ :=
      (hmeas σ (hfin.mem_toFinset.mp hσ)).exists_measurable_subset_ae_eq
    have hp : ENNReal.ofReal p ≤ μe V := by
      rw [measure_congr hVae]
      exact hσ'
    have h := pi_forall_notMem_le_exp (ι := Fin n) μe hVm hp
    rw [Fintype.card_fin, mul_comm] at h
    have hmono : {ω : Fin n → X | ∀ j, ¬ M.Visits fstar (ω j) H₀ {σ}}
        ⊆ {ω | ∀ j, ω j ∉ V} := fun ω hω j hj => hω j (hVsub hj)
    exact (measure_mono hmono).trans h
  /-- Step 2: outside the event, some $\sigma\in\Sigma_p$ is missed by all inputs. -/
  have hsub : {ω : Fin n → X | ∀ σ ∈ M.frequentTypes fstar μe H₀ (ENNReal.ofReal p),
      ∃ j, M.Visits fstar (ω j) H₀ {σ}}ᶜ
      ⊆ ⋃ σ ∈ hfin.toFinset, {ω | ∀ j, ¬ M.Visits fstar (ω j) H₀ {σ}} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists] at hω
    obtain ⟨σ, hσ, hne⟩ := hω
    exact Set.mem_iUnion₂.mpr ⟨σ, hfin.mem_toFinset.mpr hσ, hne⟩
  /-- Step 3: union bound over $\Sigma_p$. -/
  have hbad : (Measure.pi fun _ : Fin n => μe)
      {ω : Fin n → X | ∀ σ ∈ M.frequentTypes fstar μe H₀ (ENNReal.ofReal p),
        ∃ j, M.Visits fstar (ω j) H₀ {σ}}ᶜ
      ≤ hfin.toFinset.card * ENNReal.ofReal (Real.exp (-(p * n))) :=
    calc _ ≤ (Measure.pi fun _ : Fin n => μe)
          (⋃ σ ∈ hfin.toFinset, {ω | ∀ j, ¬ M.Visits fstar (ω j) H₀ {σ}}) :=
          measure_mono hsub
      _ ≤ ∑ σ ∈ hfin.toFinset, (Measure.pi fun _ : Fin n => μe)
          {ω | ∀ j, ¬ M.Visits fstar (ω j) H₀ {σ}} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _σ ∈ hfin.toFinset, ENNReal.ofReal (Real.exp (-(p * n))) :=
          Finset.sum_le_sum hmiss
      _ = hfin.toFinset.card * ENNReal.ofReal (Real.exp (-(p * n))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  /-- Step 4: pass to the complement, $1\le P(E)+P(E^c)$. -/
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = (Measure.pi fun _ : Fin n => μe) Set.univ := measure_univ.symm
    _ ≤ _ := by
        rw [← Set.union_compl_self {ω : Fin n → X |
          ∀ σ ∈ M.frequentTypes fstar μe H₀ (ENNReal.ofReal p),
            ∃ j, M.Visits fstar (ω j) H₀ {σ}}]
        exact (measure_union_le _ _).trans (add_le_add_right hbad _)

/-- **Theorem `thm:types` (b), learning on an easy distribution.** With probability at
least `1 - (L̄ / p) e^{-pn}` over `n` independent inputs from `μe`, every rule that is
consistent with the training data agrees with the reference on `Σ_p`. -/
@[blueprint "thm:types-b"
  (statement := /-- \emph{Learning on an easy distribution.} Let the training data be $n$
  independent inputs from $\mu_{\mathrm e}$ with their reference trajectories up to time
  $H_0$, and let the learner return any $\hat f$ that agrees with $f^*$ on every observed
  type. For $p\in(0,1]$, with probability at least $1-(\bar L/p)\,e^{-pn}$,
  $\hat f=f^*$ on $\Sigma_p$. -/)]
theorem coverage [MeasurableSpace X] (fstar : Sig → A) (μe : Measure X)
    [IsProbabilityMeasure μe] (H₀ n : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hmeas : ∀ σ, MeasurableSet {x | M.Visits fstar x H₀ {σ}}) :
    1 - M.meanTypes fstar μe H₀ / ENNReal.ofReal p * ENNReal.ofReal (Real.exp (-(p * n)))
      ≤ (Measure.pi fun _ : Fin n => μe)
          {ω | ∀ fhat : Sig → A, M.Consistent fstar H₀ ω fhat →
            ∀ σ ∈ M.frequentTypes fstar μe H₀ (ENNReal.ofReal p), fhat σ = fstar σ} := by
  have hpE : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hnull : ∀ σ ∈ M.frequentTypes fstar μe H₀ (ENNReal.ofReal p),
      NullMeasurableSet {x | M.Visits fstar x H₀ {σ}} μe :=
    fun σ _ => (hmeas σ).nullMeasurableSet
  /-- Step 1: $|\Sigma_p|\,p\le\bar L$ (Lemma~\ref{lem:encard-frequent-types-mul-le}), so
  $|\Sigma_p|\le\bar L/p$. -/
  have hcard : ((M.frequentTypes fstar μe H₀ (ENNReal.ofReal p)).encard : ℝ≥0∞)
      ≤ M.meanTypes fstar μe H₀ / ENNReal.ofReal p :=
    (ENNReal.le_div_iff_mul_le (Or.inl hpE) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (M.encard_frequentTypes_mul_le fstar μe H₀ (ENNReal.ofReal p) hnull)
  /-- Step 2: if every type of $\Sigma_p$ is visited by some training input, a consistent
  rule agrees with $f^*$ on $\Sigma_p$, because it agrees with $f^*$ on every observed
  type. -/
  have hsub : {ω : Fin n → X | ∀ σ ∈ M.frequentTypes fstar μe H₀ (ENNReal.ofReal p),
      ∃ j, M.Visits fstar (ω j) H₀ {σ}}
      ⊆ {ω | ∀ fhat : Sig → A, M.Consistent fstar H₀ ω fhat →
        ∀ σ ∈ M.frequentTypes fstar μe H₀ (ENNReal.ofReal p), fhat σ = fstar σ} :=
    fun ω hω fhat hcons σ hσ => (hω σ hσ).elim fun j hj => hcons j σ hj
  /-- Step 3: apply Theorem~\ref{thm:types-b-observed}, whose bound
  $1-|\Sigma_p|\,e^{-pn}$ is at least $1-(\bar L/p)\,e^{-pn}$, and monotonicity of the
  measure. -/
  exact (tsub_le_tsub_left (mul_le_mul_left hcard _) 1).trans
    ((M.coverage_observed fstar μe H₀ n hnull).trans (measure_mono hsub))

/-! ## (c) Transfer to a hard distribution -/

/-- **Theorem `thm:types` (c), for an arbitrary set of covered types.** If `fhat` agrees
with the reference on a set `S` of types, then for every distribution `μ` and every `H`,
`Q_H(f̂; μ) ≤ Q*_H(μ) + Pr_{x∼μ}(x visits Σ ∖ S by time H)`. -/
@[blueprint "thm:types-c-set"
  (statement := /-- Let $S\subseteq\Sigma$ be any set of types on which $\hat f=f^*$. For
  every distribution $\mu$ and every $H$,
  $Q_H(\hat f;\mu)\le Q^*_H(\mu)+\Pr_{x\sim\mu}\bigl(x\text{ visits }\Sigma\setminus S
  \text{ by time }H\bigr)$. -/)]
theorem unsolved_le_add_visits_compl [MeasurableSpace X] (fstar fhat : Sig → A)
    (S : Set Sig) (hagree : ∀ σ ∈ S, fhat σ = fstar σ) (μ : Measure X) (H : ℕ) :
    M.unsolved fhat μ H ≤ M.unsolved fstar μ H + μ {x | M.Visits fstar x H Sᶜ} := by
  /-- Step 1: $\Delta\subseteq\Sigma\setminus S$, so visiting $\Delta$ implies visiting
  $\Sigma\setminus S$. -/
  have hsub : {x | M.Visits fstar x H {σ | fhat σ ≠ fstar σ}}
      ⊆ {x | M.Visits fstar x H Sᶜ} :=
    fun x hx => hx.mono fun σ hσ hmem => hσ (hagree σ hmem)
  /-- Step 2: apply (a), which makes no assumption on $H$. -/
  exact (M.unsolved_le_add_visits fstar fhat μ H).trans
    (add_le_add_right (measure_mono hsub) _)

/-- **Theorem `thm:types` (c), transfer.** If `fhat` agrees with the reference on `Σ_p`,
then for every distribution `μh` and every `H`,
`Q_H(f̂; μh) ≤ Q*_H(μh) + Pr_{x∼μh}(x visits Σ ∖ Σ_p by time H)`. -/
@[blueprint "thm:types-c"
  (statement := /-- \emph{Transfer to a hard distribution.} On the event of (b), for every
  distribution $\mu_{\mathrm h}$ and \emph{every} $H$,
  $Q_H(\hat f;\mu_{\mathrm h})\le Q^*_H(\mu_{\mathrm h})+\Pr_{x\sim\mu_{\mathrm h}}\bigl(x
  \text{ visits }\Sigma\setminus\Sigma_p\text{ by time }H\bigr)$. -/)]
theorem transfer [MeasurableSpace X] (fstar fhat : Sig → A) (μe : Measure X) (H₀ : ℕ)
    (p : ℝ≥0∞) (hagree : ∀ σ ∈ M.frequentTypes fstar μe H₀ p, fhat σ = fstar σ)
    (μh : Measure X) (H : ℕ) :
    M.unsolved fhat μh H
      ≤ M.unsolved fstar μh H + μh {x | M.Visits fstar x H (M.frequentTypes fstar μe H₀ p)ᶜ} := by
  /-- Step 1: this is Theorem~\ref{thm:types-c-set} with $S=\Sigma_p$. -/
  exact M.unsolved_le_add_visits_compl fstar fhat _ hagree μh H

/-- (b) and (c) together: with probability at least `1 - (L̄ / p) e^{-pn}`, every
consistent rule satisfies the transfer bound for every hard distribution and every `H`. -/
@[blueprint "thm:types-bc"
  (statement := /-- With probability at least $1-(\bar L/p)\,e^{-pn}$ over the training
  inputs, every consistent $\hat f$ satisfies the bound of (c) for every distribution
  $\mu_{\mathrm h}$ and every $H$. -/)]
theorem coverage_transfer [MeasurableSpace X] (fstar : Sig → A) (μe : Measure X)
    [IsProbabilityMeasure μe] (H₀ n : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hmeas : ∀ σ, MeasurableSet {x | M.Visits fstar x H₀ {σ}}) :
    1 - M.meanTypes fstar μe H₀ / ENNReal.ofReal p * ENNReal.ofReal (Real.exp (-(p * n)))
      ≤ (Measure.pi fun _ : Fin n => μe)
          {ω | ∀ fhat : Sig → A, M.Consistent fstar H₀ ω fhat →
            ∀ (μh : Measure X) (H : ℕ), M.unsolved fhat μh H ≤ M.unsolved fstar μh H
              + μh {x | M.Visits fstar x H
                  (M.frequentTypes fstar μe H₀ (ENNReal.ofReal p))ᶜ}} := by
  /-- Step 1: the event of (b) is contained in the event of the statement, by (c). -/
  have hsub : {ω : Fin n → X | ∀ fhat : Sig → A, M.Consistent fstar H₀ ω fhat →
      ∀ σ ∈ M.frequentTypes fstar μe H₀ (ENNReal.ofReal p), fhat σ = fstar σ}
      ⊆ {ω | ∀ fhat : Sig → A, M.Consistent fstar H₀ ω fhat →
        ∀ (μh : Measure X) (H : ℕ), M.unsolved fhat μh H ≤ M.unsolved fstar μh H
          + μh {x | M.Visits fstar x H
              (M.frequentTypes fstar μe H₀ (ENNReal.ofReal p))ᶜ}} :=
    fun ω hω fhat hcons μh H => M.transfer fstar fhat μe H₀ _ (hω fhat hcons) μh H
  /-- Step 2: apply (b) and monotonicity of the measure. -/
  exact (M.coverage fstar μe H₀ n hp0 hmeas).trans (measure_mono hsub)

/-! ## (d) Uncovered types cannot be learned -/

/-- The deterministic core of (d): on training inputs none of which visits a type where
`f'` and the reference differ, the training data under the two targets are the same. -/
@[blueprint "lem:train-data-eq-of-forall-not-visits"
  (statement := /-- Let $f'$ be a rule and $\Delta'=\{\sigma:f'(\sigma)\neq
  f^*(\sigma)\}$. If no training input visits $\Delta'$ by time $H_0$, the training data
  under the targets $f^*$ and $f'$ are the same. -/)]
theorem trainData_eq_of_forall_not_visits (fstar f' : Sig → A) (H₀ : ℕ) {n : ℕ}
    (ω : Fin n → X) (hω : ∀ j, ¬ M.Visits fstar (ω j) H₀ {σ | f' σ ≠ fstar σ}) :
    M.trainData f' H₀ ω = M.trainData fstar H₀ ω := by
  /-- Step 1: for every training input the trajectories of $f'$ and $f^*$ coincide up to
  time $H_0$, by the coupling (Lemma~\ref{lem:types-coupling}). -/
  funext j t
  exact M.run_eq_of_not_visits fstar f' (ω j) H₀ (hω j) t (Nat.le_of_lt_succ t.isLt)

/-- **Theorem `thm:types` (d), first half, for a set of types.** If inputs from `μe` visit
the set of types on which `f'` differs from the reference with probability `0`, the
training data are almost surely the same under the two targets. The measure `μe` need not
be a probability measure. -/
@[blueprint "thm:types-d-data-set"
  (statement := /-- Let $f'$ be a rule such that inputs from the $\sigma$-finite measure
  $\mu_{\mathrm e}$ visit $\Delta'=\{\sigma:f'(\sigma)\neq f^*(\sigma)\}$ by time $H_0$
  with probability $0$ ($f'$ may differ from $f^*$ at any number of types). The training
  data under the targets $f^*$ and $f'$ coincide almost surely. -/)]
theorem trainData_ae_eq_of_visits_null [MeasurableSpace X] (fstar f' : Sig → A)
    (μe : Measure X) [SigmaFinite μe] (H₀ n : ℕ)
    (hΔ : μe {x | M.Visits fstar x H₀ {σ | f' σ ≠ fstar σ}} = 0) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => μe),
      M.trainData f' H₀ ω = M.trainData fstar H₀ ω := by
  /-- Step 1: almost surely no training input visits $\Delta'$. -/
  have h0 : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => μe),
      ∀ j, ω j ∉ {x | M.Visits fstar x H₀ {σ | f' σ ≠ fstar σ}} := by
    rw [ae_all_iff]
    intro j
    exact measure_eq_zero_iff_ae_notMem.mp
      (Measure.pi_eval_preimage_null (i := j) (fun _ : Fin n => μe) hΔ)
  /-- Step 2: for such inputs the data coincide
  (Lemma~\ref{lem:train-data-eq-of-forall-not-visits}). -/
  filter_upwards [h0] with ω hω
  exact M.trainData_eq_of_forall_not_visits fstar f' H₀ ω hω

/-- **Theorem `thm:types` (d), first half.** If inputs from `μe` visit `σ₀` with
probability `0` and `f'` differs from the reference only at `σ₀`, the training data are
almost surely the same under the two targets. -/
@[blueprint "thm:types-d-data"
  (statement := /-- Let $\sigma_0$ be a type that inputs from $\mu_{\mathrm e}$ visit with
  probability $0$, and let $f'$ differ from $f^*$ only at $\sigma_0$. The training data
  have the same distribution under the targets $f^*$ and $f'$ (they coincide almost
  surely). -/)]
theorem trainData_ae_eq [MeasurableSpace X] (fstar f' : Sig → A) (σ₀ : Sig)
    (hf' : ∀ σ, σ ≠ σ₀ → f' σ = fstar σ) (μe : Measure X) [SigmaFinite μe]
    (H₀ n : ℕ) (hσ₀ : μe {x | M.Visits fstar x H₀ {σ₀}} = 0) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => μe),
      M.trainData f' H₀ ω = M.trainData fstar H₀ ω := by
  /-- Step 1: $\{\sigma:f'(\sigma)\neq f^*(\sigma)\}\subseteq\{\sigma_0\}$, so inputs from
  $\mu_{\mathrm e}$ visit this set with probability $0$. -/
  have hΔ : μe {x | M.Visits fstar x H₀ {σ | f' σ ≠ fstar σ}} = 0 :=
    measure_mono_null (fun x (hx : M.Visits fstar x H₀ {σ | f' σ ≠ fstar σ}) =>
      hx.mono fun σ hσ => by_contra fun hne => hσ (hf' σ hne)) hσ₀
  /-- Step 2: apply Theorem~\ref{thm:types-d-data-set}. -/
  exact M.trainData_ae_eq_of_visits_null fstar f' μe H₀ n hΔ

/-- **Theorem `thm:types` (d), general form.** Let `f'` be a rule such that inputs from
`μe` visit the types on which `f'` and the reference differ with probability `0`, and let
`out f x` be any output computed from a rule and an input. For every (possibly randomized)
learner, the sum of the two error probabilities, under the targets `fstar` and `f'`, is at
least the mass of the test inputs on which the two targets give different outputs. The
test measure `μh` need not be a probability measure. -/
@[blueprint "thm:types-d-sum"
  (statement := /-- Let $f'$ be a rule such that inputs from $\mu_{\mathrm e}$ visit
  $\{\sigma:f'(\sigma)\neq f^*(\sigma)\}$ by time $H_0$ with probability $0$, let
  $\mu_{\mathrm h}$ be an s-finite measure on the inputs and let $\operatorname{out}(f,x)$
  be any quantity computed from a rule and an input (for instance the state
  $F_f^H(x)$). For every learner, with probability over the data and
  $x\sim\mu_{\mathrm h}$,
  $\Pr\bigl(\operatorname{out}(\hat f,x)\neq\operatorname{out}(f^*,x)\bigr)
  +\Pr'\bigl(\operatorname{out}(\hat f,x)\neq\operatorname{out}(f',x)\bigr)\ \ge\
  \mu_{\mathrm h}\bigl(\operatorname{out}(f^*,x)\neq\operatorname{out}(f',x)\bigr)$,
  where $\Pr$ and $\Pr'$ refer to the data generated by $f^*$ and by $f'$. -/)]
theorem uncovered_lower_bound_add [MeasurableSpace X] (fstar f' : Sig → A)
    (μe : Measure X) [IsProbabilityMeasure μe] (H₀ n : ℕ)
    (hΔ : μe {x | M.Visits fstar x H₀ {σ | f' σ ≠ fstar σ}} = 0)
    {Ξ : Type*} [MeasurableSpace Ξ] (π : Measure Ξ) [IsProbabilityMeasure π]
    (learner : Ξ → (Fin n → X) → (Fin n → Fin (H₀ + 1) → I → A) → Sig → A)
    (μh : Measure X) [SFinite μh] {B : Type*} (out : (Sig → A) → X → B) :
    μh {x | out fstar x ≠ out f' x}
      ≤ ((π.prod (Measure.pi fun _ : Fin n => μe)).prod μh)
          {z | out (learner z.1.1 z.1.2 (M.trainData fstar H₀ z.1.2)) z.2 ≠ out fstar z.2}
        + ((π.prod (Measure.pi fun _ : Fin n => μe)).prod μh)
          {z | out (learner z.1.1 z.1.2 (M.trainData f' H₀ z.1.2)) z.2 ≠ out f' z.2} := by
  /-- Step 1: the set $G$ of training inputs on which the data under $f^*$ and $f'$
  coincide has probability one (Theorem~\ref{thm:types-d-data-set}). -/
  have hG : (Measure.pi fun _ : Fin n => μe)
      {ω : Fin n → X | M.trainData f' H₀ ω = M.trainData fstar H₀ ω} = 1 := by
    rw [← measure_univ (μ := Measure.pi fun _ : Fin n => μe)]
    exact measure_congr (Filter.eventuallyEqSet_univ.mpr
      (M.trainData_ae_eq_of_visits_null fstar f' μe H₀ n hΔ))
  /-- Step 2: for $\omega\in G$ the learner returns the same $\hat f$ under both targets;
  if $\operatorname{out}(f^*,x)\neq\operatorname{out}(f',x)$, then
  $\operatorname{out}(\hat f,x)$ differs from one of the two. -/
  have hsub : ((Set.univ : Set Ξ) ×ˢ
        {ω : Fin n → X | M.trainData f' H₀ ω = M.trainData fstar H₀ ω})
        ×ˢ {x | out fstar x ≠ out f' x}
      ⊆ {z : (Ξ × (Fin n → X)) × X |
          out (learner z.1.1 z.1.2 (M.trainData fstar H₀ z.1.2)) z.2 ≠ out fstar z.2}
        ∪ {z | out (learner z.1.1 z.1.2 (M.trainData f' H₀ z.1.2)) z.2 ≠ out f' z.2} := by
    rintro ⟨⟨ξ, ω⟩, x⟩ ⟨⟨-, hω⟩, hx⟩
    by_contra hz
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hz hω hx
    exact hx (by rw [← hz.1, ← hz.2, hω])
  /-- Step 3: the product measure of $\Xi\times G\times D$ is $\mu_{\mathrm h}(D)$, hence
  $\mu_{\mathrm h}(D)\le P(E_1\cup E_2)\le P(E_1)+P(E_2)$. -/
  calc μh {x | out fstar x ≠ out f' x}
      = ((π.prod (Measure.pi fun _ : Fin n => μe)).prod μh)
          (((Set.univ : Set Ξ) ×ˢ
            {ω : Fin n → X | M.trainData f' H₀ ω = M.trainData fstar H₀ ω})
            ×ˢ {x | out fstar x ≠ out f' x}) := by
        rw [Measure.prod_prod, Measure.prod_prod, measure_univ, hG, one_mul, one_mul]
    _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _

/-- **Theorem `thm:types` (d), uncovered types cannot be learned.** For every (possibly
randomized) learner, the larger of the two error probabilities, under the targets `fstar`
and `f'`, is at least half the probability that the two targets give different outputs
after `H` loops on a hard input. The probability is over the randomness `ξ ∼ π` of the
learner, the training inputs `ω ∼ μe^n` and the test input `x ∼ μh`. -/
@[blueprint "thm:types-d"
  (statement := /-- \emph{Uncovered types cannot be learned.} For every learner, with
  probability over the data and $x\sim\mu_{\mathrm h}$,
  $\max_{f\in\{f^*,f'\}}\Pr\bigl(F_{\hat f}^H(x)\neq F_f^H(x)\bigr)\ \ge\ \tfrac12
  \Pr\bigl(F_{f^*}^H(x)\neq F_{f'}^H(x)\bigr)$. -/)]
theorem uncovered_lower_bound [MeasurableSpace X] (fstar f' : Sig → A) (σ₀ : Sig)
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
            ≠ M.run f' z.2 H}) := by
  /-- Step 1: $\{\sigma:f'(\sigma)\neq f^*(\sigma)\}\subseteq\{\sigma_0\}$, so inputs from
  $\mu_{\mathrm e}$ visit this set with probability $0$. -/
  have hΔ : μe {x | M.Visits fstar x H₀ {σ | f' σ ≠ fstar σ}} = 0 :=
    measure_mono_null (fun x (hx : M.Visits fstar x H₀ {σ | f' σ ≠ fstar σ}) =>
      hx.mono fun σ hσ => by_contra fun hne => hσ (hf' σ hne)) hσ₀
  /-- Step 2: Theorem~\ref{thm:types-d-sum} with the output
  $\operatorname{out}(f,x)=F_f^H(x)$ gives
  $\mu_{\mathrm h}(D)\le P(E_1)+P(E_2)\le 2\max(P(E_1),P(E_2))$. -/
  have h := M.uncovered_lower_bound_add fstar f' μe H₀ n hΔ π learner μh
    (fun f x => M.run f x H)
  rw [ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_two]
  exact h.trans (add_le_add (le_max_left _ _) (le_max_right _ _))

end LocalModel

end LoopTransformer
