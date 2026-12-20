import LoopTransformer.Local.Coverage
import LoopTransformer.Rules.Order
import LoopTransformer.Reach.Sound

/-!
# Tied versus untied weights (Theorem `thm:tied`)

(a) For the untied model there are rules consistent with the training data (inputs of depth
at most `K`) that solve no input of depth greater than `K`, for any number of layers. The
rules depend only on `K` (`untied_fails_uniform`): they are consistent with every training
set of depth at most `K`, and their state after `T` layers is the reference state after
`min T K` loops.
(b) For the tied model every consistent rule solves an input whose visited types are all
covered, in as many loops as the reference, even when its depth exceeds `K`. It is enough
that the types visited up to the loop at which the reference succeeds are covered
(`tied_succTime_eq_of_le`, `tied_succTime_eq_depth_of_visits`).
-/

namespace LoopTransformer

open MeasureTheory
open scoped ENNReal

variable {X I D Sig ι : Type*} {M : LocalModel X I (Set D) Sig} {fstar : Sig → Set D}
  {ρ : X → ι → Set (I × D) → Set (I × D)} {a : X → I → D} {val : Sig → Set D}

/-! ## The reference trajectory of a propagation model -/

/-- An abstract state is determined by its set of facts. -/
@[blueprint "lem:to-facts-injective"
  (statement := /-- An abstract state $\bar s$ whose values are sets of excluded values is
  determined by its set of facts: the map $\bar s\mapsto\{(i,d):d\in\bar s_i\}$ is
  injective. -/)]
theorem toFacts_injective : Function.Injective (toFacts : (I → Set D) → Set (I × D)) := by
  intro s s' h
  funext i
  ext d
  exact Set.ext_iff.mp h (i, d)

/-- In a propagation model the reference trajectory is sound (the family of rules may be
empty). -/
@[blueprint "lem:is-propagation-to-facts-run-subset"
  (statement := /-- In a propagation model, the reference trajectory is sound:
  $\bar s^*_t\subseteq\mathcal T_a$ for all $t$, where $a$ is the solution of $x$. -/)]
theorem IsPropagation.toFacts_run_subset (hM : IsPropagation M fstar ρ a val)
    (x : X) (t : ℕ) : toFacts (M.run fstar x t) ⊆ trueFacts (a x) := by
  induction t with
  | zero => exact hM.init_sound x
  | succ t ih =>
    by_cases hs : M.Success x (M.run fstar x t)
    · /-- Step 1: induction on $t$; the initial state is sound. A successful state is
      frozen, so $\bar s^*_{t+1}=\bar s^*_t$ is sound. -/
      rw [M.run_succ_of_success hs]
      exact ih
    · /-- Step 2: otherwise $\bar s^*_{t+1}=F_{f^*}(x,\bar s^*_t)=\Gamma(\bar s^*_t)$, and
      $\Gamma$ maps sound states to sound states. -/
      rw [M.run_succ_of_not_success hs, hM.update_eq x _ ih]
      exact syncUpdate_subset_true (hM.rule x) ih

/-- One step of the induction for the reference trajectory: from a state that is not
successful, one loop of the reference is one synchronous round. -/
@[blueprint "lem:is-propagation-to-facts-run-succ"
  (statement := /-- In a propagation model, if $\bar s^*_t=\Gamma^t$ and $\bar s^*_t$ is not
  successful, then $\bar s^*_{t+1}=\Gamma^{t+1}$. -/)]
theorem IsPropagation.toFacts_run_succ (hM : IsPropagation M fstar ρ a val) (x : X) {t : ℕ}
    (ih : toFacts (M.run fstar x t) = syncIter (ρ x) (toFacts (M.init x)) t)
    (hs : ¬ M.Success x (M.run fstar x t)) :
    toFacts (M.run fstar x (t + 1)) = syncIter (ρ x) (toFacts (M.init x)) (t + 1) := by
  rw [M.run_succ_of_not_success hs, hM.update_eq x _ (hM.toFacts_run_subset x t), ih,
    syncIter_succ]

/-- In a propagation model the reference trajectory is the synchronous iteration, as long
as it has not succeeded (the family of rules may be empty). -/
@[blueprint "lem:propagation-run"
  (statement := /-- In a propagation model, the reference trajectory before success is
  the synchronous iteration: $\bar s^*_t=\Gamma^t$ for $t\le T^*_x$. -/)]
theorem IsPropagation.toFacts_run (hM : IsPropagation M fstar ρ a val) (x : X)
    (t : ℕ) (ht : (t : ℕ∞) ≤ M.succTime fstar x) :
    toFacts (M.run fstar x t) = syncIter (ρ x) (toFacts (M.init x)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    /-- Step 1: induction on $t$; the case $t=0$ is the definition. Let $t+1\le T^*_x$.
    Then $t<T^*_x$, so $\bar s^*_t$ is not successful and
    $\bar s^*_{t+1}=F_{f^*}(x,\bar s^*_t)$. -/
    have hlt : (t : ℕ∞) < M.succTime fstar x :=
      lt_of_lt_of_le (by exact_mod_cast t.lt_succ_self) ht
    have hs : ¬ M.Success x (M.run fstar x t) := fun h =>
      absurd (iInf₂_le t h) (not_le.mpr hlt)
    /-- Step 2: by the induction hypothesis $\bar s^*_t=\Gamma^t$, which is sound, so
    $F_{f^*}(x,\bar s^*_t)=\Gamma(\Gamma^t)=\Gamma^{t+1}$. -/
    exact hM.toFacts_run_succ x (ih hlt.le) hs

/-- In a propagation model the reference trajectory is the synchronous iteration at every
loop: after success both are stationary at the set of true facts. -/
@[blueprint "lem:is-propagation-to-facts-run-eq-sync-iter"
  (statement := /-- In a propagation model, the reference trajectory is the synchronous
  iteration at every time, also after success: $\bar s^*_t=\Gamma^t$ for all $t$. -/)]
theorem IsPropagation.toFacts_run_eq_syncIter [Nonempty ι]
    (hM : IsPropagation M fstar ρ a val) (x : X) (t : ℕ) :
    toFacts (M.run fstar x t) = syncIter (ρ x) (toFacts (M.init x)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases hs : M.Success x (M.run fstar x t)
    · have hsound : toFacts (M.run fstar x t) ⊆ trueFacts (a x) := hM.toFacts_run_subset x t
      have htrue : toFacts (M.run fstar x t) = trueFacts (a x) :=
        eq_trueFacts_of_decided hsound ((hM.success_iff x _).mp hs)
      have hrule := syncUpdate_isRule (hM.rule x)
      rw [M.run_succ_of_success hs, syncIter_succ, ← ih]
      exact Set.Subset.antisymm (hrule.inflationary hsound)
        ((hrule.sound hsound).trans htrue.ge)
    · exact hM.toFacts_run_succ x ih hs

/-- In a propagation model the reference does not succeed before the depth: a decided sound
state is the set of true facts, at which the synchronous iteration is stationary. The sets
of tokens and of values need not be finite. -/
@[blueprint "lem:is-propagation-depth-le-of-success"
  (statement := /-- In a propagation model (the sets of tokens and of values may be
  infinite), if $\bar s^*_t$ is successful, then $D(x)\le t$. -/)]
theorem IsPropagation.depth_le_of_success [Nonempty ι]
    (hM : IsPropagation M fstar ρ a val) (x : X) {t : ℕ}
    (hs : M.Success x (M.run fstar x t)) : depth (ρ x) (toFacts (M.init x)) ≤ t := by
  /-- Step 1: a successful state is decided and sound, so
  $\Gamma^t=\bar s^*_t=\mathcal T_a$. -/
  have htrue : syncIter (ρ x) (toFacts (M.init x)) t = trueFacts (a x) := by
    rw [← hM.toFacts_run_eq_syncIter x t]
    exact eq_trueFacts_of_decided (hM.toFacts_run_subset x t) ((hM.success_iff x _).mp hs)
  /-- Step 2: $\Gamma^t\subseteq\Gamma^{t+1}\subseteq\mathcal T_a=\Gamma^t$, so the
  iteration is stationary at $t$, and $D(x)$ is the least such time. -/
  refine Nat.sInf_le (Set.Subset.antisymm ?_
    (syncIter_mono (hM.rule x) (hM.init_sound x) t.le_succ))
  rw [htrue]
  exact syncIter_subset_true (hM.rule x) (hM.init_sound x) (t + 1)

/-- In a propagation model the reference trajectory is, from the depth on, a fixed point
of the reference update. -/
@[blueprint "lem:is-propagation-update-run-of-depth-le"
  (statement := /-- In a propagation model with finitely many tokens and values, if
  $D(x)\le t$, then $\bar s^*_t$ is a fixed point of the reference update:
  $F_{f^*}(x,\bar s^*_t)=\bar s^*_t$. -/)]
theorem IsPropagation.update_run_of_depth_le [Finite I] [Finite D] [Nonempty ι]
    (hM : IsPropagation M fstar ρ a val) (x : X) {t : ℕ}
    (ht : depth (ρ x) (toFacts (M.init x)) ≤ t) :
    M.update fstar x (M.run fstar x t) = M.run fstar x t := by
  apply toFacts_injective
  rw [hM.update_eq x _ (hM.toFacts_run_subset x t), hM.toFacts_run_eq_syncIter x t,
    ← syncIter_succ]
  exact (syncIter_succ_eq_iff (hM.rule x) (hM.init_sound x) t).mpr ht

/-- In a propagation model the success time of the reference is the success time of the
propagation model of Theorem `thm:reach` (c) (the family of rules may be empty). -/
@[blueprint "lem:is-propagation-succ-time-eq-prop-time"
  (statement := /-- In a propagation model, the success time $T^*_x$ of the reference is the
  success time of the model that executes $\Gamma$: the first $t$ at which every token
  has one candidate in $\Gamma^t$ ($\infty$ if there is none). -/)]
theorem IsPropagation.succTime_eq_propTime (hM : IsPropagation M fstar ρ a val)
    (x : X) : M.succTime fstar x = propTime (ρ x) (toFacts (M.init x)) := by
  /-- Step 1: for $t\le T^*_x$ we have $\bar s^*_t=\Gamma^t$
  (Lemma~\ref{lem:propagation-run}), so $\bar s^*_t$ is successful if and only if
  $\Gamma^t$ is decided. -/
  have hiff : ∀ t : ℕ, (t : ℕ∞) ≤ M.succTime fstar x →
      (M.Success x (M.run fstar x t) ↔ Decided (syncIter (ρ x) (toFacts (M.init x)) t)) :=
    fun t ht => by rw [hM.success_iff, hM.toFacts_run x t ht]
  refine le_antisymm (le_iInf₂ fun t ht => ?_) ?_
  · /-- Step 2: if $\Gamma^t$ is decided then $T^*_x\le t$: otherwise $t<T^*_x$, and
    $\bar s^*_t$ would be successful by Step 1. -/
    by_contra hlt
    rw [not_le] at hlt
    exact M.lt_succTime_iff.mp hlt ((hiff t hlt.le).mpr ht)
  · /-- Step 3: if $T^*_x=n<\infty$, then $\bar s^*_n$ is successful, so $\Gamma^n$ is
    decided by Step 1, and the first decided iterate is at a time at most $n$. -/
    rcases eq_or_ne (M.succTime fstar x) ⊤ with htop | hne
    · rw [htop]
      exact le_top
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hn]
      exact iInf₂_le n ((hiff n hn.le).mp (M.succTime_le_iff.mp hn.ge))

/-! ## (a) The untied model -/

/-- The state of the untied model after `t` loops depends only on the rules of the loops
before `t`. -/
@[blueprint "lem:local-model-run-untied-eq-of-forall-lt"
  (statement := /-- Let $(f_t)_t$ and $(g_t)_t$ be untied rules. If $f_s=g_s$ for all
  $s<t$, then their trajectories on $x$ coincide at time $t$. -/)]
theorem LocalModel.runUntied_eq_of_forall_lt {A : Type*} (M : LocalModel X I A Sig)
    {f g : ℕ → Sig → A} (x : X) (t : ℕ) (hfg : ∀ s, s < t → f s = g s) :
    M.runUntied f x t = M.runUntied g x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [LocalModel.runUntied, LocalModel.runUntied,
      ih fun s hs => hfg s (hs.trans t.lt_succ_self), hfg t t.lt_succ_self]

/-- In a propagation model the rule `val` leaves every state unchanged. -/
@[blueprint "lem:is-propagation-update-val"
  (statement := /-- In a propagation model, the rule $\mathrm{id}$ that returns the token's
  own value leaves every state unchanged: $F_{\mathrm{id}}(x,\bar s)=\bar s$. -/)]
theorem IsPropagation.update_val (hM : IsPropagation M fstar ρ a val) (x : X)
    (s : I → Set D) : M.update val x s = s :=
  funext fun i => hM.val_type x s i

/-- A loop of the untied model that uses the rule `val` leaves the state unchanged. -/
@[blueprint "lem:is-propagation-run-untied-succ-of-eq-val"
  (statement := /-- In a propagation model, let $\bar s_t$ be the trajectory of untied rules
  $(f_t)_t$ on $x$. If $f_t=\mathrm{id}$, then $\bar s_{t+1}=\bar s_t$. -/)]
theorem IsPropagation.runUntied_succ_of_eq_val (hM : IsPropagation M fstar ρ a val)
    (f : ℕ → Sig → Set D) (x : X) {t : ℕ} (hf : f t = val) :
    M.runUntied f x (t + 1) = M.runUntied f x t := by
  rw [LocalModel.runUntied, hf, hM.update_val, ite_self]

/-- **Theorem `thm:tied` (a), uniform form.** One choice of untied rules, which depends
only on `K`, is consistent with every training set of inputs of depth at most `K`, at
every horizon `H₀`. Its state after `T` layers is the reference state after `min T K`
loops, so it solves no input of depth greater than `K`, for any number of layers `T`. -/
@[blueprint "thm:tied-a-uniform"
  (statement := /-- Let the reference $f^*$ be the synchronous update of a family of
  inflationary and monotone rules. For every $K$ there are untied rules $(\hat f_t)_t$,
  which depend only on $K$, such that (i) $(\hat f_t)_t$ is consistent with every training
  set whose inputs have depth at most $K$, for every horizon $H_0$; (ii) on every input the
  state after $T$ layers is the reference state after $\min(T,K)$ loops,
  $\hat s_T=\bar s^*_{\min(T,K)}$; (iii) no input of depth greater than $K$ is solved, for
  any number of layers $T$. -/)]
theorem untied_fails_uniform [Finite I] [Finite D] [Nonempty ι]
    (hM : IsPropagation M fstar ρ a val) (K : ℕ) :
    ∃ fhat : ℕ → Sig → Set D,
      (∀ (H₀ : ℕ) {n : ℕ} (ω : Fin n → X),
        (∀ j, depth (ρ (ω j)) (toFacts (M.init (ω j))) ≤ K) →
          M.ConsistentUntied fstar H₀ ω fhat) ∧
      (∀ x T, M.runUntied fhat x T = M.run fstar x (min T K)) ∧
      ∀ x, K < depth (ρ x) (toFacts (M.init x)) → ∀ T, ¬ M.Success x (M.runUntied fhat x T) := by
  /-- Step 1: let $\hat f_t=f^*$ for $t<K$ and $\hat f_t=\mathrm{id}$ for $t\ge K$, where
  $\mathrm{id}$ is the rule that returns the token's own value and so changes nothing.
  The choice depends only on $K$. -/
  set fhat : ℕ → Sig → Set D := fun t => if t < K then fstar else val with hfhat
  /-- Step 2 (trajectory): for $t\le K$ only the rules $\hat f_s=f^*$, $s<K$, have been
  used, so $\hat s_t=\bar s^*_t$. -/
  have hpre : ∀ x t, t ≤ K → M.runUntied fhat x t = M.run fstar x t := fun x t ht =>
    M.runUntied_eq_of_forall_lt x t fun s hs => by
      simp only [hfhat, hs.trans_le ht, ite_true]
  /-- Step 3: for $t\ge K$ the rule $\hat f_t=\mathrm{id}$ changes nothing, so
  $\hat s_t=\hat s_K$. Hence $\hat s_T=\bar s^*_{\min(T,K)}$ on every input. -/
  have hpost : ∀ x t, K ≤ t → M.runUntied fhat x t = M.runUntied fhat x K := by
    intro x t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      rw [← ih]
      exact hM.runUntied_succ_of_eq_val fhat x
        (by simp only [hfhat, not_lt.mpr ht, ite_false])
  have hmin : ∀ x T, M.runUntied fhat x T = M.run fstar x (min T K) := by
    intro x T
    rcases le_total T K with h | h
    · rw [min_eq_left h, hpre x T h]
    · rw [min_eq_right h, hpost x T h, hpre x K le_rfl]
  refine ⟨fhat, ?_, hmin, ?_⟩
  · rintro H₀ n ω hω j t σ ⟨-, -, i, rfl⟩
    by_cases htK : t < K
    · simp only [hfhat, htK, ite_true]
    · /-- Step 4 (consistency): at a time $t<K$ there is nothing to prove. Let $t\ge K$. A
      training input has depth at most $K\le t$, so $\bar s^*_t$ is a fixed point of
      $F_{f^*}$: on every type that $\bar s^*_t$ shows, $f^*$ returns the token's own
      value, as $\mathrm{id}$ does. -/
      have hfix := hM.update_run_of_depth_le (ω j) ((hω j).trans (not_lt.mp htK))
      simp only [hfhat, htK, ite_false]
      rw [hM.val_type]
      exact (congrFun hfix i).symm
  · /-- Step 5 (failure): let $D(x)>K$. The state $\hat s_T=\bar s^*_{\min(T,K)}$ is not
    successful: a decided sound state is the set of true facts, where the iteration is
    stationary, so the reference does not succeed before the loop $D(x)>K$. -/
    intro x hx T hT
    rw [hmin x T] at hT
    exact absurd ((hM.depth_le_of_success x hT).trans (min_le_right T K)) (not_le.mpr hx)

/-- **Theorem `thm:tied` (a).** For the untied model there is a choice of rules that is
consistent with the training data and solves no input of depth greater than `K`, for any
number of layers `T`. -/
@[blueprint "thm:tied-a"
  (statement := /-- Let the reference $f^*$ be the synchronous update of a family of
  inflationary and monotone rules, and let all training inputs have depth at most $K$.
  For the untied model there is a choice $(\hat f_t)_t$ consistent with the training data
  that solves no input of depth greater than $K$, for any number of layers $T$. -/)]
theorem untied_fails [Finite I] [Finite D] [Nonempty ι] (hM : IsPropagation M fstar ρ a val)
    (H₀ K : ℕ) {n : ℕ} (ω : Fin n → X)
    (hω : ∀ j, depth (ρ (ω j)) (toFacts (M.init (ω j))) ≤ K) :
    ∃ fhat : ℕ → Sig → Set D, M.ConsistentUntied fstar H₀ ω fhat ∧
      ∀ x, K < depth (ρ x) (toFacts (M.init x)) → ∀ T, ¬ M.Success x (M.runUntied fhat x T) := by
  /-- Step 1: take the rules $(\hat f_t)_t$ of Theorem~\ref{thm:tied-a-uniform}; they are
  consistent with the given training set and solve no input of depth greater than $K$. -/
  obtain ⟨fhat, hcons, -, hfail⟩ := untied_fails_uniform hM K
  exact ⟨fhat, hcons H₀ ω hω, hfail⟩

/-- **Theorem `thm:tied` (a), unsolved fraction, uniform form.** For the rules of the
uniform form, `Q_T(f̂; μ) = Q*_{min T K}(μ) ≥ μ(D(x) > K)` for every distribution `μ` and
every number of layers `T`. -/
@[blueprint "thm:tied-a-uniform-mass"
  (statement := /-- The untied rules $(\hat f_t)_t$ of Theorem~\ref{thm:tied-a-uniform}
  (consistent with every training set of depth at most $K$) satisfy, for every distribution
  $\mu$ and every number of layers $T$,
  $Q_T(\hat f;\mu)=Q^*_{\min(T,K)}(\mu)\ge\mu(D(x)>K)$: more than $K$ layers do not help. -/)]
theorem untied_unsolved_uniform [Finite I] [Finite D] [Nonempty ι] [MeasurableSpace X]
    (hM : IsPropagation M fstar ρ a val) (K : ℕ) :
    ∃ fhat : ℕ → Sig → Set D,
      (∀ (H₀ : ℕ) {n : ℕ} (ω : Fin n → X),
        (∀ j, depth (ρ (ω j)) (toFacts (M.init (ω j))) ≤ K) →
          M.ConsistentUntied fstar H₀ ω fhat) ∧
      ∀ (μ : Measure X) (T : ℕ),
        M.unsolvedUntied fhat μ T = M.unsolved fstar μ (min T K) ∧
          μ {x | K < depth (ρ x) (toFacts (M.init x))} ≤ M.unsolvedUntied fhat μ T := by
  /-- Step 1: take the rules $(\hat f_t)_t$ of Theorem~\ref{thm:tied-a-uniform}. -/
  obtain ⟨fhat, hcons, hrun, hfail⟩ := untied_fails_uniform hM K
  refine ⟨fhat, hcons, fun μ T => ⟨?_, measure_mono fun x hx => ?_⟩⟩
  · /-- Step 2: $\hat s_T=\bar s^*_{\min(T,K)}$, so the untied model has not succeeded
    after $T$ layers if and only if the reference has not succeeded after $\min(T,K)$
    loops: the events $\{T_x>T\}$ and $\{T^*_x>\min(T,K)\}$ coincide. -/
    have hset : {x | (T : ℕ∞) < M.succTimeUntied fhat x}
        = {x | ((min T K : ℕ) : ℕ∞) < M.succTime fstar x} :=
      Set.ext fun x => by
        change (T : ℕ∞) < M.succTimeUntied fhat x
          ↔ ((min T K : ℕ) : ℕ∞) < M.succTime fstar x
        rw [M.lt_succTimeUntied_iff, M.lt_succTime_iff, hrun x T]
    exact congrArg μ hset
  · /-- Step 3: an input with $D(x)>K$ is never solved, so its success time is
    $\infty>T$; the event $\{D(x)>K\}$ is contained in the event $\{T_x>T\}$. -/
    have htop : M.succTimeUntied fhat x = ⊤ :=
      iInf_eq_top.mpr fun t => iInf_eq_top.mpr fun h => absurd h (hfail x hx t)
    change (T : ℕ∞) < M.succTimeUntied fhat x
    rw [htop]
    exact ENat.natCast_lt_top T

/-- **Theorem `thm:tied` (a), unsolved fraction.** For this consistent choice,
`Q_T(f̂; μ) ≥ μ(D(x) > K)` for every distribution `μ` and every number of layers `T`. -/
@[blueprint "thm:tied-a-mass"
  (statement := /-- For this consistent learner, $Q(\hat f;\mu)\ge\mu(D(x)>K)$. -/)]
theorem untied_unsolved_ge [Finite I] [Finite D] [Nonempty ι] [MeasurableSpace X]
    (hM : IsPropagation M fstar ρ a val) (H₀ K : ℕ) {n : ℕ} (ω : Fin n → X)
    (hω : ∀ j, depth (ρ (ω j)) (toFacts (M.init (ω j))) ≤ K) :
    ∃ fhat : ℕ → Sig → Set D, M.ConsistentUntied fstar H₀ ω fhat ∧
      ∀ (μ : Measure X) (T : ℕ),
        μ {x | K < depth (ρ x) (toFacts (M.init x))} ≤ M.unsolvedUntied fhat μ T := by
  /-- Step 1: take the rules $(\hat f_t)_t$ of Theorem~\ref{thm:tied-a-uniform-mass}; they
  are consistent with the given training set, and the bound is the second half of that
  theorem. -/
  obtain ⟨fhat, hcons, hμ⟩ := untied_unsolved_uniform hM K
  exact ⟨fhat, hcons H₀ ω hω, fun μ T => (hμ μ T).2⟩

/-! ## (b) The tied model -/

/-- If the reference solves `x` within `H` loops and `fhat` agrees with the reference on the
types that `x` visits by time `H`, the two trajectories coincide at every time (also after
`H`: both are frozen at the common successful state). -/
@[blueprint "lem:run-eq-of-not-visits-of-succ-time-le"
  (statement := /-- If $T^*_x\le H$ and $x$ does not visit
  $\Delta=\{\sigma:\hat f(\sigma)\neq f^*(\sigma)\}$ by time $H$, then
  $\hat s_t=\bar s^*_t$ for all $t$ (not only for $t\le H$). -/)]
theorem LocalModel.run_eq_of_not_visits_of_succTime_le {A : Type*} (M : LocalModel X I A Sig)
    (fstar fhat : Sig → A) (x : X) {H : ℕ}
    (hcov : ¬ M.Visits fstar x H {σ | fhat σ ≠ fstar σ})
    (hH : M.succTime fstar x ≤ H) (t : ℕ) : M.run fhat x t = M.run fstar x t := by
  /-- Step 1: by the coupling (Lemma~\ref{lem:types-coupling}) the two trajectories
  coincide up to time $H$. -/
  have hle : ∀ s, s ≤ H → M.run fhat x s = M.run fstar x s :=
    M.run_eq_of_not_visits fstar fhat x H hcov
  rcases le_total t H with ht | ht
  · exact hle t ht
  · /-- Step 2: the common state at time $H$ is successful because $T^*_x\le H$, so both
    trajectories are frozen from time $H$ on. -/
    have hs : M.Success x (M.run fstar x H) := M.succTime_le_iff.mp hH
    have hs' : M.Success x (M.run fhat x H) := by
      rw [hle H le_rfl]
      exact hs
    rw [M.run_eq_of_success hs' ht, M.run_eq_of_success hs ht, hle H le_rfl]

/-- The finite-horizon form of Lemma `lem:succ-time-eq-of-forall-not-visits`, for a general
model of local rules: coverage up to a time by which the reference succeeds is enough. -/
@[blueprint "lem:succ-time-eq-of-not-visits-of-le"
  (statement := /-- Let $\hat T_x$ be the success time of $\hat f$, in a general model of
  local rules. If $T^*_x\le H$ and $x$ does not visit
  $\Delta=\{\sigma:\hat f(\sigma)\neq f^*(\sigma)\}$ by time $H$, then
  $\hat T_x=T^*_x$. -/)]
theorem LocalModel.succTime_eq_of_not_visits_of_le {A : Type*} (M : LocalModel X I A Sig)
    (fstar fhat : Sig → A) (x : X) {H : ℕ}
    (hcov : ¬ M.Visits fstar x H {σ | fhat σ ≠ fstar σ})
    (hH : M.succTime fstar x ≤ H) : M.succTime fhat x = M.succTime fstar x := by
  /-- Step 1: the two trajectories coincide at every time
  (Lemma~\ref{lem:run-eq-of-not-visits-of-succ-time-le}). -/
  have hrun : ∀ t, M.runUntied (fun _ => fhat) x t = M.runUntied (fun _ => fstar) x t :=
    M.run_eq_of_not_visits_of_succTime_le fstar fhat x hcov hH
  /-- Step 2: the success time is a function of the trajectory. -/
  unfold LocalModel.succTime LocalModel.succTimeUntied
  simp only [hrun]

/-- **`thm:tied` (b), finite horizon.** If the reference solves `x` within `H` loops and
`fhat` agrees with the reference on the types that `x` visits by time `H`, then `fhat`
succeeds on `x` at the same loop as the reference. -/
@[blueprint "thm:tied-b-horizon"
  (statement := /-- If the reference solves $x$ within $H$ loops ($T^*_x\le H$) and
  $\hat f=f^*$ on the types that $x$ visits by time $H$, then $\hat f$ succeeds on $x$ at
  the same loop as the reference. -/)]
theorem tied_succTime_eq_of_le (M : LocalModel X I (Set D) Sig) (fstar fhat : Sig → Set D)
    (x : X) {H : ℕ} (hcov : ¬ M.Visits fstar x H {σ | fhat σ ≠ fstar σ})
    (hH : M.succTime fstar x ≤ H) :
    M.succTime fhat x = M.succTime fstar x :=
  M.succTime_eq_of_not_visits_of_le fstar fhat x hcov hH

/-- **`thm:tied` (b), depth, finite horizon.** In a propagation model, if the reference
solves `x` and `fhat` agrees with the reference on the types that `x` visits during the
`D(x)` loops, then `fhat` solves `x` in `D(x)` loops. -/
@[blueprint "thm:tied-b-depth-horizon"
  (statement := /-- In a propagation model, if $x$ is solvable and $\hat f=f^*$ on the types
  that $x$ visits during its $D(x)$ loops, then $\hat f$ solves $x$ in $D(x)$ loops. -/)]
theorem tied_succTime_eq_depth_of_visits [Finite I] [Finite D] [Nonempty ι]
    (hM : IsPropagation M fstar ρ a val) (fhat : Sig → Set D) (x : X)
    (hsolv : Solvable (ρ x) (toFacts (M.init x)))
    (hcov : ¬ M.Visits fstar x (depth (ρ x) (toFacts (M.init x))) {σ | fhat σ ≠ fstar σ}) :
    M.succTime fhat x = depth (ρ x) (toFacts (M.init x)) := by
  /-- Step 1: the success time of the reference is that of the synchronous iteration,
  which is $D(x)$ on a solvable input (Theorem~\ref{thm:reach-c-solvable}):
  $T^*_x=D(x)$. -/
  have hstar : M.succTime fstar x = depth (ρ x) (toFacts (M.init x)) := by
    rw [hM.succTime_eq_propTime x, propTime_eq_depth (hM.rule x) (hM.init_sound x) hsolv]
  /-- Step 2: so the reference solves $x$ within $H=D(x)$ loops, and
  Theorem~\ref{thm:tied-b-horizon} with this $H$ gives $\hat T_x=T^*_x=D(x)$. -/
  rw [tied_succTime_eq_of_le M fstar fhat x hcov hstar.le, hstar]

/-- **Theorem `thm:tied` (b), pointwise.** If the tied rule `fhat` agrees with the
reference on all types that the reference trajectory of `x` visits, then `fhat` succeeds on
`x` at the same loop as the reference. -/
@[blueprint "thm:tied-b"
  (statement := /-- For the tied model, if all types visited by the reference trajectory
  of $x$ are covered (that is, $\hat f=f^*$ on them), then $\hat f$ succeeds on $x$ at the
  same loop as the reference. -/)]
theorem tied_succTime_eq (M : LocalModel X I (Set D) Sig) (fstar fhat : Sig → Set D) (x : X)
    (hcov : ∀ H, ¬ M.Visits fstar x H {σ | fhat σ ≠ fstar σ}) :
    M.succTime fhat x = M.succTime fstar x := by
  rcases eq_or_ne (M.succTime fstar x) ⊤ with htop | hne
  · /-- Step 1: let $T^*_x=\infty$. If $\hat f$ succeeded at a loop $t$, the coupling
    (Lemma~\ref{lem:types-coupling}) with $H=t$ would make the reference state at time $t$
    successful. So $\hat T_x=\infty$ as well. -/
    rw [htop]
    by_contra hfin
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp hfin
    have hs : M.Success x (M.run fhat x t) := M.succTime_le_iff.mp ht.ge
    rw [M.run_eq_of_not_visits fstar fhat x t (hcov t) t le_rfl] at hs
    have hle : M.succTime fstar x ≤ t := M.succTime_le_iff.mpr hs
    rw [htop] at hle
    exact absurd hle (not_le.mpr (ENat.natCast_lt_top t))
  · /-- Step 2: let $T^*_x=n<\infty$. The types that $x$ visits by time $n$ are covered,
    so Theorem~\ref{thm:tied-b-horizon} with $H=n$ gives $\hat T_x=T^*_x$. -/
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    exact tied_succTime_eq_of_le M fstar fhat x (hcov n) hn.ge

/-- **Theorem `thm:tied` (b), depth.** In a propagation model, if moreover the reference
solves `x`, then `fhat` solves `x` in `D(x)` loops, whatever the depth. -/
@[blueprint "thm:tied-b-depth"
  (statement := /-- In particular, if all types visited by the reference trajectory of $x$
  are covered and the reference solves $x$, then $\hat f$ solves $x$ in $D(x)$ loops, even
  when $D(x)>K$. -/)]
theorem tied_succTime_eq_depth [Finite I] [Finite D] [Nonempty ι]
    (hM : IsPropagation M fstar ρ a val) (fhat : Sig → Set D) (x : X)
    (hcov : ∀ H, ¬ M.Visits fstar x H {σ | fhat σ ≠ fstar σ})
    (hsolv : Solvable (ρ x) (toFacts (M.init x))) :
    M.succTime fhat x = depth (ρ x) (toFacts (M.init x)) := by
  /-- Step 1: the hypothesis covers in particular the types visited during the $D(x)$
  loops, so this is Theorem~\ref{thm:tied-b-depth-horizon}. -/
  exact tied_succTime_eq_depth_of_visits hM fhat x hsolv (hcov _)

/-- **`thm:tied` (b), population form.** Up to the inputs that visit an uncovered type by
time `H`, the tied rule succeeds at the same loop as the reference on every input that the
reference solves within `H` loops. This refines Theorem `thm:types` (a), which only says
that such inputs are solved within `H` loops. -/
@[blueprint "thm:tied-b-mass"
  (statement := /-- In a general model of local rules, for every distribution $\mu$ and
  every $H$,
  $\mu\{x:T^*_x\le H,\ \hat T_x\neq T^*_x\}\le\Pr_{x\sim\mu}\bigl(x\text{ visits }\Delta
  \text{ by time }H\bigr)$, where $\Delta=\{\sigma:\hat f(\sigma)\neq f^*(\sigma)\}$: up to
  the inputs that visit an uncovered type by time $H$, the tied rule succeeds at the same
  loop as the reference on every input that the reference solves within $H$ loops. -/)]
theorem tied_measure_succTime_ne_le {A : Type*} [MeasurableSpace X]
    (M : LocalModel X I A Sig) (fstar fhat : Sig → A) (μ : Measure X) (H : ℕ) :
    μ {x | M.succTime fstar x ≤ H ∧ M.succTime fhat x ≠ M.succTime fstar x}
      ≤ μ {x | M.Visits fstar x H {σ | fhat σ ≠ fstar σ}} := by
  /-- Step 1: by Lemma~\ref{lem:succ-time-eq-of-not-visits-of-le}, an input with
  $T^*_x\le H$ and $\hat T_x\neq T^*_x$ visits $\Delta$ by time $H$; the measure is
  monotone. -/
  refine measure_mono fun x hx => ?_
  by_contra hv
  exact hx.2 (M.succTime_eq_of_not_visits_of_le fstar fhat x hv hx.1)

/-- **`thm:tied` (b), depth, population form.** In a propagation model, up to the inputs
that visit an uncovered type during their `D(x)` loops, the tied rule solves every solvable
input in `D(x)` loops. No horizon appears. -/
@[blueprint "thm:tied-b-depth-mass"
  (statement := /-- In a propagation model, for every distribution $\mu$,
  $\mu\{x\in\mathcal C_{\mathcal R}:\hat T_x\neq D(x)\}\le\Pr_{x\sim\mu}\bigl(x\text{ visits
  }\Delta\text{ during its }D(x)\text{ loops}\bigr)$, where
  $\Delta=\{\sigma:\hat f(\sigma)\neq f^*(\sigma)\}$. -/)]
theorem tied_measure_succTime_ne_depth_le [Finite I] [Finite D] [Nonempty ι]
    [MeasurableSpace X] (hM : IsPropagation M fstar ρ a val) (fhat : Sig → Set D)
    (μ : Measure X) :
    μ {x | Solvable (ρ x) (toFacts (M.init x)) ∧
        M.succTime fhat x ≠ depth (ρ x) (toFacts (M.init x))}
      ≤ μ {x | M.Visits fstar x (depth (ρ x) (toFacts (M.init x)))
          {σ | fhat σ ≠ fstar σ}} := by
  /-- Step 1: by Theorem~\ref{thm:tied-b-depth-horizon}, a solvable input with
  $\hat T_x\neq D(x)$ visits $\Delta$ during its $D(x)$ loops; the measure is monotone. -/
  refine measure_mono fun x hx => ?_
  by_contra hv
  exact hx.2 (tied_succTime_eq_depth_of_visits hM fhat x hx.1 hv)

/-- **`thm:types` (b) and `thm:tied` (b) together.** With probability at least
`1 - (L̄ / p) e^{-pn}` over the training inputs, every consistent tied rule solves, in
`D(x)` loops, every solvable input `x` (of any depth) that visits only types of `Σ_p`
during its `D(x)` loops. -/
@[blueprint "thm:tied-b-coverage"
  (statement := /-- In a propagation model, let the training data be $n$ independent inputs
  from $\mu_{\mathrm e}$ with their reference trajectories up to time $H_0$, and let
  $p>0$. With probability at least $1-(\bar L/p)\,e^{-pn}$, every consistent rule $\hat f$
  solves in $D(x)$ loops every solvable input $x$, of any depth, that visits only types of
  $\Sigma_p$ during its $D(x)$ loops. -/)]
theorem tied_coverage_depth [Finite I] [Finite D] [Nonempty ι] [MeasurableSpace X]
    (hM : IsPropagation M fstar ρ a val) (μe : Measure X) [IsProbabilityMeasure μe]
    (H₀ n : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hmeas : ∀ σ, MeasurableSet {x | M.Visits fstar x H₀ {σ}}) :
    1 - M.meanTypes fstar μe H₀ / ENNReal.ofReal p * ENNReal.ofReal (Real.exp (-(p * n)))
      ≤ (Measure.pi fun _ : Fin n => μe)
          {ω | ∀ fhat : Sig → Set D, M.Consistent fstar H₀ ω fhat →
            ∀ x, Solvable (ρ x) (toFacts (M.init x)) →
              ¬ M.Visits fstar x (depth (ρ x) (toFacts (M.init x)))
                (M.frequentTypes fstar μe H₀ (ENNReal.ofReal p))ᶜ →
              M.succTime fhat x = depth (ρ x) (toFacts (M.init x))} := by
  /-- Step 1: on the event of Theorem~\ref{thm:types-b}, a consistent rule agrees with
  $f^*$ on $\Sigma_p$, so $\Delta\subseteq\Sigma\setminus\Sigma_p$: an input that visits
  only types of $\Sigma_p$ during its $D(x)$ loops does not visit $\Delta$, and
  Theorem~\ref{thm:tied-b-depth-horizon} applies. -/
  have hsub : {ω : Fin n → X | ∀ fhat : Sig → Set D, M.Consistent fstar H₀ ω fhat →
      ∀ σ ∈ M.frequentTypes fstar μe H₀ (ENNReal.ofReal p), fhat σ = fstar σ}
      ⊆ {ω | ∀ fhat : Sig → Set D, M.Consistent fstar H₀ ω fhat →
        ∀ x, Solvable (ρ x) (toFacts (M.init x)) →
          ¬ M.Visits fstar x (depth (ρ x) (toFacts (M.init x)))
            (M.frequentTypes fstar μe H₀ (ENNReal.ofReal p))ᶜ →
          M.succTime fhat x = depth (ρ x) (toFacts (M.init x))} :=
    fun ω hω fhat hcons x hsolv hv =>
      tied_succTime_eq_depth_of_visits hM fhat x hsolv fun hΔ =>
        hv (hΔ.mono fun σ hσ hmem => hσ (hω fhat hcons σ hmem))
  /-- Step 2: apply Theorem~\ref{thm:types-b} and monotonicity of the measure. -/
  exact (M.coverage fstar μe H₀ n hp0 hmeas).trans (measure_mono hsub)

end LoopTransformer
