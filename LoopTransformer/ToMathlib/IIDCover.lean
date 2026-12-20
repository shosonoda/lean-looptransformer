import Mathlib
import Architect

/-!
# Hitting probabilities of i.i.d. samples

General-purpose lemmas on the product measure `Measure.pi fun _ : ι => q` (the law of an
i.i.d. sample of size `|ι|` from `q`).

* `pi_forall_notMem`: the probability that no sample point falls into `s` is `q(sᶜ) ^ |ι|`.
* `pi_forall_notMem_le_exp`: if `q s ≥ p`, this probability is at most `exp (-|ι| p)`.

The module depends on Mathlib only.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LoopTransformer

variable {Z : Type*} [MeasurableSpace Z] {ι : Type*} [Fintype ι]

@[blueprint "lem:pi-forall-not-mem"
  (statement := /-- For a $\sigma$-finite measure $q$ and a set $s$, the product measure
    $q^{\otimes n}$ of the set of samples $(\omega_1,\dots,\omega_n)$ none of whose points
    lies in $s$ is $q(s^c)^n$. -/)]
theorem pi_forall_notMem (q : Measure Z) [SigmaFinite q] (s : Set Z) :
    (Measure.pi fun _ : ι => q) {ω | ∀ i, ω i ∉ s} = q sᶜ ^ Fintype.card ι := by
  have hset : {ω : ι → Z | ∀ i, ω i ∉ s} = Set.pi univ fun _ => sᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_univ_pi, mem_compl_iff]
  rw [hset, Measure.pi_pi, Finset.prod_const, Finset.card_univ]

@[blueprint "lem:pi-forall-not-mem-le-exp"
  (statement := /-- \emph{Miss probability.} Let $q$ be a probability measure and $s$ a
    measurable set with $q(s)\ge p$. The probability that none of $n$ i.i.d.\ samples from
    $q$ falls into $s$ is at most $(1-p)^n\le e^{-np}$. -/)]
theorem pi_forall_notMem_le_exp (q : Measure Z) [IsProbabilityMeasure q] {s : Set Z}
    (hs : MeasurableSet s) {p : ℝ} (hp : ENNReal.ofReal p ≤ q s) :
    (Measure.pi fun _ : ι => q) {ω | ∀ i, ω i ∉ s}
      ≤ ENNReal.ofReal (Real.exp (-(Fintype.card ι * p))) := by
  /-- Step 1: $q(s^c)=1-q(s)\le 1-p\le e^{-p}$. -/
  have h1 : q sᶜ ≤ ENNReal.ofReal (Real.exp (-p)) := by
    rw [prob_compl_eq_one_sub hs]
    calc 1 - q s ≤ 1 - ENNReal.ofReal p := tsub_le_tsub_left hp 1
      _ ≤ ENNReal.ofReal (1 - p) := by
          rw [tsub_le_iff_right]
          calc (1 : ℝ≥0∞) = ENNReal.ofReal (1 - p + p) := by
                rw [sub_add_cancel, ENNReal.ofReal_one]
            _ ≤ ENNReal.ofReal (1 - p) + ENNReal.ofReal p := ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal (Real.exp (-p)) :=
          ENNReal.ofReal_le_ofReal (Real.one_sub_le_exp_neg p)
  /-- Step 2: by independence the miss probability is $q(s^c)^n\le (e^{-p})^n=e^{-np}$. -/
  rw [pi_forall_notMem]
  calc q sᶜ ^ Fintype.card ι
      ≤ ENNReal.ofReal (Real.exp (-p)) ^ Fintype.card ι := pow_le_pow_left' h1 _
    _ = ENNReal.ofReal (Real.exp (-(Fintype.card ι * p))) := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_neg]

end LoopTransformer
