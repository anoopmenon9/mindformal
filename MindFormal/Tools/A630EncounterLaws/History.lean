import MindFormal.Tools.A630EncounterLaws.Kernels

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory Page
open scoped BigOperators

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A retained state together with all earlier encounter records. The
kernel may depend on this entire history, including adaptive calendars. -/
abbrev Recorded (X Y : Type*) := X × (ℕ → Unit ⊕ Y)

def appendRecord (n : ℕ) (p : Recorded X Y × (X × Y)) : Recorded X Y :=
  (p.2.1,Function.update p.1.2 n (Sum.inr p.2.2))

theorem appendRecord_measurable (n : ℕ) :
    Measurable (appendRecord (X:=X) (Y:=Y) n) := by
  apply Measurable.prodMk (by fun_prop)
  apply Measurable.of_eval
  intro k
  by_cases hk : k=n
  · subst k
    simpa only [appendRecord,Function.update_self,Function.comp_def] using
      (measurable_inr.comp (measurable_snd.comp measurable_snd))
  · simpa only [appendRecord,Function.update_of_ne hk,Function.comp_def] using
      ((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst))

def recordStep (K : Kernel (Recorded X Y) (X × Y)) (n : ℕ) :
    Kernel (Recorded X Y) (Recorded X Y) :=
  (Kernel.id ×ₖ K).map (appendRecord n)

instance recordStep_markov (K : Kernel (Recorded X Y) (X × Y)) [IsMarkovKernel K]
    (n : ℕ) : IsMarkovKernel (recordStep K n) :=
  Kernel.IsMarkovKernel.map _ (appendRecord_measurable n)

theorem recordStep_apply (K : Kernel (Recorded X Y) (X × Y)) [IsMarkovKernel K]
    (n : ℕ) (h : Recorded X Y) :
    recordStep K n h=(K h).map (fun r ↦ appendRecord n (h,r)) := by
  have hm : Measurable (fun r ↦ appendRecord n (h,r)) :=
    (appendRecord_measurable n).comp (measurable_const.prodMk measurable_id)
  ext s hs
  rw [recordStep,Kernel.map_apply' _ (appendRecord_measurable n) _ hs,
    Kernel.id_prod_apply' _ _ ((appendRecord_measurable n) hs),Measure.map_apply hm hs]
  rfl

/-- Uniform discrepancies of complete next-state/mark kernels control
the distribution of the entire finite history. Every record is appended
without discarding earlier marks; no independence or maximal-coupling
existence hypothesis is needed. -/
theorem complete_history_tv (K L : ℕ → Kernel (Recorded X Y) (X × Y))
    [∀ n, IsMarkovKernel (K n)] [∀ n, IsMarkovKernel (L n)]
    (initial : Measure (Recorded X Y)) [IsProbabilityMeasure initial]
    (ε : ℕ → ℝ) (rows : ∀ n h, totalVariation (K n h) (L n h) ≤ ε n) (R : ℕ) :
    totalVariation (evolving (fun n ↦ recordStep (K n) n) initial R)
      (evolving (fun n ↦ recordStep (L n) n) initial R) ≤ ∑ n ∈ Finset.range R, ε n := by
  apply history_tv
  intro n h
  rw [recordStep_apply,recordStep_apply]
  exact (map_tv _ _ (fun r ↦ appendRecord n (h,r))
    ((appendRecord_measurable n).comp (measurable_const.prodMk measurable_id))).trans (rows n h)

end
end MindFormal.A630EncounterLaws
