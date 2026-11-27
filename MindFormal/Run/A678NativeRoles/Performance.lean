import MindFormal.Tools.A678NativeRoles.FinitePerformance
import MindFormal.Run.A678NativeRoles.Protocol

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeRoles
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type*} {N n : A → ℕ} {V Λ : A → Type*}

abbrev Deliveries (A : Type*) (n : A → ℕ) := ℝ≥0 → (a : A) → Fin (n a) → ℝ

/-- A declared linear scoring of actual primary deliveries. The functional
may integrate the received stream over the actual encounter duration. The
same coefficients are used in both comparisons, including training and costs.
Negative scoring coefficients price positive delivered cost components.
Measurability and boundedness are required of the actual return random
variable, not of an integral on every arbitrary function-valued record. -/
structure PrimaryReturn (A : Type*) (N n : A → ℕ) (V Λ : A → Type*) where
  linear : WithTop ℝ≥0 → Deliveries A n →ₗ[ℝ] ℝ
  bound : ℝ
  nonneg : 0 ≤ bound

namespace PrimaryReturn
variable (S : PrimaryReturn A N n V Λ)

/-- The scalar mark is computed from actual primary deliveries below. -/
def mark (_S : PrimaryReturn A N n V Λ) (r : OfferRecord A N n V Λ ℝ) : ℝ := r.2.2.2

/-- A bounded scoring extension, equal to the linear actual return on the
printed bounded native returns. No state, physical input or writer is clipped. -/
def read (r : OfferRecord A N n V Λ ℝ) : ℝ :=
  max (-S.bound) (min S.bound (S.mark r))

theorem mark_measurable : Measurable S.mark := by unfold mark; fun_prop

theorem read_measurable : Measurable S.read :=
  measurable_const.max (measurable_const.min S.mark_measurable)

theorem read_bound (r : OfferRecord A N n V Λ ℝ) : ‖S.read r‖ ≤ S.bound := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith [S.nonneg]) (min_le_left _ _)⟩

theorem read_eq {r : OfferRecord A N n V Λ ℝ} (h : ‖S.mark r‖ ≤ S.bound) :
    S.read r = S.mark r := by
  rw [Real.norm_eq_abs, abs_le] at h
  simp only [read, min_eq_right h.2, max_eq_right h.1]

def bounded : FinitePerformance.Read (OfferRecord A N n V Λ ℝ) :=
  ⟨S.read, S.read_measurable, S.bound, S.nonneg, S.read_bound⟩

end PrimaryReturn

/-- Forget the extrinsic scoring mark, preserving every native field. -/
def unscore (r : OfferRecord A N n V Λ ℝ) : OfferRecord A N n V Λ Unit :=
  (r.1, (r.2.1, (r.2.2.1, ())))

theorem unscore_measurable : Measurable (unscore (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ)) := by unfold unscore; fun_prop

variable {Ω J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : Protocol (Ω := Ω) (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (X := X))

/-- The native reward map already restricts to the instance's primary
channels. It may be nonlinear; only the external scoring of its delivered
kind vector is linear. Every kind, including positive cost kinds, remains. -/
def PrimaryReturn.raw (S : PrimaryReturn A N n V Λ)
    (r : OfferRecord A N n V Λ Unit) : ℝ :=
  S.linear r.1.1 (fun t a b ↦ (E.observed.member a).drift.reward (r.2.1 t a) b)

def actualRecord (ω : Ω) : OfferRecord A N n V Λ Unit :=
  E.observed.offerRecord p.entry p.exit (fun _ ↦ ()) p.entryBefore p.deadlineClosed ω

theorem actualRecord_measurable : Measurable (actualRecord E p) :=
  E.observed.measurable_offerRecord p.entry_measurable p.exit_measurable
    measurable_const p.entryBefore p.deadlineClosed

/-- These are precisely the printed bounded actual return holds. -/
structure ActualReturn (S : PrimaryReturn A N n V Λ) : Prop where
  measurable : Measurable (fun ω ↦ S.raw E (actualRecord E p ω))
  bound : ∀ᵐ ω ∂μ, ‖S.raw E (actualRecord E p ω)‖ ≤ S.bound

def scoredRecord (S : PrimaryReturn A N n V Λ) (ω : Ω) : OfferRecord A N n V Λ ℝ :=
  E.observed.offerRecord p.entry p.exit (fun ω ↦ S.raw E (actualRecord E p ω))
    p.entryBefore p.deadlineClosed ω

theorem scoredRecord_measurable (S : PrimaryReturn A N n V Λ)
    (hs : Measurable (fun ω ↦ S.raw E (actualRecord E p ω))) : Measurable (scoredRecord E p S) :=
  E.observed.measurable_offerRecord p.entry_measurable p.exit_measurable hs _ _

/-- The scoring mark is added by the installed native marked-record
construction, using the actual return, never a proposed reward distribution. -/
def scoredKernel (S : PrimaryReturn A N n V Λ) : Kernel X (OfferRecord A N n V Λ ℝ) :=
  E.observed.offerKernel (Classical.choice E.observed.exists_inputCoding)
    p.enter p.entry p.exit (fun ω ↦ S.raw E (actualRecord E p ω)) p.entryBefore p.deadlineClosed

instance scoredKernel_markov (S : PrimaryReturn A N n V Λ) : IsMarkovKernel (scoredKernel E p S) :=
  E.observed.offerKernel_probability _ _ _ _ _ _ _

def enteringLaw : Measure X := μ.map p.enter

instance enteringLaw_probability : IsProbabilityMeasure (enteringLaw p (μ := μ)) := by
  unfold enteringLaw
  infer_instance

theorem scored_joint (S : PrimaryReturn A N n V Λ)
    (hs : Measurable (fun ω ↦ S.raw E (actualRecord E p ω))) :
    enteringLaw p (μ := μ) ⊗ₘ scoredKernel E p S =
      μ.map (fun ω ↦ (p.enter ω, scoredRecord E p S ω)) :=
  E.observed.offerKernel_jointlaw _ p.enter_measurable p.entry_measurable p.exit_measurable hs _ _

def retainScored : X × OfferRecord A N n V Λ ℝ → X :=
  fun z ↦ p.retain (z.1, unscore z.2)

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
theorem retainScored_measurable : Measurable (retainScored p) :=
  p.retain_measurable.comp (measurable_fst.prodMk (unscore_measurable.comp measurable_snd))

def scoredTransition (S : PrimaryReturn A N n V Λ) : Kernel X X :=
  (Kernel.id ×ₖ scoredKernel E p S).map (retainScored p)

instance scoredTransition_markov (S : PrimaryReturn A N n V Λ) :
    IsMarkovKernel (scoredTransition E p S) :=
  Kernel.IsMarkovKernel.map _ (retainScored_measurable p)

/-- The full state marginal is computed from the native joint law. It keeps
the prior history; the score mark changes no native path or history update. -/
theorem transition_actual (S : PrimaryReturn A N n V Λ)
    (hs : Measurable (fun ω ↦ S.raw E (actualRecord E p ω))) :
    scoredTransition E p S ∘ₘ enteringLaw p (μ := μ) =
      μ.map (fun ω ↦ p.retain (p.enter ω, actualRecord E p ω)) := by
  unfold scoredTransition
  rw [← Measure.map_comp _ _ (retainScored_measurable p),
    ← Measure.compProd_eq_comp_prod, scored_joint E p S hs,
    Measure.map_map (retainScored_measurable p)
      (p.enter_measurable.prodMk (scoredRecord_measurable E p S hs))]
  rfl

def expectedReturn (S : PrimaryReturn A N n V Λ) : FinitePerformance.Read X where
  fn x := ∫ r, S.read r ∂scoredKernel E p S x
  measurable := S.read_measurable.stronglyMeasurable.integral_kernel.measurable
  bound := S.bound
  nonneg := S.nonneg
  norm_le x := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := scoredKernel E p S x)
        (Filter.Eventually.of_forall S.read_bound)

theorem recordLaw (S : PrimaryReturn A N n V Λ)
    (hs : Measurable (fun ω ↦ S.raw E (actualRecord E p ω))) :
    scoredKernel E p S ∘ₘ enteringLaw p (μ := μ) = μ.map (scoredRecord E p S) := by
  rw [← Measure.snd_compProd, scored_joint E p S hs, Measure.snd,
    Measure.map_map measurable_snd
      (p.enter_measurable.prodMk (scoredRecord_measurable E p S hs))]
  rfl

theorem actual_return (S : PrimaryReturn A N n V Λ) (h : ActualReturn E p S) :
    (∫ ω, S.raw E (actualRecord E p ω) ∂μ) =
      ∫ x, expectedReturn E p S x ∂enteringLaw p (μ := μ) := by
  have he : (fun ω ↦ S.raw E (actualRecord E p ω)) =ᵐ[μ]
      fun ω ↦ S.read (scoredRecord E p S ω) :=
    h.bound.mono fun ω hb ↦ (S.read_eq (r := scoredRecord E p S ω) hb).symm
  rw [integral_congr_ae he, ← integral_map (scoredRecord_measurable E p S h.measurable).aemeasurable
    S.read_measurable.aestronglyMeasurable, ← recordLaw E p S h.measurable,
    Measure.comp_eq_comp_const_apply]
  exact Kernel.integral_comp (S.bounded.integrable _)

theorem conditional_return (S : PrimaryReturn A N n V Λ) (h : ActualReturn E p S) :
    μ[fun ω ↦ S.raw E (actualRecord E p ω) | MeasurableSpace.comap p.enter inferInstance] =ᵐ[μ]
      fun ω ↦ expectedReturn E p S (p.enter ω) := by
  have he : (fun ω ↦ S.raw E (actualRecord E p ω)) =ᵐ[μ]
      fun ω ↦ S.read (scoredRecord E p S ω) :=
    h.bound.mono fun ω hb ↦ (S.read_eq (r := scoredRecord E p S ω) hb).symm
  apply (condExp_congr_ae he).trans
  exact E.observed.offerKernel_conditional_bounded _ p.enter_measurable
    p.entry_measurable p.exit_measurable h.measurable p.entryBefore p.deadlineClosed
    S.read S.read_measurable S.read_bound

variable (q : ℕ → Protocol (Ω := Ω) (A := A) (N := N) (n := n)
  (V := V) (Λ := Λ) (X := X))

theorem forward (S : ℕ → PrimaryReturn A N n V Λ) (j : ℕ)
    (hs : Measurable (fun ω ↦ (S j).raw E (actualRecord E (q j) ω)))
    (successive : (q (j+1)).enter =ᵐ[μ]
      fun ω ↦ (q j).retain ((q j).enter ω, actualRecord E (q j) ω)) :
    scoredTransition E (q j) (S j) ∘ₘ enteringLaw (q j) (μ := μ) =
      enteringLaw (q (j+1)) (μ := μ) := by
  rw [transition_actual E (q j) (S j) hs]
  exact Measure.map_congr successive.symm

def actualTotal (S : ℕ → PrimaryReturn A N n V Λ) (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K, ∫ ω, (S j).raw E (actualRecord E (q j) ω) ∂μ

theorem actualTotal_eq (S : ℕ → PrimaryReturn A N n V Λ) (K : ℕ)
    (h : ∀ j < K, ActualReturn E (q j) (S j)) :
    actualTotal E q S K = FinitePerformance.total (fun j ↦ enteringLaw (q j) (μ := μ))
      (fun j ↦ expectedReturn E (q j) (S j)) K := by
  apply Finset.sum_congr rfl
  intro j hj
  exact actual_return E (q j) (S j) (h j (Finset.mem_range.mp hj))

variable {Ω' J' : Type*} [mΩ' : MeasurableSpace Ω']
  {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {ℱ' : Filtration ℝ≥0 mΩ'}
  {B' : J' → ℝ≥0 → Ω' → ℝ} {hB' : BrownianFiltration μ' ℱ' B'}

/-- MY1.2 on two arbitrary supplied native grounds, with common scoring. -/
theorem finite_difference
    (E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB')
    (q' : ℕ → Protocol (Ω := Ω') (A := A) (N := N) (n := n)
      (V := V) (Λ := Λ) (X := X)) (S : ℕ → PrimaryReturn A N n V Λ) (K : ℕ)
    (h : ∀ j < K, ActualReturn E (q j) (S j))
    (h' : ∀ j < K, ActualReturn E' (q' j) (S j))
    (successive : ∀ j < K, (q (j+1)).enter =ᵐ[μ]
      fun ω ↦ (q j).retain ((q j).enter ω, actualRecord E (q j) ω))
    (successive' : ∀ j < K, (q' (j+1)).enter =ᵐ[μ']
      fun ω ↦ (q' j).retain ((q' j).enter ω, actualRecord E' (q' j) ω)) :
    let P := fun j ↦ scoredTransition E (q j) (S j)
    let Q := fun j ↦ scoredTransition E' (q' j) (S j)
    let g := fun j ↦ expectedReturn E (q j) (S j)
    let h := fun j ↦ expectedReturn E' (q' j) (S j)
    actualTotal E' q' S K - actualTotal E q S K =
      ((∫ x, FinitePerformance.value P g K 0 x ∂enteringLaw (q' 0) (μ := μ')) -
        (∫ x, FinitePerformance.value P g K 0 x ∂enteringLaw (q 0) (μ := μ))) +
      ∑ j ∈ Finset.range K, ∫ x, FinitePerformance.correction P Q g h K j x
        ∂enteringLaw (q' j) (μ := μ') := by
  dsimp only
  rw [actualTotal_eq E q S K h, actualTotal_eq E' q' S K h']
  exact FinitePerformance.difference _ _ _ _ _ _ K
    (fun j hj ↦ forward E q S j (h j hj).measurable (successive j hj))
    (fun j hj ↦ forward E' q' S j (h' j hj).measurable (successive' j hj))

/-- One continuing rule has one computed full-state kernel family. An
initial learned model changes the propagated initial law, not that family. -/
theorem common_initial_performance (S : ℕ → PrimaryReturn A N n V Λ)
    (ζC ζL : Measure X) [IsProbabilityMeasure ζC] [IsProbabilityMeasure ζL] (K : ℕ) :
    let P := fun j ↦ scoredTransition E (q j) (S j)
    let g := fun j ↦ expectedReturn E (q j) (S j)
    FinitePerformance.total (FinitePerformance.propagate P ζL) g K -
      FinitePerformance.total (FinitePerformance.propagate P ζC) g K =
      (∫ x, FinitePerformance.value P g K 0 x ∂ζL) -
        (∫ x, FinitePerformance.value P g K 0 x ∂ζC) := by
  exact FinitePerformance.common_rule _ _ _ _ K (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end
end MindFormal.A678NativeRoles
