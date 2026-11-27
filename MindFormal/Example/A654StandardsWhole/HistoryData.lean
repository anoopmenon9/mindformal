import MindFormal.Example.ReadWitness
import MindFormal.Run.A617Judgment.PreparedNative

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole.History
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped BigOperators NNReal
attribute [local instance] Classical.propDecidable Classical.decEq

/-- One content suffices for the episode countercases. The trace rate,
signed residue and entering activity are the declared interventions.
Both II terms, two III rates, moving gain, positive original innovations,
focus and strict-past act returns are retained. -/
def data (rateParam k x : ℚ) : RationalMind 1 2 Unit Unit Unit where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1 / 10
  β := 1 / 2
  η := fun b ↦ (b.val + 1) * ReadWitness.slow
  τ := fun _ ↦ 1
  rate := fun _ ↦ rateParam
  driveInput := 1
  driveFocus := ReadWitness.slow
  residue := fun _ ↦ k
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1 / 100
  response := fun b c ↦ if b=c then 1 else 0
  gainFloor := ReadWitness.slow
  gainWeight := fun _ _ ↦ ReadWitness.slow
  gainCap := 1
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 0
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun b _ ↦ if b=0 then 1 else -1
  outputs := fun _ ↦ true
  awarenessBar := 1 / 2
  attentionBar := 0
  actionBar := 1 / 5
  pause := fun _ ↦ 20
  loading := fun c _ ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => 1
  start := fun c ↦ match c with
    | .inr (.inl _) => x
    | .inr (.inr (.inr _)) => 10
    | _ => 0
  schedule := []

theorem admissible {rateParam k x : ℚ} (hrateParam : 0 < rateParam) :
    (data rateParam k x).Admissible := by
  constructor <;> (try dsimp only [data]) <;> first
    | exact fun _ ↦ hrateParam
    | exact fun _ _ _ ↦ Subsingleton.elim _ _
    | decide +kernel

def mind {rateParam : ℚ} (hrateParam : 0 < rateParam) (k x : ℚ) :=
  (data rateParam k x).toInstance (admissible hrateParam) (1 / 1000000000000000)

def constantNoise {rateParam : ℚ} (hrateParam : 0 < rateParam) (k x : ℚ) :
    ConstantInstanceNoise (mind hrateParam k x) where
  matrix c j := (1 / 1000000000000000 : ℝ) * (data rateParam k x).loading c j
  constant _ := rfl

def prepared (x : ℚ) (hx : 0 ≤ x) : PhysicalState 1 2 Unit Unit :=
  ⟨fun c ↦ ((data 1 0 x).start c : ℝ), by
    constructor
    · intro i; norm_num [data, mindActivity]; exact_mod_cast hx
    · intro i l; norm_num [data, mindTrace]⟩

def returned (u : ℚ) (h : FiniteActionHistory (Fin 1)) : Fin 1 → ℝ :=
  fun _ ↦ (u : ℝ) + if (h.val 0).2=Sum.inr () then 0 else (ReadWitness.slow : ℝ)

theorem returned_measurable (u : ℚ) : Measurable (returned u) := by
  apply Measurable.of_eval
  intro i
  apply measurable_const.add
  apply Measurable.ite _ measurable_const measurable_const
  exact (((measurable_pi_apply 0).comp measurable_subtype_coe).snd
    (measurableSet_singleton (Sum.inr ())))

theorem returned_bounds (u : ℚ) (h : FiniteActionHistory (Fin 1)) (i : Fin 1) :
    (u : ℝ) ≤ returned u h i ∧ returned u h i ≤ (u : ℝ) + ReadWitness.slow := by
  unfold returned
  split_ifs <;> norm_num [ReadWitness.slow]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}

def world {rateParam : ℚ} (hrateParam : 0 < rateParam) (k x u : ℚ) (hu : 0 ≤ u) :
    PrimitiveWorld μ ℱ (fun _ : Unit ↦ (mind hrateParam k x).sensed) where
  emit _ h _ _ := returned u (h ())
  joint := by
    apply Measurable.of_eval
    intro a
    exact (returned_measurable u).comp (actionPast_measurable.comp
      ((measurable_coe_nnreal_real.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply ()).comp measurable_snd.fst))))
  progressive t := by
    let : MeasurableSpace Ω := ℱ t
    apply Measurable.of_eval
    intro a
    exact (returned_measurable u).comp (actionPast_measurable.comp
      ((measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
        (measurable_subtype_coe.comp ((measurable_pi_apply ()).comp measurable_snd.fst))))
  common_bound := .of_forall fun _ h _ ↦ ⟨(u : ℝ)+1, by positivity, fun t _ ↦ by
    apply (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ)+1)).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ)+1)).mpr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg ((returned_bounds u _ i).1.trans'
      (by exact_mod_cast hu))]
    exact (returned_bounds u _ i).2.trans (by norm_num [ReadWitness.slow])⟩
  nonnegative _ _ _ _ i := by
    change (0 : ℝ) ≤ returned u _ i
    exact (returned_bounds u _ i).1.trans' (by exact_mod_cast hu)
  off_sensed _ _ _ _ _ hi := False.elim (hi (Finset.mem_univ _))

def group {rateParam : ℚ} (hrateParam : 0 < rateParam) (k x u : ℚ) (hx : 0 ≤ x) (hu : 0 ≤ u) :
    PrimitiveGroup μ ℱ Unit (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit) Unit where
  member _ := mind hrateParam k x
  admission _ := hsAdmissionOfConstant
    ((data rateParam k x).admission (admissible hrateParam) (by norm_num))
    (constantNoise hrateParam k x)
  start _ _ := (prepared x hx).val
  start_measurable _ := stronglyMeasurable_const
  start_physical _ := .of_forall fun _ ↦ (prepared x hx).property
  release _ _ _ := 0
  release_measurable _ := measurable_const
  pulseRemaining _ _ _ := 0
  pulse_measurable _ := measurable_const
  world := world hrateParam k x u hu

theorem mechanisms {rateParam : ℚ} (hrateParam : 0 < rateParam) (k x : ℚ) :
    (mind hrateParam k x).gain (fun _ _ ↦ 0) < (mind hrateParam k x).gain (fun _ _ ↦ 1) ∧
    (mind hrateParam k x).η 0 < (mind hrateParam k x).η 1 ∧
    (mind hrateParam k x).drive 0 0 0 < (mind hrateParam k x).drive 0 1 0 ∧
    (∀ z i, 0 < (mind hrateParam k x).amplitude z (.inr (.inl i)) ()) ∧
    (∀ z i j, 0 < (mind hrateParam k x).amplitude z (.inl (i,j)) ()) ∧
    (∀ z i b, 0 < (mind hrateParam k x).amplitude z (.inr (.inr (.inl (i,b,())))) ()) := by
  norm_num [mind, RationalMind.toInstance, data, ReadWitness.slow, Fin.sum_univ_succ]

end
end MindFormal.A654StandardsWhole.History
