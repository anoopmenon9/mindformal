import MindFormal.Equations.RationalMind
import MindFormal.Run.ComparisonRace
import MindFormal.Run.HomogeneousActWorld
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-! UO1.11/RM1.18: rational data and the original constructed-world interface
for the prepared witness family. All checks concern coefficients, never a run. -/
namespace MindFormal.ReadWitness
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- The small positive coefficient shared by gain, focus and value learning. -/
def slow : ℚ := 1 / 1000000000000

/-- Four contents and two unequal-rate value elements. Parameters are the
primitive floor, offset, awareness bar, prepared links/values and the output
protocol. The two output modes serve consequence and race reads respectively. -/
def data (σ g α : ℚ) (W : Fin 4 → Fin 4 → ℚ) (v : Fin 4 → Fin 2 → ℚ)
    (race : Bool) : RationalMind 4 2 Unit Unit Unit where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := σ
  g := g
  β := 1 / 2
  η := fun b ↦ (b.val + 1) * slow
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := slow
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 1 / 100
  response := fun b c ↦ if b = c then 1 else 0
  gainFloor := slow
  gainWeight := fun _ _ ↦ slow
  gainCap := 1
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 0
  attentionValue := fun _ _ ↦ 0
  outputActivity := if race then 1 else 0
  outputValue := fun b _ ↦ if race && b == 0 then 1 else 0
  outputs := fun i ↦ if race then i.val < 2 else i == 0
  awarenessBar := α
  attentionBar := 0
  actionBar := if race then 1 / 5 else 0
  pause := fun _ ↦ 20
  loading := fun c _ ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => 1
  start := fun c ↦ match c with
    | .inl (i, j) => W i j
    | .inr (.inr (.inl (i, b, _))) => v i b
    | _ => 0
  schedule := []

variable (σ g α : ℚ) (W : Fin 4 → Fin 4 → ℚ) (v : Fin 4 → Fin 2 → ℚ) (race : Bool)

/-- Admission reduces to the four signs of the freely chosen rational
parameters. Every other obligation is decided by the kernel, including
positive nontrace noise, distinct value rates and the active focus drive. -/
theorem admissible (hσ : 0 < σ) (hg : 0 < g) (hg1 : g < 1) (hα : 0 ≤ α) :
    (data σ g α W v race).Admissible := by
  constructor <;> try assumption
  all_goals cases race <;> (try dsimp only [data]) <;> decide +kernel

/-- The prepared initial state has exactly zero activities and traces;
only its freely declared links and two-element value bank are prepared. -/
def start : PhysicalState 4 2 Unit Unit :=
  ⟨fun c ↦ ((data σ g α W v race).start c : ℝ), by
    constructor <;> intros <;> norm_num [data,mindActivity,mindTrace]⟩

variable {σ g α W v race}

/-- The actual instance uses one common positive additive source in every
nontrace row. Correlation is permitted; the native noise is never set to zero. -/
def mind (hD : (data σ g α W v race).Admissible) :=
  (data σ g α W v race).toInstance hD (1 / 1000000000000000)

/-- A protocol is its fixed presentation vector. After the first received
act every input increases by `slow`. The strict-past operation belongs to the
original world interface; this read consumes that past without replacing it. -/
def returned (u : Fin 4 → ℚ) (h : FiniteActionHistory (Fin 4)) : Fin 4 → ℝ :=
  fun i ↦ (u i : ℝ) + if (h.val 0).2 = Sum.inr () then 0 else (slow : ℝ)

/-- The feedback read is measurable on the existing native record space. -/
theorem returned_measurable (u : Fin 4 → ℚ) : Measurable (returned u) := by
  apply Measurable.of_eval
  intro i
  apply measurable_const.add
  apply Measurable.ite _ measurable_const measurable_const
  exact (((measurable_pi_apply 0).comp measurable_subtype_coe).snd
    (measurableSet_singleton (Sum.inr ())))

/-- Every action history has input inside the declared rational interval. -/
theorem returned_bounds (u : Fin 4 → ℚ) (h : FiniteActionHistory (Fin 4)) (i : Fin 4) :
    (u i : ℝ) ≤ returned u h i ∧ returned u h i ≤ (u i : ℝ) + slow := by
  unfold returned
  split_ifs <;> norm_num [slow]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The kit's world is a constructed causal world of the original mind.
Its presentation and feedback bounds cover every chronological action history. -/
def world (hD : (data σ g α W v race).Admissible) (G : EquationGround Ω Unit)
    (u : Fin 4 → ℚ) (hu : ∀ i, 0 ≤ u i) : ConstructedWorld (mind hD) G where
  world := fun _ h _ ↦ returned u h
  causal := {
    joint := (returned_measurable u |>.comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd))
    history_progressive := fun _ ↦ (returned_measurable u |>.comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨∑ i, ((u i : ℝ) + slow), Finset.sum_nonneg (fun i _ ↦ by
          exact add_nonneg (by exact_mod_cast hu i) (by norm_num [slow])), fun t _ ↦ by
        apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ ↦ by
          exact add_nonneg (by exact_mod_cast hu i) (by norm_num [slow])))).mpr
        intro i
        change ‖returned u (actionPast t h) i‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg ((by exact_mod_cast hu i : (0 : ℝ) ≤ u i).trans
          (returned_bounds u (actionPast t h) i).1)]
        exact (returned_bounds u (actionPast t h) i).2.trans
          (Finset.single_le_sum (f := fun j ↦ (u j : ℝ) + slow)
            (fun j _ ↦ add_nonneg (by exact_mod_cast hu j)
            (by norm_num [slow])) (Finset.mem_univ i))⟩ }
  nonnegative := fun _ h _ t _ i ↦
    (by exact_mod_cast hu i : (0 : ℝ) ≤ u i).trans (returned_bounds u (actionPast t h) i).1
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

/-- Prepared data and the feedback world give an actual own-noise experiment.
The solver's radius and loading fields are construction data, not path caps. -/
def experiment (hD : (data σ g α W v race).Admissible)
    (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (u : Fin 4 → ℚ) (hu : ∀ i, 0 ≤ u i) : StateExperiment Ω 4 2 Unit Unit Unit where
  mind := mind hD
  admission := (data σ g α W v race).admission hD (by norm_num)
  ground := G
  completed := hG
  world := world hD G u hu
  start := ⟨fun _ ↦ start σ g α W v race,measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := 10
  radius := 2
  radius_pos := by norm_num
  inputBound := 10
  allow := fun _ _ ↦ 1 / 1000000000
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ 1 / 1000000000000000
  bound_pos := fun _ ↦ by norm_num
  amp_bound := by
    intro c z _ _ _
    rcases c with c | (c | (c | c)) <;>
      norm_num [mind,RationalMind.toInstance,data]

/-- The gain is nonconstant in surprise, the two learning rates differ,
and every nontrace loading row is strictly positive. These are properties
of the data, not fixed values of gain or value along the run. -/
theorem mechanisms (hD : (data σ g α W v race).Admissible) :
    (mind hD).gain (fun _ _ ↦ 0) < (mind hD).gain (fun _ _ ↦ 1) ∧
    (mind hD).η 0 < (mind hD).η 1 ∧
    (mind hD).drive 0 0 0 < (mind hD).drive 0 1 0 ∧
    (∀ z i, 0 < (mind hD).amplitude z (.inr (.inl i)) ()) ∧
    (∀ z i j, 0 < (mind hD).amplitude z (.inl (i, j)) ()) ∧
    (∀ z i b, 0 < (mind hD).amplitude z (.inr (.inr (.inl (i, b, ())))) ()) := by
  norm_num [mind,RationalMind.toInstance,data,slow,Fin.sum_univ_succ]

/-- The positive own loading is constant in every state, input and focus
argument; trace rows are exactly zero. -/
theorem noise_constant (hD : (data σ g α W v race).Admissible)
    (z z' : InstanceArguments 4 2 Unit Unit) :
    (∀ c, (mind hD).amplitude z c () = (mind hD).amplitude z' c ()) ∧
    (∀ i, (mind hD).amplitude z (.inr (.inr (.inr (i,())))) () = 0) := by
  constructor
  · intro c; rfl
  · intro i; norm_num [mind,RationalMind.toInstance,data]

end
end MindFormal.ReadWitness
