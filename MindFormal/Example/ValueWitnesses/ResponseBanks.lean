import MindFormal.Example.ChoicePreparations.AwarenessExperiment

set_option linter.style.header false

/-! Particular admitted two-element banks with zero or equal nonzero responses.
The original independent positive loading is retained on every physical row.
These are examples built from finite admitted data, rather than supplied solutions. -/

namespace MindFormal.ValueWitnesses.ResponseBanks
noncomputable section
open Set MeasureTheory
open scoped NNReal
abbrev Coord := ChoicePreparations.Awareness.Coord

def data (learning : Bool) : RationalMind 2 2 Unit Unit Coord :=
  { ChoicePreparations.Awareness.data with
    response := fun _ _ ↦ if learning then 1 else 0 }

theorem admissible (learning : Bool) : (data learning).Admissible := by
  cases learning <;> decide +kernel

def mind (learning : Bool) : EquationInstance 2 2 Unit Unit Coord :=
  (data learning).toInstance (admissible learning) 1

theorem admitted (learning : Bool) : InstanceAdmission (mind learning) :=
  (data learning).admission (admissible learning) (by norm_num : (0 : ℝ) < 1)

def constant (learning : Bool) : ConstantInstanceNoise (mind learning) :=
  ⟨fun c j ↦ (data learning).loading c j, fun _ ↦ by
    funext c j
    simp [mind, RationalMind.toInstance]⟩

theorem response_zero : (mind false).response = 0 := by
  funext z b
  simp [mind, data, RationalMind.toInstance]

theorem response_sum (z : Fin 2 → ℝ) (b : Fin 2) :
    (mind true).response z b = z 0 + z 1 := by
  simp [mind, data, RationalMind.toInstance, Fin.sum_univ_two]

theorem response_nonzero : (mind true).response ≠ 0 := by
  intro h
  have hh := congrFun (congrFun h (fun _ ↦ 1)) 0
  rw [response_sum] at hh
  norm_num at hh

theorem loading_eq (learning : Bool) (c j : Coord) :
    ((data learning).loading c j : ℝ) = ChoicePreparations.Awareness.loading 1 c j := by
  rcases c with c | (c | (c | c)) <;>
    simp only [data, ChoicePreparations.Awareness.data,
      ChoicePreparations.Awareness.loading] <;> (try split_ifs) <;> norm_num

theorem value_loading (learning : Bool) (a : InstanceArguments 2 2 Unit Unit)
    (i : Fin 2) (b : Fin 2) (j : Coord) :
    (mind learning).amplitude a (.inr (.inr (.inl (i,b,())))) j =
      if j = .inr (.inr (.inl (i,b,()))) then 1 else 0 := by
  change 1 * ((data learning).loading _ j : ℝ) = _
  rw [one_mul, loading_eq]
  rfl

theorem bank_read (learning : Bool) (s : NativeReadState 2 Unit) :
    (mind learning).reads.output s = s.val.2 0 () - s.val.2 1 () := by
  change (ChoicePreparations.Awareness.mind 1).reads.output s = _
  exact (ChoicePreparations.Awareness.reads 1 s).1

variable {Ω : Type*} [MeasurableSpace Ω]

def world (learning : Bool) (G : EquationGround Ω Coord) :
    ConstructedWorld (mind learning) G where
  world := (ChoicePreparations.Awareness.world 1 G).world
  causal := (ChoicePreparations.Awareness.world 1 G).causal
  nonnegative := (ChoicePreparations.Awareness.world 1 G).nonnegative
  off_sensed := (ChoicePreparations.Awareness.world 1 G).off_sensed

def experiment (learning : Bool) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) : StateExperiment Ω 2 2 Unit Unit Coord :=
  { ChoicePreparations.Awareness.experiment 1 (by norm_num) G hG H with
    mind := mind learning
    admission := admitted learning
    world := world learning G
    amp_bound := by
      intro c z hz hs hu
      change (∑ j, (1 * ((data learning).loading c j : ℝ)) ^ 2) ≤ (1 + 1 : ℝ)^2
      simp only [one_mul, loading_eq]
      exact (ChoicePreparations.Awareness.experiment 1 (by norm_num) G hG H).amp_bound
        c z hz hs hu }

theorem own_value_innovation (learning : Bool) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    ∀ᵐ z ∂G.μ, ∀ t ≤ H, ∀ i b,
      (experiment learning G hG H).ownPath t z (.inr (.inr (.inl (i,b,())))) =
        G.brownian (.inr (.inr (.inl (i,b,())))) t z := by
  filter_upwards [(experiment learning G hG H).ownPath_constant (constant learning)]
    with z hz t ht i b
  rw [hz t ht]
  simp only [loadedSum, constant, loading_eq]
  simp only [ChoicePreparations.Awareness.loading, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

set_option maxHeartbeats 1600000 in
-- Expanding the dependent physical coordinate and native history adapters needs this budget.
theorem zero_response_native_value (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    ∀ᵐ z ∂G.μ, ∀ t ∈ Icc (0 : ℝ) H, ∀ i b,
      ((experiment false G hG H).supportHistory z).v t i b () =
        G.brownian (.inr (.inr (.inl (i,b,())))) t.toNNReal z := by
  let E := experiment false G hG H
  filter_upwards [own_value_innovation false G hG H,
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with z hz hgood t ht i b
  let R := E.supportHistory z
  have he := E.support_history_equation z t ht.1 (.inr (.inr (.inl (i,b,()))))
  have hs : R.state 0 = 0 := physicalGlobal_state_zero R
  have hd : ∀ s : ℝ, assembledDrift R.data (R.input s) (R.pulse s) (R.state s)
      (.inr (.inr (.inl (i,b,())))) = 0 := by
    intro s
    change _ * _ * (mind false).response _ b = 0
    rw [response_zero]
    simp
  have htime : t.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hzero : (∫ s in (0 : ℝ)..t, assembledDrift R.data (R.input s) (R.pulse s)
      (R.state s) (.inr (.inr (.inl (i,b,()))))) = 0 := by
    simp only [hd, intervalIntegral.integral_zero]
  change R.state t _ = R.state 0 _ + _ + R.driver t.toNNReal _ + 0 at he
  rw [hs, E.own_driver_eq hgood, hz t.toNNReal htime i b] at he
  change R.v t i b () = _
  change R.v t i b () = 0 + (∫ s in (0 : ℝ)..t,
    assembledDrift R.data (R.input s) (R.pulse s) (R.state s)
      (.inr (.inr (.inl (i,b,()))))) + _ + 0 at he
  simpa only [hzero, zero_add, add_zero] using he

end
end MindFormal.ValueWitnesses.ResponseBanks
