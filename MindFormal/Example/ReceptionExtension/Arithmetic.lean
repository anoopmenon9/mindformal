import MindFormal.Example.ReceptionExtension.Mind

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set
open scoped NNReal BigOperators

/-- The received calendar between the deterministic first release and
its refractory endpoint, in the priority permutation stated in Mind. -/
def inputBefore : Fin 2 → ℝ := fun _ ↦ 11/10

def inputAfter : Fin 2 → ℝ := fun i ↦ if i=0 then 11/10 else 5/2

def firstFocus : Fin 2 → ℝ := fun i ↦ if i=0 then 1 else 0

/-- The complete score functional, also applied to a vector-field increment. -/
def score (s : MindState (Fin 2) 2 Unit Unit) (i : Fin 2) : ℝ :=
  mindActivity s i+mindValue s i 0 ()-mindValue s i 1 ()

def contrast (s : MindState (Fin 2) 2 Unit Unit) : ℝ := score s 1-score s 0

theorem initial_presence_rate (γ ε h : ℝ) (i : Fin 2) :
    assembledPresenceRate (mind γ ε h).drift start.val i=0 := by
  unfold assembledPresenceRate
  simp [start,data,mindActivity,mindTrace]

/-- III's unequal rates both give 17/40 at the old initial state;
this is a point evaluation, not a hold on the subsequent full writer. -/
theorem initial_value_drift (γ ε h : ℝ) (i b : Fin 2) :
    assembledDrift (mind γ ε h).drift inputBefore firstFocus start.val
      (.inr (.inr (.inl (i,b,()))))=17/40 := by
  have hid (v : Fin 2 → ℝ) : (mind γ ε h).drift.response v b=v b := by
    fin_cases b <;> simp [mind,EquationInstance.drift,data,RationalMind.toInstance]
  change (mind γ ε h).drift.presence (mindTrace start.val i)*
    (mind γ ε h).drift.η b*
    (mind γ ε h).drift.response (assembledResidual (mind γ ε h).drift inputBefore start.val ()) b=_
  rw [hid]
  unfold assembledResidual
  simp only [initial_presence_rate]
  have hd : (mind γ ε h).drift.reward inputBefore b=if b=0 then 11/5 else 11/10 := by
    change (∑ j : {i // i ∈ data.primary},(data.delivery b j.val:ℝ)*inputBefore j.val)=_
    fin_cases b <;> norm_num [data,inputBefore]
  rw [hd]
  fin_cases b <;> norm_num [mind,EquationInstance.drift,RationalMind.toInstance,
    data,start,mindTrace,mindValue,Fin.sum_univ_succ]


/-- The exact full raw inputs, with both relation rows and residue. -/
theorem initial_inputs (ε h : ℝ) :
    (∀ i, assembledInputs (mind 0 ε h).drift inputBefore firstFocus start.val i=
      if i=0 then 6577/2000 else 2457/2000) ∧
    (∀ i, assembledInputs (mind 0 ε h).drift inputAfter firstFocus start.val i=
      if i=0 then 6577/2000 else 5425/2000) ∧
    (∀ i, assembledInputs (mind 20 ε h).drift inputAfter firstFocus start.val i=
      if i=0 then 6577/2000 else 25425/2000) := by
  refine ⟨?_,?_,?_⟩ <;> intro i <;> fin_cases i <;>
    norm_num [assembledInputs,rawInput,mind,EquationInstance.drift,
      RationalMind.toInstance,positivePartTransform,oneContentDriftData,
      data,drive,mass,ChoicePreparations.Cycle.mass,Saturation.ratio,
      inputBefore,inputAfter,firstFocus,start,mindRelation,mindActivity,mindTrace,mindValue,
      Fin.sum_univ_succ]

/-- The complete initial score difference derivatives RV1.6. The
value contributions cancel at this point because the common trace is equal. -/
theorem initial_slopes (ε h : ℝ) :
    contrast (assembledDrift (mind 0 ε h).drift inputBefore firstFocus start.val)= -2060/5517 ∧
    contrast (assembledDrift (mind 0 ε h).drift inputAfter firstFocus start.val)= -576/7001 ∧
    contrast (assembledDrift (mind 20 ε h).drift inputAfter firstFocus start.val)=9424/17001 := by
  have hv (γ : ℝ) (u : Fin 2 → ℝ) (b : Fin 2) :
      assembledDrift (mind γ ε h).drift u firstFocus start.val (.inr (.inr (.inl (1,b,()))))=
      assembledDrift (mind γ ε h).drift u firstFocus start.val (.inr (.inr (.inl (0,b,())))) := rfl
  have he (γ : ℝ) (u : Fin 2 → ℝ) :
      contrast (assembledDrift (mind γ ε h).drift u firstFocus start.val)=
      normalizedTarget 1 (1/20) (assembledInputs (mind γ ε h).drift u firstFocus start.val) 1-
      normalizedTarget 1 (1/20) (assembledInputs (mind γ ε h).drift u firstFocus start.val) 0 := by
    unfold contrast score mindActivity mindValue
    rw [hv γ u 0,hv γ u 1]
    have ha (i : Fin 2) : assembledDrift (mind γ ε h).drift u firstFocus start.val (.inr (.inl i))=
        normalizedTarget 1 (1/20)
          (assembledInputs (mind γ ε h).drift u firstFocus start.val) i-1/4 := by
      simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl]
      norm_num [mind,EquationInstance.drift,data,RationalMind.toInstance,start,mindActivity]
    rw [ha,ha]
    ring
  rw [he,he,he]
  norm_num [normalizedTarget,pool,Fin.sum_univ_succ,
    (initial_inputs ε h).1,(initial_inputs ε h).2.1,(initial_inputs ε h).2.2]

def marginBase : ℝ := 2060/5517+576/7001

def marginExtended : ℝ := 9424/17001-2060/5517

def margin : ℝ := min marginBase marginExtended

theorem margin_positive : 0 < margin := by norm_num [margin,marginBase,marginExtended]

/-- Every score and the six-coordinate difference have their exact
sup-norm error charges, with no read coefficient suppressed. -/
theorem score_error (s t : MindState (Fin 2) 2 Unit Unit) (i : Fin 2) :
    |score s i-score t i| ≤ 3*‖s-t‖ := by
  have hx := norm_le_pi_norm (s-t) (.inr (.inl i))
  have h0 := norm_le_pi_norm (s-t) (.inr (.inr (.inl (i,0,()))))
  have h1 := norm_le_pi_norm (s-t) (.inr (.inr (.inl (i,1,()))))
  simp only [Real.norm_eq_abs,Pi.sub_apply] at hx h0 h1
  rw [abs_le] at *
  dsimp [score,mindActivity,mindValue]
  constructor <;> linarith [hx.1,hx.2,h0.1,h0.2,h1.1,h1.2]

theorem contrast_error (s t : MindState (Fin 2) 2 Unit Unit) :
    |contrast s-contrast t| ≤ 6*‖s-t‖ := by
  have h0 := abs_le.mp (score_error s t 0)
  have h1 := abs_le.mp (score_error s t 1)
  rw [abs_le]
  dsimp [contrast]
  constructor <;> linarith [h0.1,h0.2,h1.1,h1.2]

end
end MindFormal.ReceptionExtension
