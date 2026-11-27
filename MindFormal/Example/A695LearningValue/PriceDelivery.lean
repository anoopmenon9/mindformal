import MindFormal.Example.A695LearningValue.PriceProtectedOutcome

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Price
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def primaryPort (b : Fin 2) : Fin 7 := ⟨b.val+5,by omega⟩

theorem native_primary_input (information priced : Bool) (view : Fin 2) (t : ℝ) (b : Fin 2) :
    nativeInput information priced view t (primaryPort b)=if t ≤ 8 then 1/1000000 else 0 := by
  cases information <;> cases priced <;> fin_cases view <;> fin_cases b
  all_goals unfold nativeInput input pulseReceived pulseInput queryInput primaryPort f hub
  all_goals split_ifs <;> norm_num

theorem training_goods_input (information priced : Bool) (view : Fin 2)
    {t : ℝ} (ht : t ≤ 8) (b : Fin 2) :
    nativeInput information priced view t (f b)=1/100 := by
  cases information <;> cases priced <;> fin_cases view <;> fin_cases b
  all_goals norm_num [nativeInput,input,ht,f]

theorem native_reward (information : Bool) (s : ℝ) (u : Fin 7 → ℝ) (b : Fin 2) :
    (slowDrift information s).reward u b=10000*u (primaryPort b) := by
  cases information
  all_goals
    change (∑ i : {i // i ∈ data.primary},(data.delivery b i : ℝ)*u i)=_
    rw [← Finset.sum_subtype data.primary (fun _ ↦ Iff.rfl)
      (fun i : Fin 7 ↦ (data.delivery b i : ℝ)*u i)]
    fin_cases b <;> norm_num [data,primaryPort]

theorem native_delivery (information priced : Bool) (view : Fin 2) (s t : ℝ) (b : Fin 2) :
    (slowDrift information s).reward (nativeInput information priced view t) b=
      if t ≤ 8 then 1/100 else 0 := by
  rw [native_reward,native_primary_input]
  split_ifs <;> norm_num

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The delivered record is the actual native one, and is identical in
the priced and unpriced worlds, including every primary element. -/
theorem actual_delivery (information priced : Bool) (view : Fin 2) (P : ReadBudget information)
    {noise : ℝ} (hn : 0 < noise) (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)
    (ω : Ω)
    (hg :
      (nativeExperiment information priced view P.s_positive hn G hG).data.toPhysicalNoiseData.Good
        ω) {t : ℝ} (ht : 0 ≤ t) (b : Fin 2) :
    (nativeGlobal information priced view P.s_positive hn G hG ω).data.reward
        ((nativeGlobal information priced view P.s_positive hn G hG ω).input t) b=
      if t ≤ 8 then 1/100 else 0 := by
  rw [native_global_drift,
    native_actual_input information priced view P.s_positive hn G hG ω hg ht]
  exact native_delivery information priced view P.s t b

end
end MindFormal.A695LearningValue.Price
