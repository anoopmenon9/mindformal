import MindFormal.Example.A617Judgment.ElapsedRead
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.Elapsed
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {z late : Bool} {r : Native z late hB} (L : r.Regulator)

def reply (i : Fin 5) : Set Ω :=
  {ω | (((actual L).records (1 / 2) ω () false).val.val 0).2 = Sum.inl i}

theorem measurable_reply (i : Fin 5) : MeasurableSet (reply L i) := by
  have hm := (measurable_pi_apply false).comp ((measurable_pi_apply ()).comp
    (((actual L).measurable_records (1 / 2)).mono (ℱ.le _) le_rfl))
  exact (((measurable_pi_apply 0).comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp hm))).snd) (measurableSet_singleton (Sum.inl i))

theorem winner_probability : 1 - 80 * Real.exp (-100 : ℝ) ≤ μ.real (reply L (winner z late)) := by
  obtain ⟨good, hm, hp, he⟩ := (template L).event
  change 1 - (noise L).failure ≤ μ.real good at hp
  have hs : good ⊆ reply L (winner z late) := by
    intro ω hω
    change (((actual L).records (1 / 2) ω () false).val.val 0).2 = _
    rw [native_answer L (he ω hω)]
  exact (by linarith [failure_bound L] : 1 - 80 * Real.exp (-100 : ℝ) ≤ μ.real good).trans
    (measureReal_mono hs)

theorem opposite_probability (i : Fin 5) (hi : i ≠ winner z late) :
    μ.real (reply L i) ≤ 80 * Real.exp (-100 : ℝ) := by
  have hs : reply L (winner z late) ⊆ (reply L i)ᶜ := by
    intro ω hw hiw
    exact hi (Sum.inl.inj (hiw.symm.trans hw))
  have hh := (winner_probability L).trans (measureReal_mono hs)
  rw [measureReal_compl (measurable_reply L i),probReal_univ] at hh
  linarith

theorem failure_small : 80 * Real.exp (-100 : ℝ) < 1 / 100 :=
  FiveContent.failure_numeric.trans (by norm_num)

/-- Two opposite numerical shifts, each proved for actual first V labels.
The numerical labels are 0 and 1 throughout; only question / preparation are
reversed across z, while each early / late pair keeps those primitives fixed. -/
theorem signed_probability
    {r₀ : Native z false hB} (L₀ : r₀.Regulator)
    {r₁ : Native z true hB} (L₁ : r₁.Regulator) :
    49 / 50 < μ.real (reply L₀ (old z)) - μ.real (reply L₁ (old z)) ∧
    49 / 50 < μ.real (reply L₁ (fresh z)) - μ.real (reply L₀ (fresh z)) := by
  have h₀ := winner_probability L₀
  have h₁ := winner_probability L₁
  have hne : old z ≠ fresh z := by cases z <;> decide
  have ho₀ := opposite_probability L₀ (fresh z) (by simpa [winner] using hne.symm)
  have ho₁ := opposite_probability L₁ (old z) (by simpa [winner] using hne)
  simp only [winner,Bool.false_eq_true,ite_false,ite_true] at h₀ h₁
  constructor <;> linarith [failure_small]

end
end MindFormal.A617Judgment.Elapsed
