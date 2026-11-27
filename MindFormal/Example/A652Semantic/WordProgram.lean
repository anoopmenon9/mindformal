import MindFormal.Tools.A652Semantic.Encoding
import MindFormal.Example.A652Semantic.BankChoice
import MindFormal.Example.A617Judgment.EpisodeRandomVectorWorld

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A652Semantic
noncomputable section
open Set MeasureTheory ProbabilityTheory A617Judgment.Episodes A617Judgment.EpisodeFamily
open LevyStochCalc.Probability
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def cardPresent (T : ℝ) (w : Word) (t : ℝ) (i : Fin 4) : Prop :=
  ∃ k : Fin w.1.val,portCode (w.2 k)=i ∧ T+(k.val+1)/4 ≤ t

def cardInput (T : ℝ) (w : Word) (t : ℝ) (i : Fin 4) : ℝ :=
  if cardPresent T w t i then readSigma else 0

theorem card_measurable (T : ℝ) (w : Word) (i : Fin 4) :
    Measurable (fun t ↦ cardInput T w t i) := by
  apply Measurable.ite _ measurable_const measurable_const
  simp only [cardPresent,ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases h : portCode (w.2 k)=i
  · simpa only [h,true_and] using
      (measurableSet_le measurable_const measurable_id :
        MeasurableSet {t : ℝ | T+(k.val+1)/4 ≤ t})
  · simp [h]

theorem card_bounds (T : ℝ) (w : Word) (t : ℝ) (i : Fin 4) :
    0 ≤ cardInput T w t i ∧ cardInput T w t i ≤ readSigma := by
  unfold cardInput
  split_ifs <;> norm_num [readSigma]

theorem card_final (T : ℝ) (w : Word) {t : ℝ} (ht : T+1 ≤ t) :
    cardInput T w t=display (wordSet w) := by
  funext i
  have he : cardPresent T w t i ↔ i ∈ wordSet w := by
    simp only [cardPresent,wordSet,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨k,hk,_⟩; exact ⟨k,hk⟩
    · rintro ⟨k,hk⟩
      refine ⟨k,hk,?_⟩
      have hklt : k.val < 3 := lt_of_lt_of_le k.isLt (by have h:=w.1.isLt; omega)
      have hkc : (k.val:ℝ) ≤ 2 := by exact_mod_cast (by omega : k.val ≤ 2)
      linarith
  simp only [cardInput,display,he]

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (q : ℝ≥0)
    (ρ : Measure (Fin 4 → Fin 4)) [IsProbabilityMeasure ρ]
    (clock : ClockRealization B q ρ)

def wordInput (U : ℝ) (K : ℕ) (T : ℝ) (initial : Fin 4) (w : Word)
    (ω : Ω) (t : ℝ) : Fin 4 → ℝ :=
  if t ≤ T then trainInput B q ρ clock U K T initial ω t else cardInput T w t

theorem wordInput_progressive (U : ℝ) (K : ℕ) (T : ℝ)
    (hT : 0 < T) (hTK : T < K) (initial : Fin 4) (w : Word) (i : Fin 4) :
    ProgressivelyMeasurable (OwnNoiseToolkit.realFiltration B.filtration)
      (fun ω t ↦ wordInput B q ρ clock U K T initial w ω t i) := by
  have hc : ProgressivelyMeasurable (OwnNoiseToolkit.realFiltration B.filtration)
      (fun (_ : Ω) t ↦ cardInput T w t i) := by
    apply ProgressivelyMeasurable.of_isStronglyProgressive
    intro s
    exact ((card_measurable T w i).comp
      (measurable_subtype_coe.comp measurable_fst)).stronglyMeasurable
  simpa only [wordInput,mem_Iic,ite_apply] using progressive_time_ite
    (trainInput_progressive B q ρ clock U hT hTK initial i) hc (Iic T) measurableSet_Iic

def wordWorld (P : Parameters) {U : ℝ} (hU : 0 ≤ U) (K : ℕ) (T : ℝ)
    (hT : 0 < T) (hTK : T < K) (initial : Fin 4) (w : Word) : ConstructedWorld (mind P) B :=
  A617Judgment.progressiveWorld (mind P) B (wordInput B q ρ clock U K T initial w)
    (wordInput_progressive B q ρ clock U K T hT hTK initial w)
    (by
      intro ω t _ i
      dsimp only [wordInput]
      split_ifs
      · dsimp [trainInput,portSignal]; split_ifs <;> positivity
      · exact (card_bounds T w t i).1)
    (by intro _ _ _ i hi; exact False.elim (hi (Finset.mem_univ i)))
    (max U readSigma) (le_trans (by norm_num [readSigma]) (le_max_right _ _))
    (by
      intro ω t _
      apply (pi_norm_le_iff_of_nonneg (le_trans (by norm_num [readSigma]) (le_max_right U _))).mpr
      intro i
      dsimp only [wordInput]
      split_ifs
      · dsimp [trainInput,portSignal]
        split_ifs
        · simpa only [Real.norm_eq_abs,abs_of_nonneg hU] using le_max_left U readSigma
        · simpa using (le_trans (by norm_num [readSigma]) (le_max_right U readSigma))
      · rw [Real.norm_eq_abs,abs_of_nonneg (card_bounds T w t i).1]
        exact (card_bounds T w t i).2.trans (le_max_right _ _))

end
end MindFormal.A652Semantic
