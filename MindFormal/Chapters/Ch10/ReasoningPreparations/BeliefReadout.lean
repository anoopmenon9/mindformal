import MindFormal.Chapters.Ch10.ReasoningPreparations.Decoding
import MindFormal.Example.ReasoningPreparations.BeliefTables
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Logic.Reasoning
noncomputable section
open Set MeasureTheory MindFormal.ReasoningPreparations
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The probability of a native affirmative act. Deferral is a distinct
record symbol and contributes no completed negative report. -/
def affirmative (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (yes : Fin N) : Set Ω :=
  {ω | (E.supportRecord H false 0 ω).2=Sum.inl yes}

theorem first_label_probability (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good : Set Ω) (hm : MeasurableSet good) (failure : ℝ)
    (hp : 1-failure≤μ.real good) (yes winner : Fin N)
    (records : ∀ ω ∈ good, (E.supportRecord H false 0 ω).2=Sum.inl winner) :
    (winner=yes → 1-failure≤μ.real (affirmative E H yes)) ∧
    (winner≠yes → μ.real (affirmative E H yes)≤failure) ∧
    0≤μ.real (affirmative E H yes) ∧ μ.real (affirmative E H yes)≤1 := by
  have hcap : μ.real goodᶜ≤failure := by
    have hh := probReal_add_probReal_compl (μ:=μ) hm
    linarith
  refine ⟨?_,?_,measureReal_nonneg,measureReal_le_one⟩
  · rintro rfl
    exact hp.trans (measureReal_mono (fun ω hω ↦ records ω hω))
  · intro hne
    apply (measureReal_mono ?_).trans hcap
    intro ω hω hg
    exact hne (Sum.inl.inj ((records ω hg).symm.trans hω))

/-- VN1.5 with all four valid affirmative controls retained. This lemma
decodes the actual records produced by belief_moving_events. -/
theorem belief_probability_bounds (E : Fin 8 → StateExperiment Ω N n T Λ J)
    (H : Fin 8 → ℝ≥0) (report : Fin 2 → Fin N) (hinj : Function.Injective report)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (good : Fin 8 → Set Ω) (hm : ∀ a, MeasurableSet (good a))
    (failure : Fin 8 → ℝ) (hp : ∀ a, 1-failure a≤μ.real (good a))
    (records : ∀ a, ∀ ω ∈ good a,
      ((E a).supportRecord (H a) false 0 ω).2=Sum.inl (report (beliefWinner a))) :
    let p := fun a ↦ μ.real (affirmative (E a) (H a) (report 0))
    1-failure 0-failure 2≤p 0-p 2 ∧
    |p 1-p 3|≤failure 1+failure 3 ∧
    1-(failure 0+failure 1+failure 2+failure 3)≤(p 0-p 2)-(p 1-p 3) ∧
    (failure 0+failure 1+failure 2+failure 3<1 → p 1-p 3<p 0-p 2) ∧
    (∀ a : Fin 8, 4≤a.val → 1-failure a≤p a) := by
  dsimp only
  have hh (a : Fin 8) := first_label_probability (E a) (H a) μ
    (good a) (hm a) (failure a) (hp a) (report 0) (report (beliefWinner a)) (records a)
  have h0 := (hh 0).1 (by rfl)
  have neq : report 1≠report 0 := fun h ↦ (by decide : (1:Fin 2)≠0) (hinj h)
  have h1 := (hh 1).2.1 neq
  have h2 := (hh 2).2.1 neq
  have h3 := (hh 3).2.1 neq
  have hn1 := (hh 1).2.2.1
  have hn3 := (hh 3).2.2.1
  have hf1 : 0≤failure 1 := le_trans hn1 h1
  have hf3 : 0≤failure 3 := le_trans hn3 h3
  refine ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,
    by linarith,fun h ↦ by linarith,?_⟩
  intro a ha
  have hw : beliefWinner a=0 := by
    fin_cases a <;> norm_num [beliefWinner] at *
  exact (hh a).1 (congrArg report hw)

/-- All four matched loaded reports take longer. The valid-believable
brackets touch at .15; their strict native windows still give strict delay. -/
theorem belief_latency (ν : ℝ) (hν : 0<ν) (time : Fin 8 → ℝ)
    (windows : ∀ a, time a ∈ Ioo ((beliefLo a:ℝ)/ν) ((beliefHi a:ℝ)/ν)) :
    time 0<time 1 ∧ time 2<time 3 ∧ time 4<time 5 ∧ time 6<time 7 := by
  have pairs (a b : Fin 8) (h : beliefHi a≤beliefLo b) : time a<time b :=
    (windows a).2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast h) hν.le).trans_lt
      (windows b).1)
  exact ⟨pairs 0 1 (by norm_num [beliefHi,beliefLo]),
    pairs 2 3 (by norm_num [beliefHi,beliefLo]),
    pairs 4 5 (by norm_num [beliefHi,beliefLo]),
    pairs 6 7 (by norm_num [beliefHi,beliefLo])⟩

end
end MindFormal.Logic.Reasoning
