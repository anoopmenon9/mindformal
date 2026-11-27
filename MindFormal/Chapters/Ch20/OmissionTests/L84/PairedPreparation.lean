import MindFormal.Chapters.Ch20.OmissionTests.L84.RestTraces
import MindFormal.Chapters.Ch20.OmissionTests.L84.PairedEvent

set_option linter.style.header false

/-! Simultaneous actual preparation at the common query. This closes
the self-feedback/quench/rest part of the nonemptiness construction.
It does not claim a later response, a full clause tag, or fresh credit. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def pairedBank (b : Bool) (i j : Fin 6) : ℝ :=
  if b then mindRelation (maskedExamState 3) i j else mindRelation omissionStart i j

theorem masked_relation_bound {t : ℝ} (ht : 0 ≤ t) (i j : Fin 6) :
    |mindRelation (maskedExamState t) i j| ≤ 10000 := by
  have hw := exam_link_bounds ht
  have hs := masked_self_bounds ht
  have hz := masked_silent_bounds ht
  fin_cases i <;> fin_cases j <;> norm_num [mindRelation,maskedExamState,maskedState]
  all_goals first
    | simpa only [abs_of_pos hw.1] using hw.2
    | simpa only [abs_of_nonneg hs.1] using hs.2.le.trans (by norm_num : (4 : ℝ) ≤ 10000)
    | simpa only [abs_of_nonneg hz.1] using
        hz.2.le.trans (by norm_num : (1/1000000 : ℝ) ≤ 10000)

theorem paired_bank_bound (b : Bool) (i j : Fin 6) : |pairedBank b i j| ≤ 10000 := by
  cases b
  · exact omission_start_relation i j
  · exact masked_relation_bound (by norm_num) i j

theorem paired_bank_instruction_column (b : Bool) (i : Fin 6) : pairedBank b i 4 = 0 := by
  cases b
  · exact omission_start_instruction_column i
  · fin_cases i <;> norm_num [pairedBank,mindRelation,maskedExamState,maskedState]

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A single positive-probability event carries both native programs
through their common neutral interval. Immediate activity and traces are
small at the query, yet the correct route still differs by over 7998.
The full noisy values and both full relation writers remain present. -/
theorem paired_preparation_event (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ)) (hLam : (lam : ℝ) = 10 ^ 15) :
    let S := fun b ↦ (pairedExperiment hν hlam G hG (pairedNoise hν hlam)
      (paired_noise_positive hν hlam) b).data.toPhysicalBrownianData
    ∃ good : Set Ω, MeasurableSet good ∧ 1-pairedFailure ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        (∀ b, (S b).Good ω) ∧
        (∀ b, ∀ t ∈ Icc (0 : ℝ) 5, ∀ j,
          |((S b).globalData ω).driver t.toNNReal j| ≤ 20*pairedNoise hν hlam) ∧
        (∀ t ∈ Icc (0 : ℝ) 3,
          ‖((S true).globalData ω).state t-maskedExamState t‖ ≤ 1/1000 ∧
          ((S true).globalData ω).pulse t = heldMode (some 2)) ∧
        (∀ b, (∀ i j, |((S b).globalData ω).W 4 i j-pairedBank b i j| ≤ 1 / 50) ∧
          (∀ i, ((S b).globalData ω).x 4 i ≤ 1 / 10 ^ 10) ∧
          (∀ i, mindTrace (((S b).globalData ω).state 4) i () ≤ 1 / 100000) ∧
          (∀ t ∈ Icc (0 : ℝ) 5, ∀ i,
            |mindValue (((S b).globalData ω).state t) i 0 ()| ≤ 1 / 500)) ∧
        9999 < ((S false).globalData ω).W 4 0 2 ∧
        ((S true).globalData ω).W 4 0 2 < 2001 ∧
        7998 < ((S false).globalData ω).W 4 0 2-((S true).globalData ω).W 4 0 2 := by
  intro S
  obtain ⟨good,hgm,hm,hp⟩ := paired_common_event hν hlam G hG
  refine ⟨good,hgm,hm,?_⟩
  intro ω hω
  let Z := fun b ↦ (S b).globalData ω
  have hgood := (hp ω hω).1
  have hn := (hp ω hω).2.1
  have hdata (b : Bool) : (Z b).data = (exposureInstance hν hlam (pairedNoise hν hlam)).drift := rfl
  have hstart (b : Bool) : (Z b).state 0 = omissionStart := by
    rw [physicalGlobal_state_zero]
    rfl
  have hinput (b : Bool) (u : ℝ) (hu : 0 ≤ u) : (Z b).input u = pairedInput b u :=
    paired_actual_input hν hlam G hG _ _ b ω (hgood b) hu
  have hB3 (b : Bool) (i j : Fin 6) :
      |mindRelation ((Z b).state 3) i j-pairedBank b i j| ≤ 1 / 100 := by
    cases b
    · exact (stopped_paired_prefix hν hlam (pairedNoise hν hlam) (Z false)
        (hdata false) (hstart false) hνlarge hLam (paired_noise_small hν hlam)
        (fun u hu ↦ hinput false u hu.1)
        (fun u hu j ↦ hn false u ⟨hu.1,hu.2.trans (by norm_num)⟩ j)).1 i j
    · have hc := (hp ω hω).2.2.1 3 (by norm_num) |>.1
      have hd := (norm_le_pi_norm ((Z true).state 3-maskedExamState 3) (.inl (i,j))).trans hc
      change |mindRelation ((Z true).state 3) i j-pairedBank true i j| ≤ 1/1000 at hd
      exact hd.trans (by norm_num)
  have hrest (b : Bool) := common_rest_endpoint hν hlam (pairedNoise hν hlam) (Z b)
    (hdata b) (hstart b) (pairedBank b) (paired_bank_bound b)
    (paired_bank_instruction_column b) (hB3 b) b (paired_noise_small hν hlam) hνlarge hLam
    (fun u hu ↦ hinput b u hu.1)
    (fun u hu j ↦ hn b u ⟨hu.1,hu.2.trans (by norm_num)⟩ j)
  have hphys (b : Bool) := omission_activity_trace_box hν hlam (pairedNoise hν hlam)
    (Z b) (hdata b) (hstart b) (fun u hu i ↦ (hn b u hu _).trans
      ((paired_noise_small hν hlam).trans (by norm_num)))
  have hrate (b : Bool) : (Z b).data.rate () = (10 ^ 15 : ℝ) := by
    rw [hdata b]
    simpa [exposureInstance,exposureData,omissionData,RationalMind.toInstance,
      EquationInstance.drift] using hLam
  have htrace (b : Bool) := common_rest_trace_small (Z b) (hrate b)
    (fun i ↦ (hphys b (7/2) ⟨by norm_num,by norm_num⟩).2 i |>.2)
    (fun u hu i ↦ (hrest b u hu).2 i)
  have hvalue (b : Bool) := paired_values_small hν hlam (Z b) (hdata b) (hstart b)
    (by norm_num : (5 : ℝ) ≤ 5) (by rw [hLam]; norm_num)
    (fun u hu ↦ by rw [hinput b u hu.1]; exact (paired_input_labels b u).2.2)
    (hn b)
  have hstop := (hrest false 4 ⟨by norm_num,le_rfl⟩).1 0 2
  have hcont := (hrest true 4 ⟨by norm_num,le_rfl⟩).1 0 2
  change |(Z false).W 4 0 2-10000| ≤ 1 / 50 at hstop
  change |(Z true).W 4 0 2-examLink 3| ≤ 1 / 50 at hcont
  have hs : 9999 < (Z false).W 4 0 2 := by linarith [(abs_le.mp hstop).1]
  have hc : (Z true).W 4 0 2 < 2001 := by
    linarith [(abs_le.mp hcont).2,exam_link_three]
  refine ⟨hgood,hn,(hp ω hω).2.2.1,fun b ↦ ⟨(hrest b 4 ⟨by norm_num,le_rfl⟩).1,
    (hrest b 4 ⟨by norm_num,le_rfl⟩).2,htrace b,hvalue b⟩,hs,hc,?_⟩
  linarith

end
end MindFormal.OmissionTests.L84
