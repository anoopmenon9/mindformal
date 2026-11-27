import MindFormal.Example.ReasoningPreparations.OddTables
import MindFormal.Example.ReasoningPreparations.OddBox
import MindFormal.Example.ReasoningPreparations.OddTransfer
import MindFormal.Example.TaskPreparations.FullNoise
import MindFormal.Example.TaskPreparations.StreamBounds
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.ReasoningPreparations
noncomputable section
open Set MeasureTheory MindFormal.TaskPreparations
open scoped NNReal BigOperators

def oddCode (i : Fin 15) : ℝ := 1+i.val/15
theorem odd_code (i : Fin 15) : 1≤oddCode i ∧ oddCode i≤2 := by
  have hi : (i.val:ℝ)≤15 := by exact_mod_cast i.isLt.le
  unfold oddCode
  constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) i.val]

theorem odd_common_mind (a b : Fin 4) :
    mind (oddData a) (odd_admissible a)=mind (oddData b) (odd_admissible b) := rfl

def oddExperiment {Ω : Type*} [MeasurableSpace Ω] (a : Fin 4)
    (G : EquationGround Ω (Coord 15)) (hG : CompletedEquationGround G) :
    StateExperiment Ω 15 2 Unit Unit (Coord 15) :=
  experiment (oddData a) (odd_admissible a) (table_loading _ _ _ _ _ _ _ _ _)
    (fun i ↦ (odd_target_data a).2.1 i |>.1)
    (by intro i; norm_num [oddData,data]) G hG 1
    (world (mind (oddData a) (odd_admissible a)) rfl G (fun i ↦ (oddInput a i:ℝ))
      (fun i ↦ by
        change (0:ℝ)≤(oddInput a i:ℝ)
        exact_mod_cast (odd_input_data a).2.1 i |>.1) 1 oddCode odd_code)

theorem odd_stream {Ω : Type*} [MeasurableSpace Ω] (a : Fin 4)
    (G : EquationGround Ω (Coord 15)) (hG : CompletedEquationGround G)
    (ω : Ω) (h : FiniteActionHistory (Fin 15)) (t : ℝ) :
    let E := oddExperiment a G hG
    (∀ i, strictPastInput E.world.world t h ω i ∈ Icc (0:ℝ) 100) ∧
    (∀ i, |strictPastInput E.world.world t h ω i-(oddInput a i:ℝ)|≤2*tiny) ∧
    (∀ b, |E.mind.drift.reward (strictPastInput E.world.world t h ω) b|≤2) := by
  let U := fun i ↦ (oddInput a i:ℝ)
  have hb : ∀ i, U i ∈ Icc (0:ℝ) 99 := by
    intro i
    change (0:ℝ)≤(oddInput a i:ℝ) ∧ (oddInput a i:ℝ)≤99
    exact_mod_cast (odd_input_data a).2.1 i
  have he := returned_enclosure U U hb (fun i ↦ by simp only [sub_self,abs_zero]; exact tiny_pos.le)
    1 oddCode odd_code t (actionPast t h)
  refine ⟨he.1,he.2,?_⟩
  intro b
  change |(mind (oddData a) (odd_admissible a)).drift.reward
    (returned 13 U 1 oddCode t (actionPast t h)) b|≤2
  have hrw := table_reward (core:=13) oddLinks 0 (oddStart a) 0 tinyQ (2*tinyQ)
    (1/1000) 2 oddMask (odd_admissible a) (returned 13 U 1 oddCode t (actionPast t h)) b
  change (mind (oddData a) (odd_admissible a)).drift.reward
    (returned 13 U 1 oddCode t (actionPast t h)) b=_ at hrw
  rw [hrw]
  apply returned_delivery U _ 1 oddCode odd_code
  intro b
  fin_cases b <;> norm_num [U,oddInput,plus,minus] <;> exact tiny_pos.le

def oddPreparedBox {Ω : Type*} [MeasurableSpace Ω] (a : Fin 4)
    (G : EquationGround Ω (Coord 15)) (hG : CompletedEquationGround G) :
    OwnBox (oddExperiment a G hG) 1 :=
  oddBox (by norm_num) oddLinks (oddStart a) 0 (1/1000) 2 oddMask (odd_admissible a)
    (fun i j ↦ by exact_mod_cast odd_link_bounds.1 i j)
    (fun i ↦ by exact_mod_cast (odd_target_data a).2.1 i |>.2)
    (by intro i; norm_num) (oddExperiment a G hG) rfl (fun _ ↦ rfl)
    (fun ω h _ t _ ↦ ⟨(odd_stream a G hG ω h t).1,(odd_stream a G hG ω h t).2.2⟩)

/-- Admission, local closure and the original solver give the full native
score comparison. No path, winner, box membership or event is supplied. -/
theorem odd_event {Ω : Type*} [MeasurableSpace Ω] (a : Fin 4)
    (G : EquationGround Ω (Coord 15)) (hG : CompletedEquationGround G) :
    let E := oddExperiment a G hG
    ∃ good : Set Ω, MeasurableSet good ∧ 1-fullFailure 15≤G.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0:ℝ) 1, ∀ i,
        |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i-
          oddReference a t i|<1/10^50 := by
  let E := oddExperiment a G hG
  let B := oddPreparedBox a G hG
  obtain ⟨good,hm,_,hp,hg⟩ := B.event (by rfl)
  have hb : B.errorProbability≤fullFailure 15 := by
    unfold OwnBox.errorProbability
    change min 1 (0+∑ c ∈ Finset.univ.filter (fun c : Coord 15 ↦ innovationLoading c≠0),
      2*Real.exp (-(tiny^2/(2*(innovationLoading c)^2*1)))) ≤ fullFailure 15
    rw [zero_add]
    exact (min_le_right _ _).trans (full_bill 15 (H:=1) (by norm_num) (by norm_num))
  refine ⟨good,hm,by change 1-fullFailure 15≤E.ground.μ.real good; linarith,?_⟩
  intro ω hω t ht i
  have hh := odd_activity_path (by norm_num) oddLinks (oddStart a) 0 (1/1000) 2 oddMask
    (odd_admissible a) E rfl ω (hg ω hω).1 rfl
    (fun s hs ↦ ((hg ω hω).2 s hs).1)
    (fun s hs c ↦ (((hg ω hω).2 s hs).2 c).le)
    (fun j ↦ (oddInput a j:ℝ)) (oddReference a) (fun _ j ↦ (oddTarget a j:ℝ))
    (by exact_mod_cast (odd_input_data a).1)
    (fun j ↦ by exact_mod_cast odd_columns j)
    (fun j ↦ by exact_mod_cast odd_link_bounds.2 j)
    (odd_reference_continuous a) continuous_const (odd_reference_start a)
    (fun j s ↦ odd_reference_derivative a j s)
    (fun s _ j ↦ odd_reference_branch a s j)
    (fun s _ j ↦ odd_reference_target a s j)
    (fun h _ s _ ↦ ⟨(odd_stream a G hG ω h s).1,(odd_stream a G hG ω h s).2.1⟩)
  exact (hh t ht).2 i

theorem odd_failure_small : 4*fullFailure 15<1/1000000 := by
  have h := fullFailure_le 15
  norm_num [errorBudget,tiny] at h ⊢
  linarith

end
end MindFormal.ReasoningPreparations
