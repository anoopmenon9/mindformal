import MindFormal.Tools.A617Judgment.EpisodeJumpIntegral
import MindFormal.Tools.A617Judgment.EpisodeBound
set_option linter.style.header false

/-! The chronological jump sum equals the sum of the actual marked
increments, including at truncated horizons. -/
namespace MindFormal.A617Judgment.Episodes.FiniteJumps
noncomputable section
open MeasureTheory Filter Set
variable {I : Type*}

theorem jumpSum_append (f : I → ℝ → ℝ) (s : I) (a b : List (Event I)) :
    jumpSum f s (a ++ b) = jumpSum f s a + jumpSum f (evolve s a) b := by
  induction a generalizing s with
  | nil => simp [jumpSum,evolve]
  | cons e a ih =>
    simp only [List.cons_append,jumpSum,evolve,List.foldl_cons]
    rw [ih]
    dsimp only [evolve]
    ring

theorem jumpSum_actual (f : I → ℝ → ℝ) (s : I) (es : List (Event I))
    (hs : es.Pairwise (fun e g ↦ e.1 < g.1)) :
    jumpSum f s es = (es.map (fun e ↦
      f (e.2 (before s es e.1)) e.1 - f (before s es e.1) e.1)).sum := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨he,hs⟩ := List.pairwise_cons.1 hs
    have h0 : before s (e :: es) e.1 = s := by
      simp only [before,lt_self_iff_false,ite_false]
      exact before_none s es e.1 (fun g hg ↦ (he g hg).le)
    simp only [jumpSum,List.map_cons,List.sum_cons,h0]
    congr 1
    rw [ih (e.2 s) hs]
    congr 1
    apply List.map_congr_left
    intro g hg
    simp only [before,ite_eq_left (he g hg)]

theorem through_filter (s : I) (es : List (Event I)) {t H : ℝ} (ht : t ≤ H) :
    through s (es.filter fun e ↦ e.1 ≤ H) t = through s es t := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    by_cases he : e.1 ≤ H
    · simp only [List.filter_cons,decide_eq_true_eq,he,ite_true,through]
      exact ih _
    · have het : ¬e.1 ≤ t := fun h ↦ he (h.trans ht)
      simp only [List.filter_cons,decide_eq_true_eq,he,ite_false,through,ite_eq_right het]
      exact ih _

theorem before_filter (s : I) (es : List (Event I)) {t H : ℝ} (ht : t ≤ H) :
    before s (es.filter fun e ↦ e.1 ≤ H) t = before s es t := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    by_cases he : e.1 ≤ H
    · simp only [List.filter_cons,decide_eq_true_eq,he,ite_true,before]
      exact ih _
    · have het : ¬e.1 < t := fun h ↦ he (h.le.trans ht)
      simp only [List.filter_cons,decide_eq_true_eq,he,ite_false,before,ite_eq_right het]
      exact ih _

theorem evolve_filter (s : I) (es : List (Event I)) (H : ℝ) :
    evolve s (es.filter fun e ↦ e.1 ≤ H) = through s es H := by
  rw [← through_all s _ H (fun e he ↦ of_decide_eq_true (List.mem_filter.1 he).2)]
  exact through_filter s es le_rfl

theorem jumpSum_bound (f : I → ℝ → ℝ) (s : I) (es : List (Event I)) {B : ℝ}
    (hf : ∀ e ∈ es, ∀ i, |f i e.1| ≤ B) : |jumpSum f s es| ≤ 2*B*es.length := by
  induction es generalizing s with
  | nil => simp [jumpSum]
  | cons e es ih =>
    have h1 := hf e (by simp) (e.2 s)
    have h2 := hf e (by simp) s
    have h3 := ih (e.2 s) (fun e he ↦ hf e (by simp [he]))
    simp only [jumpSum,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc
      |f (e.2 s) e.1-f s e.1+jumpSum f (e.2 s) es|
        ≤ |f (e.2 s) e.1-f s e.1|+|jumpSum f (e.2 s) es| := abs_add_le _ _
      _ ≤ |f (e.2 s) e.1|+|f s e.1|+|jumpSum f (e.2 s) es| :=
        add_le_add (abs_sub _ _) le_rfl
      _ ≤ 2*B*(es.length+1) := by linarith

theorem through_ae_eq_before (s : I) (es : List (Event I)) :
    through s es =ᵐ[volume] before s es := by
  have hn : ∀ᵐ t : ℝ, ∀ e ∈ es, t ≠ e.1 := by
    induction es with
    | nil => simp
    | cons e es ih =>
      filter_upwards [volume.ae_ne e.1,ih] with t ht hi f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact ht
      · exact hi f hf
  filter_upwards [hn] with t ht
  apply through_eq_before
  intro e he
  exact ⟨fun h ↦ lt_of_le_of_ne h (ht e he).symm,fun h ↦ h.le⟩

end
end MindFormal.A617Judgment.Episodes.FiniteJumps
