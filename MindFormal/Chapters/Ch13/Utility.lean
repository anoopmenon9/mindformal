import MindFormal.Chapters.Ch13.HeldRace
import MindFormal.Run.ComparisonRace
set_option linter.style.header false

namespace MindFormal.Choice
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- RT1.16: each kind keeps its own finite-dose factor. The stated
calibration makes the complete signed read contrast a common positive
multiple of expected delivered utility. No money calibration is inferred. -/
theorem utility_calibration {A K D : Type*} [Fintype K] [Fintype D]
    (prob : A → D → ℝ) (delivery : D → K → ℝ)
    (read factor weight offset : K → ℝ) (scale : ℝ)
    (calibrated : ∀ b, read b * factor b = scale * weight b) (i j : A) :
    (∑ b, read b * (offset b + factor b * ∑ c, prob i c * delivery c b)) -
      (∑ b, read b * (offset b + factor b * ∑ c, prob j c * delivery c b)) =
      scale * ((∑ c, prob i c * ∑ b, weight b * delivery c b) -
        ∑ c, prob j c * ∑ b, weight b * delivery c b) := by
  simp only [mul_add,Finset.sum_add_distrib,add_sub_add_left_eq_sub]
  simp_rw [← mul_assoc,calibrated,mul_assoc,← Finset.mul_sum]
  have swap (a : A) : (∑ b, weight b * ∑ c, prob a c * delivery c b) =
      ∑ c, prob a c * ∑ b, weight b * delivery c b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [swap i,swap j]
  ring

/-- The component calibration is necessary when all delivery contrasts
are tested; testing basis vectors isolates every separate response factor. -/
theorem utility_calibration_iff {K : Type*} [Fintype K]
    (read factor weight : K → ℝ) (scale : ℝ) :
    (∀ d : K → ℝ, (∑ b, read b * factor b * d b) = scale * ∑ b, weight b * d b) ↔
      ∀ b, read b * factor b = scale * weight b := by
  classical
  refine ⟨fun h b ↦ ?_,fun h d ↦ ?_⟩
  · simpa using h (fun c ↦ if c = b then 1 else 0)
  · simp_rw [h,mul_assoc,← Finset.mul_sum]

/-- Equal positive query targets turn a strictly larger calibrated utility
into a strictly earlier finite comparison hit. Native conclusions additionally
pay the computed score and race margins below. -/
theorem utility_arrival {ν target bar offset scale Ui Uj : ℝ}
    (hν : 0 < ν) (hscale : 0 < scale) (hU : Uj < Ui)
    (hi : 0 < bar - (offset + scale * Ui))
    (hj : bar - (offset + scale * Uj) < target) :
    passageTime ν target 0 (bar - (offset + scale * Ui)) <
      passageTime ν target 0 (bar - (offset + scale * Uj)) := by
  have hneed : bar - (offset + scale * Ui) < bar - (offset + scale * Uj) := by nlinarith
  have hT : 0 < target := hi.trans (hneed.trans hj)
  apply lt_of_le_of_ne
  · exact (reference_race_from_rest hν hi (hneed.trans hj) (hi.trans hneed) hj).mpr
      (div_le_div_of_nonneg_right hneed.le hT.le)
  · intro he
    have hh := (reference_race_from_rest hν (hi.trans hneed) hj hi (hneed.trans hj)).mp he.ge
    exact (not_le_of_gt ((div_lt_div_iff_of_pos_right hT).mpr hneed)) hh

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- RT1.16's actual consequence: equal reference activities, a common
positive utility calibration and gaps exceeding both score bills certify
the utility-best first act with the full own-noise probability bill.
Before-window and deadline qualification are separate entry holds. -/
theorem utility_first_own {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    {B : OwnBox E H} {C : LoadComparison B} (R : OutputComparison C)
    (hH : H ≤ E.horizon) (w : Fin N) {L U scale : ℝ}
    (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ H) (hw : E.mind.reads.outputs w = true)
    (hscale : 0 < scale)
    (utility : Fin N → ℝ) (common : ℝ → ℝ)
    (calibrated : ∀ t ∈ Icc L U, ∀ i, R.score t i = common t + scale * utility i)
    (gap : ∀ t ∈ Icc L U, ∀ j, j ≠ w → E.mind.reads.outputs j = true →
      (R.error t j + R.error t w) / scale < utility w - utility j)
    (before : ∀ t ∈ Ico (0 : ℝ) L, ∀ j, E.mind.reads.outputs j = true →
      R.score t j + R.error t j < E.mind.reads.actionBar)
    (qualifies : E.mind.reads.actionBar ≤ R.score U w - R.error U w) :
    1 - B.errorProbability ≤ E.ground.μ.real
      {ω | ∃ t ∈ Icc L U, E.supportRecord H false 0 ω = (t, Sum.inl w)} := by
  apply R.first_probability hH w hL hLU hU hw before qualifies
  intro t ht j hj hout
  rw [calibrated t ht j,calibrated t ht w]
  have hg := (div_lt_iff₀ hscale).mp (gap t ht j hj hout)
  nlinarith

/-- RT1.17: the exact routing residual, on the actual full forecast.
Repeated consequence labels are summed. Every unrouted valued content
remains in the residual, rather than being deleted from III. -/
theorem routing_residual_own {S : Type*} [Fintype S]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ)
    (label : S → Fin N) (weight : S → ℝ) (b : Fin n) (a : T) :
    (∑ i, (E.supportHistory ω).p t i * (E.supportHistory ω).v t i b a) -
      (∑ s, weight s * (E.supportHistory ω).v t (label s) b a) =
      ∑ i, ((E.supportHistory ω).p t i - ∑ s, if label s = i then weight s else 0) *
        (E.supportHistory ω).v t i b a := by
  classical
  simp only [sub_mul,Finset.sum_sub_distrib]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp [ite_mul]

/-- Vanishing full routing residual and common state weights give subjective
expectation, kind by kind, on the actual moving value bank. -/
theorem subjective_forecast_own {S : Type*} [Fintype S]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ)
    (label : S → Fin N) (p : S → ℝ) (mass : ℝ) (b : Fin n) (a : T)
    (routing : (∑ i, ((E.supportHistory ω).p t i -
      ∑ s, if label s = i then mass * p s else 0) * (E.supportHistory ω).v t i b a) = 0) :
    (∑ i, (E.supportHistory ω).p t i * (E.supportHistory ω).v t i b a) =
      mass * ∑ s, p s * (E.supportHistory ω).v t (label s) b a := by
  have h := routing_residual_own E ω t label (fun s ↦ mass * p s) b a
  rw [routing] at h
  simpa only [mul_assoc,← Finset.mul_sum] using sub_eq_zero.mp h

/-- Sure-thing cancellation is exact with common state weights and common
consequence values. It is not a statement that the native pool fixes them. -/
theorem sure_thing {S D : Type*} [Fintype S] (p : S → ℝ) (u : D → ℝ)
    (f g : S → D) (event : Finset S) (agree : ∀ s ∉ event, f s = g s) :
    (∑ s, p s * u (f s)) - (∑ s, p s * u (g s)) =
      ∑ s ∈ event, p s * (u (f s) - u (g s)) := by
  classical
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro s _ hs
  rw [agree s hs,sub_self,mul_zero]

/-- A finite subjective table is evaluated by the native maximum/priority
rule at a qualified comparison release. Its exact feasibility constraints
use one common p and u across rows, including any declared outside act.
This is an observational representation test, not an identification of
native probabilities or an acquisition assertion. -/
theorem subjective_table_test {S D : Type*} [Fintype S] {M K : ℕ}
    (acts : Fin M → Fin K → S → D) (p : S → ℝ) (u : D → ℝ)
    (chosen : Fin M → Fin K)
    (search : ∀ m, NativeSearch (fun _ _ ↦ (0 : ℝ))
      (fun _ i ↦ ∑ s, p s * u (acts m i s)) 0 0) :
    (∀ m, (search m).event = some (0,chosen m)) ↔
      ∀ m j, (∑ s, p s * u (acts m j s)) ≤ ∑ s, p s * u (acts m (chosen m) s) ∧
        ((∑ s, p s * u (acts m j s)) = ∑ s, p s * u (acts m (chosen m) s) → chosen m ≤ j) := by
  simp only [native_release_iff (search _) le_rfl,le_refl,true_implies,true_and]
  constructor
  · intro h m j
    exact ⟨(h m).1 j,(h m).2 j⟩
  · intro h m
    exact ⟨fun j ↦ (h m j).1,fun j ↦ (h m j).2⟩

/-- The finite comparison searches above are constructed for any state
weights and consequence values. No table winner is supplied to the solver. -/
theorem subjective_search_exists {S D : Type*} [Fintype S] {M K : ℕ}
    (acts : Fin M → Fin K → S → D) (p : S → ℝ) (u : D → ℝ) (m : Fin M) :
    Nonempty (NativeSearch (fun _ _ ↦ (0 : ℝ))
      (fun _ i ↦ ∑ s, p s * u (acts m i s)) 0 0) :=
  native_search_exists _ _ _ _ (fun _ ↦ continuousOn_const)

/-- Evaluation of a finite subjective table, constructed from its primitive
state weights and utilities, with no supplied winner or search object. -/
def subjective_search {S D : Type*} [Fintype S] {M K : ℕ}
    (acts : Fin M → Fin K → S → D) (p : S → ℝ) (u : D → ℝ) (m : Fin M) :
    NativeSearch (fun _ _ ↦ (0 : ℝ))
      (fun _ i ↦ ∑ s, p s * u (acts m i s)) 0 0 :=
  Classical.choice (subjective_search_exists acts p u m)

/-- RT1.17 finite feasibility, with one normalized nonnegative probability
vector and one utility function shared by every row. Evaluation and finite
inequalities are equivalent, including the fixed priority at equal utilities.
This is an observational comparison, not an identification of native weights. -/
theorem subjective_feasibility {S D : Type*} [Fintype S] {M K : ℕ}
    (acts : Fin M → Fin K → S → D) (chosen : Fin M → Fin K) :
    (∃ (p : S → ℝ) (u : D → ℝ), ((∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1) ∧
      ∀ m, (subjective_search acts p u m).event = some (0, chosen m)) ↔
    (∃ (p : S → ℝ) (u : D → ℝ), ((∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1) ∧
      ∀ m j, (∑ s, p s * u (acts m j s)) ≤ ∑ s, p s * u (acts m (chosen m) s) ∧
        ((∑ s, p s * u (acts m j s)) = ∑ s, p s * u (acts m (chosen m) s) → chosen m ≤ j)) := by
  exact exists_congr fun p ↦ exists_congr fun u ↦
    and_congr_right fun _ ↦ subjective_table_test acts p u chosen (subjective_search acts p u)

end
end MindFormal.Choice
