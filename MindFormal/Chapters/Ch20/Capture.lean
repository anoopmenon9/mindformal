import MindFormal.Chapters.Ch08.ValueWriter
import MindFormal.Chapters.Ch13.Requirement
import MindFormal.Chapters.Ch07Concepts.ConceptRuns
import MindFormal.Chapters.Ch07Concepts.TargetAlgebra
import MindFormal.Equations.AwarenessBudget
import MindFormal.Run.OwnLinearNoise

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.Capture
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- CA1's complete forecast rate includes the actual presence derivative. -/
def forecastRate (d : MindDriftData (Fin N) n T Λ)
    (s : MindState (Fin N) n T Λ) (a : T) (b : Fin n) : ℝ :=
  ∑ j, (d.presence (mindTrace s j) / d.τ a - assembledPresenceRate d s j) *
    mindValue s j b a

omit [Fintype T] in
theorem residual_forecast (d : MindDriftData (Fin N) n T Λ)
    (u : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (a : T) (b : Fin n) :
    assembledResidual d u s a b = d.reward u b - forecastRate d s a b := by
  simp only [assembledResidual,forecastRate,sub_mul,Finset.sum_sub_distrib]
  ring

/-- CA1: systematic III writing has exactly the sign of credited
presence times the full response. This is the actual drift, not a claim
that a noisy sample path is monotone. The integrated and two-content
identities are actual_value_accounting and actual_pair_contrast. -/
theorem value_credit_sign (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : ℝ) (p : Fin N) (b : Fin n) (a : T) :
    let G := E.supportHistory ω
    0 < assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (p,b,a)))) ↔
      0 < G.data.presence (mindTrace (G.state t) p) *
        (G.data.η b * G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b) := by
  dsimp only
  rw [valueDrift_eq,mul_assoc]

/-- CA1: with identity response, positive current presence gives all
three drift signs by comparing primary delivery with the full forecast. -/
theorem identity_credit_signs (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : ℝ) (p : Fin N) (b : Fin n) (a : T)
    (hk : ∀ z, E.mind.response z = z)
    (hp : 0 < E.mind.presence (mindTrace ((E.supportHistory ω).state t) p)) :
    let G := E.supportHistory ω
    let v := assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (p,b,a))))
    (0 < v ↔ forecastRate G.data (G.state t) a b < G.data.reward (G.input t) b) ∧
    (v = 0 ↔ G.data.reward (G.input t) b = forecastRate G.data (G.state t) a b) ∧
    (v < 0 ↔ G.data.reward (G.input t) b < forecastRate G.data (G.state t) a b) := by
  dsimp only
  rw [valueDrift_eq]
  have he : (E.supportHistory ω).data.response = E.mind.response := rfl
  rw [he,hk,residual_forecast]
  have hc : 0 < (E.supportHistory ω).data.presence
      (mindTrace ((E.supportHistory ω).state t) p) * (E.supportHistory ω).data.η b :=
    mul_pos hp (E.admission.learning_positive b)
  exact ⟨by rw [mul_pos_iff_of_pos_left hc,sub_pos],
    by rw [mul_eq_zero,or_iff_right hc.ne',sub_eq_zero],
    ⟨fun h ↦ by
      by_contra hn
      exact (not_lt_of_ge (mul_nonneg hc.le (sub_nonneg.mpr (le_of_not_gt hn)))) h,
      fun h ↦ mul_neg_of_pos_of_neg hc (sub_neg.mpr h)⟩⟩

/-- CA2: the actual IV or V mark is exactly its complete qualification,
first-hit, maximal-score and instance-priority test. Both clocks and every
native release are included; focus uses the awareness/attention minimum,
output uses its own mask and threshold and does not require awareness. -/
theorem native_selection_iff (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (H : ℝ≥0) (c : Bool) (k : ℕ) (t : ℝ) (p : Fin N) :
    let G := E.supportHistory ω
    let S := G.native H c
    (S.search k).event = some (t,p) ↔
      S.release k ≤ t ∧ t ≤ H ∧ 0 ≤ G.reads.guards c (G.realPath t) p ∧
      (∀ s, S.release k ≤ s → s < t → ∀ j, G.reads.guards c (G.realPath s) j < 0) ∧
      (∀ j, 0 ≤ G.reads.guards c (G.realPath t) j →
        G.reads.scores c (G.realPath t) j ≤ G.reads.scores c (G.realPath t) p) ∧
      (∀ j, 0 ≤ G.reads.guards c (G.realPath t) j →
        G.reads.scores c (G.realPath t) j = G.reads.scores c (G.realPath t) p → p ≤ j) :=
  native_event_iff _ p

/-- CA2's IV and V qualifications unpack the actual primitive reads. -/
theorem qualifications (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (p : Fin N) :
    let G := E.supportHistory ω
    (0 ≤ G.reads.guards true (G.realPath t) p ↔
      E.mind.reads.awarenessBar ≤ G.x t p ∧ E.mind.reads.attentionBar ≤
        E.mind.reads.attention (physicalReadState p (G.realPath t))) ∧
    (0 ≤ G.reads.guards false (G.realPath t) p ↔ E.mind.reads.outputs p = true ∧
      E.mind.reads.actionBar ≤ E.mind.reads.output (physicalReadState p (G.realPath t))) := by
  dsimp only
  constructor
  · change 0 ≤ min (_ - _) (_ - _) ↔ _
    rw [le_min_iff,sub_nonneg,sub_nonneg]
    rfl
  · change (0 ≤ if E.mind.reads.outputs p then _ - _ else -1) ↔ _
    cases E.mind.reads.outputs p <;> simp
    rfl

/-- CA3: exact clipped changes retain both branches. On two positive
branches they reduce to the signed complete-pool share change. -/
theorem clipped_share_change (J P dJ dP g : ℝ) (hP : P ≠ 0) (hP' : P + dP ≠ 0) :
    max ((J + dJ) / (P + dP) - g) 0 - max (J / P - g) 0 =
      max (J / P - g + (P * dJ-J * dP) / (P * (P + dP))) 0 - max (J / P - g) 0 := by
  have h := SupportRead.share_change J P dJ dP hP hP'
  congr 2
  linarith

theorem active_share_change (J P dJ dP g : ℝ) (hP : P ≠ 0) (hP' : P + dP ≠ 0)
    (h0 : 0 ≤ J / P - g) (h1 : 0 ≤ (J + dJ) / (P + dP) - g) :
    max ((J + dJ) / (P + dP) - g) 0 - max (J / P - g) 0 =
      (P * dJ-J * dP) / (P * (P + dP)) := by
  rw [max_eq_left h0,max_eq_left h1]
  have h := SupportRead.share_change J P dJ dP hP hP'
  linarith

/-- CA3's single proxy increment: every other numerator stays fixed;
the clipped fall stops at zero. The signed formula on active branches
is active_share_change with dJ=0. -/
theorem single_increment (J P Δ g : ℝ) (hP : 0 < P) (hP' : 0 < P + Δ)
    (hJ : 0 ≤ J) (hΔ : 0 ≤ Δ) :
    max (J/(P + Δ) - g) 0 = max (J / P - g - J * Δ/(P * (P + Δ))) 0 ∧
      max (J/(P + Δ) - g) 0 ≤ max (J / P - g) 0 := by
  have h := SupportRead.share_change J P 0 Δ hP.ne' hP'.ne'
  simp only [add_zero,mul_zero,zero_sub,neg_div] at h
  constructor
  · congr 1
    linarith
  · apply max_le_max _ le_rfl
    have hn : 0 ≤ J * Δ/(P * (P + Δ)) := div_nonneg (mul_nonneg hJ hΔ) (mul_pos hP hP').le
    linarith

/-- CA4 on every actual complete support vector. Positive g is a
primitive activity parameter, so the zero-support case needs no extra
denominator assumption. The rest of the pool includes every rival. -/
theorem target_suppression_iff (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (t : ℝ) (d p : Fin N) {α : ℝ} (hα : 0 ≤ α) :
    (E.supportHistory ω).target d t ≤ α ↔
      (E.supportHistory ω).J t d / (E.mind.activity.g + α) -
        restLoad E.mind.activity.σ ((E.supportHistory ω).J t) p ≤
      (E.supportHistory ω).J t p := by
  let G := E.supportHistory ω
  have hP : 0 < pool E.mind.activity.σ (G.J t) := E.support_pool_pos ω t
  have hg : 0 < E.mind.activity.g + α := add_pos_of_pos_of_nonneg E.mind.activity.g_pos hα
  change max (G.J t d / pool E.mind.activity.σ (G.J t) - E.mind.activity.g) 0 ≤ α ↔ _
  rw [max_le_iff,and_iff_left hα,sub_le_iff_le_add,div_le_iff₀ hP,
    sub_le_iff_le_add,div_le_iff₀ hg]
  rw [pool_eq_self_add_rest E.mind.activity.σ (G.J t) p]
  constructor <;> intro h <;> nlinarith

/-- CA4: required share at least one makes target suppression automatic. -/
theorem target_suppression_automatic (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (t : ℝ) (d : Fin N) {α : ℝ}
    (hg : 1 ≤ E.mind.activity.g + α) : (E.supportHistory ω).target d t ≤ α := by
  have hp : 0 < α := by have := E.mind.activity.g_lt_one; linarith
  exact (target_lt_of_required ((E.supportHistory ω).J t) d E.mind.activity.σ_pos
    (fun _ ↦ E.mind.transform.nonneg _) hp hg).le

theorem zero_support_iff (E : StateExperiment Ω N n T Λ J)
    (ω : Ω) (t : ℝ) (d p : Fin N) :
    (E.supportHistory ω).target d t = 0 ↔
      (E.supportHistory ω).J t d / E.mind.activity.g -
        restLoad E.mind.activity.σ ((E.supportHistory ω).J t) p ≤
      (E.supportHistory ω).J t p := by
  have hz : 0 ≤ (E.supportHistory ω).target d t := le_max_right _ _
  simpa only [add_zero,le_antisymm_iff, hz, and_true] using
    target_suppression_iff E ω t d p (α := 0) le_rfl

end
end MindFormal.Capture
