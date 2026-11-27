import MindFormal.Run.A641Practice.Query
import MindFormal.Tools.A641Practice.QueryEntry

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set Filter
open scoped BigOperators Topology
variable {C T Λ : Type*} {n : ℕ} [Fintype C]

/-- AS6's declared held-link, held-support query comparison. Every
transformed numerator outside the presented factors and outcome is
charged to L. These are comparison conditions, separately restored to
a moving native history only by its complete finite enclosure. -/
structure HeldQueryComparison (d : MindDriftData C n T Λ)
    (factors : Finset C) (outcome : C) (L z w : ℝ) where
  input : ℝ → C → ℝ
  pulse : ℝ → C → ℝ
  state : ℝ → MindState C n T Λ
  nonempty : factors.Nonempty
  distinct : outcome ∉ factors
  background_positive : 0 < L
  support_positive : 0 < z
  link_nonnegative : 0 ≤ w
  relu : ∀ r, d.transform.ψ r=max r 0
  nonnegative : ∀ t, 0 ≤ t → ∀ i, 0 ≤ mindActivity (state t) i
  zero : ∀ i, i=outcome ∨ i ∈ factors → mindActivity (state 0) i=0
  links : ∀ t, 0 ≤ t → ∀ j ∈ factors, mindRelation (state t) outcome j=w
  transformed : ∀ t, 0 ≤ t → ∀ j ∈ factors,
    assembledInputs d (input t) (pulse t) (state t) j=z
  other_raw : ∀ t, 0 ≤ t →
    rawInput (fun j ↦ d.drive (input t j) (pulse t j) (mindValue (state t) j))
      (fun j ↦ d.residue (mindTrace (state t) j)) (mindRelation (state t))
      (mindActivity (state t)) outcome-
      (∑ j ∈ factors, mindRelation (state t) outcome j*mindActivity (state t) j)=0
  other_pool : ∀ t, 0 ≤ t → queryOtherPool d (input t) (pulse t) (state t) factors outcome=L
  equation : ∀ t, 0 ≤ t → ∀ i, i=outcome ∨ i ∈ factors →
    HasDerivWithinAt (fun s ↦ mindActivity (state s) i)
      (d.activity.ν*(normalizedTarget d.activity.σ d.activity.g
        (assembledInputs d (input t) (pulse t) (state t)) i-mindActivity (state t) i))
      (Ici 0) t

namespace HeldQueryComparison
variable {d : MindDriftData C n T Λ} {factors : Finset C} {outcome : C} {L z w : ℝ}
  (Q : HeldQueryComparison d factors outcome L z w)

def cueIndex : C := Q.nonempty.choose
theorem cueIndex_mem : Q.cueIndex ∈ factors := Q.nonempty.choose_spec
def cue (t : ℝ) : ℝ := mindActivity (Q.state t) Q.cueIndex
def U (_Q : HeldQueryComparison d factors outcome L z w) : ℝ := L+(factors.card:ℝ)*z
def a (_Q : HeldQueryComparison d factors outcome L z w) : ℝ := (factors.card:ℝ)*w
def response (t : ℝ) : ℝ := mindActivity (Q.state t) outcome

theorem cue_equal {j : C} (hj : j ∈ factors) :
    ∀ t, 0 ≤ t → mindActivity (Q.state t) j=Q.cue t := by
  apply same_target_activity
    (fun t ↦ max (z/pool d.activity.σ (assembledInputs d (Q.input t) (Q.pulse t) (Q.state t))-d.activity.g) 0)
    _ _ d.activity.ν
    (by change mindActivity (Q.state 0) j=mindActivity (Q.state 0) Q.cueIndex
        rw [Q.zero j (Or.inr hj),Q.zero Q.cueIndex (Or.inr Q.cueIndex_mem)])
  · intro t ht
    simpa only [normalizedTarget,Q.transformed t ht j hj] using Q.equation t ht j (Or.inr hj)
  · intro t ht
    dsimp only [cue]
    change HasDerivWithinAt (fun s ↦ mindActivity (Q.state s) Q.cueIndex) _ _ _
    simpa only [normalizedTarget,Q.transformed t ht Q.cueIndex Q.cueIndex_mem] using
      Q.equation t ht Q.cueIndex (Or.inr Q.cueIndex_mem)

theorem frame {t : ℝ} (ht : 0 ≤ t) :
    CompleteQueryFrame d (Q.input t) (Q.pulse t) (Q.state t) factors outcome z w (Q.cue t) where
  nonempty := Q.nonempty
  distinct := Q.distinct
  support_positive := Q.support_positive
  link_nonnegative := Q.link_nonnegative
  cue_nonnegative := Q.nonnegative t ht Q.cueIndex
  relu := Q.relu
  links := Q.links t ht
  cues := fun _j hj ↦ Q.cue_equal hj t ht
  transformed := Q.transformed t ht
  other_raw := Q.other_raw t ht

theorem pool_eq {t : ℝ} (ht : 0 ≤ t) :
    pool d.activity.σ (assembledInputs d (Q.input t) (Q.pulse t) (Q.state t))=
      Q.U+Q.a*Q.cue t := by
  rw [(Q.frame ht).pool_eq,Q.other_pool t ht]
  rfl

theorem U_positive : 0 < Q.U := by
  exact add_pos_of_pos_of_nonneg Q.background_positive
    (mul_nonneg (Nat.cast_nonneg _) Q.support_positive.le)

theorem a_nonnegative : 0 ≤ Q.a := mul_nonneg (Nat.cast_nonneg _) Q.link_nonnegative

theorem cue_equation {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt Q.cue
    (d.activity.ν*(queryCue Q.U Q.a d.activity.g z (Q.cue t)-Q.cue t)) (Ici 0) t := by
  have he := Q.equation t ht Q.cueIndex (Or.inr Q.cueIndex_mem)
  rw [normalizedTarget,Q.transformed t ht Q.cueIndex Q.cueIndex_mem,Q.pool_eq ht] at he
  exact he

theorem response_equation {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt Q.response
    (d.activity.ν*(queryOutcome Q.U Q.a d.activity.g (Q.cue t)-Q.response t)) (Ici 0) t := by
  have he := Q.equation t ht outcome (Or.inl rfl)
  rw [normalizedTarget,(Q.frame ht).outcome_input,Q.pool_eq ht] at he
  exact he

theorem target_eq {t : ℝ} (ht : 0 ≤ t) :
    normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (Q.input t) (Q.pulse t) (Q.state t)) outcome=
      queryOutcome Q.U Q.a d.activity.g (Q.cue t) := by
  rw [normalizedTarget,(Q.frame ht).outcome_input,Q.pool_eq ht]
  rfl

theorem positive_branch (hz : d.activity.g*Q.U < z) {α : ℝ} (hα : 0 < α) :
    let r := queryCueRoot Q.U Q.a d.activity.g z
    let H := queryOutcome Q.U Q.a d.activity.g r
    Q.a*r=queryRaw Q.U Q.a d.activity.g z ∧
    (∀ t, 0 ≤ t → Q.cue t ≤ r) ∧ MonotoneOn Q.cue (Ici 0) ∧
    Tendsto Q.cue atTop (𝓝 r) ∧
    MonotoneOn (fun t ↦ queryOutcome Q.U Q.a d.activity.g (Q.cue t)) (Ici 0) ∧
    ((∃ t, 0 ≤ t ∧ α ≤ Q.response t) ↔ α < H) := by
  dsimp only
  have hx := fun t ht ↦ Q.nonnegative t ht Q.cueIndex
  have hx0 : Q.cue 0=0 := Q.zero _ (Or.inr Q.cueIndex_mem)
  have hf := query_flow Q.U_positive Q.a_nonnegative d.activity.g_pos.le hz
    d.activity.ν_pos Q.cue hx hx0 (fun _ ht ↦ Q.cue_equation ht)
  have ht := query_target_limit Q.U_positive Q.a_nonnegative d.activity.g_pos.le hz
    d.activity.ν_pos Q.cue hx hx0 (fun _ ht ↦ Q.cue_equation ht)
  refine ⟨(query_cue_root Q.U_positive Q.a_nonnegative d.activity.g_pos.le hz).2.1,
    hf.1,hf.2.1,hf.2.2.2,?_,?_⟩
  · intro s hs t ht hst
    exact query_outcome_monotone Q.U_positive Q.a_nonnegative (hx s hs) (hx t ht)
      (hf.2.1 hs ht hst)
  · exact forced_activity_entry _ _ d.activity.ν_pos (le_max_right _ _) hα
      (Q.zero _ (Or.inl rfl)) ht.1 ht.2 (fun _ hs ↦ Q.response_equation hs)

theorem clipped_branch (hz : z ≤ d.activity.g*Q.U) :
    ∀ t, 0 ≤ t → (∀ j ∈ factors, mindActivity (Q.state t) j=0) ∧ Q.response t=0 := by
  have hf0 : queryCue Q.U Q.a d.activity.g z 0=0 := by
    simp only [queryCue,mul_zero,add_zero]
    rw [max_eq_right]
    rw [sub_nonpos,div_le_iff₀ Q.U_positive]
    exact hz
  have hf := decreasing_target_flow (queryCue Q.U Q.a d.activity.g z) Q.cue
    d.activity.ν_pos le_rfl hf0
    (query_cue_antitone Q.U_positive Q.a_nonnegative Q.support_positive.le)
    (fun t ht ↦ Q.nonnegative t ht Q.cueIndex) (Q.zero _ (Or.inr Q.cueIndex_mem))
    (fun _ ht ↦ Q.cue_equation ht)
  have hc t (ht : 0 ≤ t) : Q.cue t=0 :=
    le_antisymm (hf.1 t ht) (Q.nonnegative t ht Q.cueIndex)
  have ht0 t (ht : 0 ≤ t) : queryOutcome Q.U Q.a d.activity.g (Q.cue t)=0 := by
    rw [hc t ht]
    simp only [queryOutcome,mul_zero,add_zero,zero_div,zero_sub,max_eq_right (neg_nonpos.mpr d.activity.g_pos.le)]
  have hb := forced_activity_upper (fun t ↦ queryOutcome Q.U Q.a d.activity.g (Q.cue t))
    Q.response d.activity.ν_pos (Q.zero _ (Or.inl rfl))
    (H := 0) (fun t ht ↦ le_of_eq (ht0 t ht)) (fun _ ht ↦ Q.response_equation ht)
  intro t ht
  refine ⟨fun j hj ↦ (Q.cue_equal hj t ht).trans (hc t ht),?_⟩
  exact le_antisymm (by simpa only [zero_mul] using hb t ht) (Q.nonnegative t ht outcome)

end HeldQueryComparison
end
end MindFormal.A641Practice
