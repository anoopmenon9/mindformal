import MindFormal.Example.A617Transaction.MoneyTraining
import MindFormal.Example.ReceiptTiming.ActualNative
import MindFormal.Example.ReceiptTiming.StreamComparison
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A617Transaction.Money
noncomputable section
open Set MeasureTheory ReceiptTiming
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def packet (ε p : ℝ) : Content → ℝ := factoredInput ε (delivery p) (singleCue b)
def redeemed (ε p : ℝ) (h : ℝ × FiniteActionHistory Content) : Content → ℝ :=
  if h.1 ≤ 0 ∨ ConditionalRoutes.windowLabel 0 0 b h.2 then packet ε p else 0

theorem packet_nonnegative {ε p : ℝ} (hε : 0 ≤ ε) (hp : 0 ≤ p) : 0 ≤ packet ε p := by
  intro i
  fin_cases i
  · norm_num [packet,factoredInput,delivery,singleCue,b]
  · norm_num [packet,factoredInput,delivery,singleCue,b]
  · simpa [packet,factoredInput,delivery] using mul_nonneg hε hp
  · simp [packet,factoredInput,delivery]

theorem redeemed_measurable (ε p : ℝ) : Measurable (redeemed ε p) :=
  Measurable.ite
    ((measurableSet_le measurable_fst measurable_const).union
      ((ConditionalRoutes.windowLabel_measurable 0 0 b).preimage measurable_snd))
    measurable_const measurable_const

variable {Ω : Type*} [MeasurableSpace Ω]

def world {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p) (G : EquationGround Ω Source) :
    ConstructedWorld (mind ε) G :=
  boundedHistoryWorld (mind ε) G rfl (redeemed ε p) (redeemed_measurable ε p)
    (‖packet ε p‖+1) (by positivity) (by
      intro h i
      have hn := packet_nonnegative hε.le hp i
      have hb := norm_le_pi_norm (packet ε p) i
      rw [Real.norm_eq_abs,abs_of_nonneg hn] at hb
      unfold redeemed
      split_ifs
      · exact ⟨hn,hb.trans (le_add_of_nonneg_right (by norm_num))⟩
      · exact ⟨le_rfl,by change (0:ℝ)≤‖packet ε p‖+1; positivity⟩)

def experiment {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (H : ℝ≥0) :
    StateExperiment Ω 4 2 Unit Unit Source where
  mind := mind ε
  admission := admission hε
  ground := G
  completed := hG
  world := world hε hp G
  start := ⟨fun _ ↦ start,measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := H
  radius := 1
  radius_pos := by norm_num
  inputBound := ⟨‖packet ε p‖+1,by positivity⟩
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ ε
  bound_pos := fun _ ↦ hε
  amp_bound := fun c _ _ _ _ ↦ loading_sq ε c

def finite {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω) :=
  ((experiment hε hp G hG H).supportHistory ω).toFinite H

theorem blank {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω) :
    ((experiment hε hp G hG H).supportHistory ω).state 0=0 := physicalGlobal_state_zero _

/-- The redemption is a native V act derived from the blank state and
fixed priority. The world then uses its strict-past record to open delivery. -/
theorem redemption {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω) :
    ((((experiment hε hp G hG H).supportHistory ω).native H false).search 0).event=some (0,b) := by
  let E := experiment hε hp G hG H
  let D := E.supportHistory ω
  let S := D.native H false
  have hr : S.release 0=0 := S.initial_release
  have hz : D.state 0=0 := blank hε hp G hG H ω
  have hg (i : Content) : D.reads.guards false (D.realPath 0) i=if i<2 then (1:ℝ) else -1 := by
    change (mind ε).reads.guards false (D.realPath 0) i=_
    rw [action_guard]
    change (if i<2 then mindActivity (D.state 0) i+mindValue (D.state 0) i 0 ()-
      mindValue (D.state 0) i 1 ()+1 else -1)=_
    rw [hz]
    simp [mindActivity,mindValue]
  have hs (i : Content) : D.reads.scores false (D.realPath 0) i=0 := by
    change (mind ε).reads.scores false (D.realPath 0) i=_
    rw [action_score]
    change mindActivity (D.state 0) i+mindValue (D.state 0) i 0 ()-mindValue (D.state 0) i 1 ()=_
    rw [hz]
    simp [mindActivity,mindValue]
  have he := qualified_release_priority (S.search 0)
    (by rw [hr]; exact H.coe_nonneg) b
    (by rw [hr,hg]; norm_num [b])
    (by intro j _; rw [hr,hs,hs]) (by intro j _ _; exact Fin.zero_le _)
  simpa only [hr] using he

theorem delivered {ε p : ℝ} (hε : 0 < ε) (hp : 0 ≤ p)
    (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω)
    (hgood : (experiment hε hp G hG H).own.data.toPhysicalNoiseData.Good ω) (t : ℝ) :
    let D := finite hε hp G hG H ω
    D.world.input (D.coupledHistory false).val t=packet ε p := by
  let D := finite hε hp G hG H ω
  have hfirst : (D.coupledHistory false).val.val 0=(0,Sum.inl b) :=
    ((experiment hε hp G hG H).support_record_event_iff H false 0 ω 0 b).mpr
      (redemption hε hp G hG H ω)
  change (if (experiment hε hp G hG H).own.data.toPhysicalNoiseData.Good ω
    then redeemed ε p (inputPast (D.coupledHistory false).val t) else 0)=_
  rw [ite_eq_left hgood]
  unfold redeemed
  apply ite_eq_left
  by_cases ht : t ≤ 0
  · left
    simp [inputPast,max_eq_right ht]
  · right
    exact past_window_label (le_of_lt (lt_of_not_ge ht)) (lt_of_not_ge ht) hfirst

/-- A conditional noise bound is the ordinary finite C7 condition. The
bank is derived from the full acquired path; it is never installed as a
starting value or identified with an actual expected bank. -/
theorem native_bank {H : ℝ≥0} {δ p : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p) :
    ∃ L : ℝ≥0,∀ ε bnd : ℝ,∀ hε : 0 < ε,ε ≤ 1 → 0 ≤ bnd →
      ∀ (G : EquationGround Ω Source) (hG : CompletedEquationGround G) (ω : Ω),
      (experiment hε hp G hG H).own.data.toPhysicalNoiseData.Good ω →
      ‖(finite hε hp G hG H ω).driver‖ ≤ bnd →
      2*(H*(L*(ε+2*ε^2))+bnd)*Real.exp (2*L*H) < δ →
      ∀ t : HorizonTime (H:ℝ),mindValue ((finite hε hp G hG H ω).coupledPath t).val b 0 () ∈
        Ioo (trainingValue 1 1 t*p-δ) (trainingValue 1 1 t*p+δ) := by
  obtain ⟨L,hL⟩ := acquired_training_tube (p:=p) H.coe_nonneg hδ
  exact ⟨L,fun ε bnd hε hε1 hb G hG ω hgood hw hbudget ↦
    hL ε bnd hε hε1 hb (finite hε hp G hG H ω) rfl rfl
      (fun t _ ↦ delivered hε hp G hG H ω hgood t) hw hbudget⟩

end
end MindFormal.A617Transaction.Money
