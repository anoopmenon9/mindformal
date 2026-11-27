import MindFormal.Example.A617Market.Acquired.Population
import MindFormal.Run.PhysicalGroup

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.A617Market.Acquired
noncomputable section
open Set MeasureTheory MindFormal.ReceiptTiming
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The institution executes the cycle exactly when all people request it;
otherwise every unit stays with its owner. Neither branch reads a value bank. -/
def requestsCycle {N : ℕ} (P : Preparation) (h : Fin N → FiniteActionHistory Content) : Prop :=
  ∀ i,ConditionalRoutes.windowLabel (P.S+10) (P.S+10) b (h i)

def allocation {N : ℕ} (P : Preparation) (h : Fin N → FiniteActionHistory Content) :
    Equiv.Perm (Fin N) := if requestsCycle P h then finRotate N else Equiv.refl _

theorem allocation_feasible {N : ℕ} (P : Preparation)
    (h : Fin N → FiniteActionHistory Content) (g : Fin N) :
    (∑ i,unitBundle (allocation P h i) g)=∑ i,unitBundle i g :=
  Equiv.sum_comp (allocation P h) (fun i ↦ unitBundle i g)

def retainedPacket (ε : ℝ) (i : Content) : ℝ :=
  if i=2 then ε/25 else if i=3 then ε/100 else if i=a then 1+ε^2 else 0

def jointRead {N : ℕ} (P : Preparation) (ε γ : ℝ)
    (p : ℝ × (Fin N → FiniteActionHistory Content)) (i : Fin N) : Content → ℝ :=
  if P.S+10 < p.1 ∧ p.1 < P.S+10+1/2 ∧ ¬requestsCycle P p.2 then retainedPacket ε
  else receivedInput P .steady ε γ (p.1,p.2 i)

theorem requestsCycle_measurable {N : ℕ} (P : Preparation) :
    MeasurableSet {h : Fin N → FiniteActionHistory Content | requestsCycle P h} := by
  unfold requestsCycle
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦
    (ConditionalRoutes.windowLabel_measurable (P.S+10) (P.S+10) b).preimage
      (measurable_pi_apply i)

theorem jointRead_measurable {N : ℕ} (P : Preparation) (ε γ : ℝ) :
    Measurable (@jointRead N P ε γ) := by
  apply Measurable.of_eval
  intro i
  have hc : MeasurableSet {p : ℝ × (Fin N → FiniteActionHistory Content) |
      P.S+10 < p.1 ∧ p.1 < P.S+10+1/2 ∧ ¬requestsCycle P p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        ((requestsCycle_measurable P).preimage measurable_snd).compl)
  exact Measurable.ite hc measurable_const
    ((receivedInput_measurable P .steady ε γ).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

def jointCap (ε γ : ℝ) : ℝ := inputCap ε γ+2+ε+ε^2

theorem jointRead_bounds {N : ℕ} (P : Preparation) {ε γ : ℝ}
    (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (p : ℝ × (Fin N → FiniteActionHistory Content))
    (i : Fin N) (c : Content) :
    0 ≤ jointRead P ε γ p i c ∧ jointRead P ε γ p i c ≤ jointCap ε γ := by
  have hcap : 0 ≤ inputCap ε γ := by
    unfold inputCap
    have := trainingReward_pos
    positivity
  have ho := receivedInput_bounds P .steady hε hγ (p.1,p.2 i) c
  unfold jointRead
  split_ifs
  · unfold retainedPacket jointCap
    split_ifs <;> constructor <;> nlinarith [sq_nonneg ε]
  · exact ⟨ho.1,ho.2.trans (by unfold jointCap; nlinarith [sq_nonneg ε])⟩

/-- A joint finite original-equation world with an always feasible terminal
allocation and its literal delivered packets. All population members continue. -/
def executionWorld {N : ℕ} (P : Preparation) {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    PhysicalGroupWorld (Fin N) P.H (fun _ ↦ 4) where
  read := fun t h ↦ jointRead P ε γ (t,h)
  measurable := by
    intro h hh i
    have hp : Measurable (fun t : ℝ ↦
        (max t 0,fun j : Fin N ↦ actionPast (max t 0) (h j))) := by
      apply Measurable.prodMk (measurable_id.max measurable_const)
      apply Measurable.of_eval
      intro j
      exact actionPast_measurable.comp ((measurable_id.max measurable_const).prodMk measurable_const)
    exact (measurable_pi_apply i).comp ((jointRead_measurable P ε γ).comp hp)
  nonnegative := by
    intro h hh i t ht c
    exact (jointRead_bounds P hε.le hγ.le (t,fun j ↦ actionPast t (h j)) i c).1
  bounded := by
    intro h hh i
    have hc : 0 ≤ jointCap ε γ := by
      unfold jointCap inputCap
      have := trainingReward_pos
      positivity
    refine ⟨jointCap ε γ,hc,fun t ht ↦ ?_⟩
    apply (pi_norm_le_iff_of_nonneg hc).mpr
    intro c
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(jointRead_bounds P hε.le hγ.le
      (t,fun j ↦ actionPast t (h j)) i c).1],
      (jointRead_bounds P hε.le hγ.le (t,fun j ↦ actionPast t (h j)) i c).2⟩

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

def ReceiptFamily.execution (F : ReceiptFamily) (G : EquationGround Ω (Fin N × Source))
    (hG : CompletedEquationGround G) (ω : Ω) :
    PhysicalGroupData (Fin N) F.A.P.H (fun _ ↦ 4) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit) where
  horizon_nonneg := F.A.P.horizon_positive.le
  member i :=
    let D := F.D .steady (personGround G i) hG ω
    { data := D.data
      regular := D.regular
      rate_nonneg := D.rate_nonneg
      start := D.start
      driver := D.driver
      driver_zero := D.driver_zero
      driver_trace := D.driver_trace
      pause := D.pause
      pause_pos := D.pause_pos
      guard := D.guard
      score := D.score }
  world := executionWorld F.A.P F.ε_pos F.γ_pos

/-- On the single population event, the previously proved acquired paths
are solutions of this joint institution, including the post-execution
receipts. Uniqueness therefore identifies the actual joint continuation;
no equality of histories or allocation is supplied to its constructor. -/
theorem execution_identifies [Nonempty (Fin N)] {F : ReceiptFamily}
    {G : EquationGround Ω (Fin N × Source)} {hG : CompletedEquationGround G} {ω : Ω}
    (T : ∀ i : Fin N,NativeArmTube F .steady (personGround G i) hG ω) :
    (fun p : Fin N × Bool ↦ (F.D .steady (personGround G p.1) hG ω).coupledHistory p.2)=
      (F.execution G hG ω).history ∧
    (fun i : Fin N ↦ (F.D .steady (personGround G i) hG ω).coupledPath)=
      (F.execution G hG ω).path := by
  let D := fun i : Fin N ↦ F.D .steady (personGround G i) hG ω
  let hist := fun p : Fin N × Bool ↦ (D p.1).coupledHistory p.2
  apply physical_group_unique (F.execution G hG ω) (fun i ↦ (D i).coupledPath) hist
  intro i
  have hi : EqOn (((F.execution G hG ω).single hist i).world.input (hist (i,false)).val)
      ((D i).world.input ((D i).coupledHistory false).val) (Ico 0 F.A.P.H) := by
    intro t ht
    rw [physical_group_input]
    have ht0 : max t 0=t := max_eq_left ht.1
    rw [ht0]
    change jointRead F.A.P F.ε F.γ
      (t,fun j ↦ actionPast t ((D j).coupledHistory false).val) i=_
    have hc : F.A.P.S+10 < t → requestsCycle F.A.P
        (fun j ↦ actionPast t ((D j).coupledHistory false).val) := by
      intro htime j
      have hp := past_window_label (by linarith [F.A.P.S_positive]) htime (T j).endpoint_event
      simpa only [inputPast,max_eq_left ht.1,D] using hp
    have hnot : ¬(F.A.P.S+10 < t ∧ t < F.A.P.S+10+1/2 ∧
        ¬requestsCycle F.A.P (fun j ↦ actionPast t ((D j).coupledHistory false).val)) :=
      fun h ↦ h.2.2 (hc h.1)
    rw [jointRead,ite_eq_right hnot]
    change receivedInput F.A.P .steady F.ε F.γ
      (t,actionPast t ((D i).coupledHistory false).val)=_
    change _=(if (F.E .steady (personGround G i) hG).own.data.toPhysicalNoiseData.Good ω
      then receivedInput F.A.P .steady F.ε F.γ
        (max t 0,actionPast (max t 0) ((D i).coupledHistory false).val) else 0)
    rw [ht0,ite_eq_left (T i).good]
  have hs := physical_coupled_solution (D i)
  refine ⟨?_,hs.2⟩
  exact physicalSolution_data_before_transfer F.A.P.horizon_positive.le (D i).data
    ((D i).world.input ((D i).coupledHistory false).val)
    (historyPulse ((D i).pause true) ((D i).coupledHistory true).val)
    (((F.execution G hG ω).single hist i).world.input (hist (i,false)).val)
    (historyPulse ((D i).pause true) ((D i).coupledHistory true).val)
    hi.symm (fun _ _ ↦ rfl) (D i).start.val (D i).driver
    (physicalPathValue (D i).coupledPath) hs.1

theorem execution_requests [Nonempty (Fin N)] {F : ReceiptFamily}
    {G : EquationGround Ω (Fin N × Source)} {hG : CompletedEquationGround G} {ω : Ω}
    (T : ∀ i : Fin N,NativeArmTube F .steady (personGround G i) hG ω)
    {t : ℝ} (ht : F.A.P.S+10 < t) :
    requestsCycle F.A.P (fun j ↦ (inputPast
      (((F.execution G hG ω).history (j,false)).val) t).2) := by
  intro i
  have hi := congrFun (execution_identifies T).1 (i,false)
  dsimp only at hi ⊢
  rw [← hi]
  exact past_window_label (by linarith [F.A.P.S_positive]) ht (T i).endpoint_event

/-- These are conclusions about the constructed joint institution's own
histories, allocation and input, as well as its identification with the
already certified individual state paths. -/
structure ExecutionOutcome [Nonempty (Fin N)] (F : ReceiptFamily) (G : EquationGround Ω (Fin N × Source))
    (hG : CompletedEquationGround G) (ω : Ω) : Prop where
  personal : ∀ i : Fin N,PersonOutcome F (personGround G i) hG ω i
  histories :
    (fun p : Fin N × Bool ↦ (F.D .steady (personGround G p.1) hG ω).coupledHistory p.2)=
      (F.execution G hG ω).history
  paths : (fun i : Fin N ↦ (F.D .steady (personGround G i) hG ω).coupledPath)=
    (F.execution G hG ω).path
  requests : ∀ i : Fin N,
    (((F.execution G hG ω).history (i,false)).val).val (F.A.P.index+1)=
      (F.A.P.S+10,Sum.inl b)
  executed : ∀ t : ℝ,F.A.P.S+10 < t →
    allocation F.A.P (fun i ↦ inputPast
      (((F.execution G hG ω).history (i,false)).val) t |>.2)=finRotate N
  feasible : ∀ t : ℝ,∀ g : Fin N,
    (∑ i,unitBundle (allocation F.A.P (fun j ↦ inputPast
      (((F.execution G hG ω).history (j,false)).val) t |>.2) i) g)=∑ i,unitBundle i g
  returned : ∀ t : ℝ,F.A.P.S+10 < t → t < F.A.P.S+10+1/2 → ∀ i : Fin N,
    jointRead F.A.P F.ε F.γ (t,fun j ↦ inputPast
      (((F.execution G hG ω).history (j,false)).val) t |>.2) i b=1+F.ε^2 ∧
    jointRead F.A.P F.ε F.γ (t,fun j ↦ inputPast
      (((F.execution G hG ω).history (j,false)).val) t |>.2) i 2=F.ε/4
  reversed : ∀ i : Fin N,
    let w₀ := weight (((F.E .steady (personGround G i) hG).supportHistory ω).state F.A.P.S) i
    let w₁ := weight (((F.E .steady (personGround G i) hG).supportHistory ω).state (F.A.P.S+10)) i
    0 < w₀ i-w₀ (finRotate N i) ∧
      (w₀ i-w₀ (finRotate N i))-(w₁ i-w₁ (finRotate N i)) > w₀ i-w₀ (finRotate N i)

theorem execution_outcome [Nonempty (Fin N)] (hN : 2 ≤ N) {F : ReceiptFamily}
    {G : EquationGround Ω (Fin N × Source)} {hG : CompletedEquationGround G} {ω : Ω}
    (T : ∀ i : Fin N,NativeArmTube F .steady (personGround G i) hG ω) :
    ExecutionOutcome F G hG ω := by
  obtain ⟨hh,hp⟩ := execution_identifies T
  refine ⟨fun i ↦ (T i).person_outcome hN i,hh,hp,?_,?_,?_,?_,?_⟩
  · intro i
    rw [← congrFun hh (i,false)]
    exact (T i).endpoint_event
  · intro t ht
    exact ite_eq_left (execution_requests T ht)
  · intro t g
    exact allocation_feasible _ _ _
  · intro t ht ht' i
    have hr := (T i).endpoint_received ht ht'
    have hc := execution_requests T ht
    have hn : ¬(F.A.P.S+10 < t ∧ t < F.A.P.S+10+1/2 ∧
        ¬requestsCycle F.A.P (fun j ↦ inputPast
          (((F.execution G hG ω).history (j,false)).val) t |>.2)) := fun h ↦ h.2.2 hc
    simp only [jointRead,ite_eq_right hn]
    rw [← congrFun hh (i,false)]
    have ht0 : max t 0=t := max_eq_left (by linarith [F.A.P.S_positive])
    simpa only [inputPast,ht0] using hr.2
  · intro i
    dsimp
    let s := ((F.E .steady (personGround G i) hG).supportHistory ω).state F.A.P.S
    have hb := (T i).entering_bound
    have he := F.e_small
    have hi := abs_le.mp (weight_error s enteringState i i)
    have hj := abs_le.mp (weight_error s enteringState i (finRotate N i))
    have hnot := cycle_has_no_fixed hN i
    have hr₀ : weight enteringState i i=2 := by
      simp [weight,enteringState,referenceState,mindValue,a,b]
    have hr₁ : weight enteringState i (finRotate N i)=1 := by
      rw [weight,ite_eq_right hnot]
      norm_num [enteringState,referenceState,mindValue,a,b]
    rw [hr₀] at hi
    rw [hr₁] at hj
    have hc := (T i).endpoint_cycle hN i
    constructor <;> change _ < _ <;> dsimp [s] at * <;> linarith

theorem joint_population_outcome [Nonempty (Fin N)] (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    ∃ F : ReceiptFamily,
      56*N*Real.exp (-(F.bStar^2/(2*F.A.P.H*F.ε^2))) ≤ ζ ∧
      ∃ good : Set Ω,MeasurableSet good ∧
        1-56*N*Real.exp (-(F.bStar^2/(2*F.A.P.H*F.ε^2))) ≤ G.μ.real good ∧
        1-ζ ≤ G.μ.real good ∧
        (∀ ω ∈ good,ExecutionOutcome F G hG ω) ∧
        (∀ _ω : Ω,∀ h : Fin N → FiniteActionHistory Content,∀ g : Fin N,
          (∑ i,unitBundle (allocation F.A.P h i) g)=∑ i,unitBundle i g) := by
  obtain ⟨F,hbill,good,hmg,hprice,hprob,hgood⟩ := joint_acquired_tube hN hζ hζ1 G hG
  exact ⟨F,hbill,good,hmg,hprice,hprob,
    fun ω hω ↦ execution_outcome hN (fun i ↦ hgood ω hω i .steady),
    fun _ h g ↦ allocation_feasible F.A.P h g⟩

end
end MindFormal.A617Market.Acquired
