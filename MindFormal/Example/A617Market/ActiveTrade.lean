import MindFormal.Example.A617Market.Acquired.Execution
import MindFormal.Example.A617Market.Acquired.Focus
import MindFormal.Run.A595Trade.Receipts

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.ActiveTrade
noncomputable section
open Set MeasureTheory ReceiptTiming Acquired A595Trade
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def initial : Ledger 2 := ⟨{0},by decide,fun _ ↦ 1⟩

/-- One represented price-one offer. Role-specific meanings associate b
with sale assent for the owner and purchase assent for the recipient. -/
def offer (P : Preparation) : Ticket (fun _ : Fin 2 ↦ 4) where
  seller := 0
  buyer := 1
  price := 1
  represented := true
  entry := P.S+10
  quoteDeadline := 0
  assentEntry := P.S+10
  deadline := ⟨P.S+10,by linarith [P.S_positive]⟩
  nativeQuote := false
  quoter := 0
  quoteIndex := 0
  quoteLabel := b
  sellerIndex := P.index+1
  sellerLabel := b
  buyerIndex := P.index+1
  buyerLabel := b

def read (P : Preparation) (ε γ : ℝ)
    (p : ℝ × Histories (fun _ : Fin 2 ↦ 4)) (i : Fin 2) : Content → ℝ :=
  if P.S+10 < p.1 ∧ p.1 < P.S+10+1/2 ∧ ¬(offer P).Legal p.2 initial
  then retainedPacket ε else Acquired.receivedInput P .steady ε γ (p.1,p.2 i)

theorem read_measurable (P : Preparation) (ε γ : ℝ) : Measurable (read P ε γ) := by
  apply Measurable.of_eval
  intro i
  have hc : MeasurableSet {p : ℝ × Histories (fun _ : Fin 2 ↦ 4) |
      P.S+10 < p.1 ∧ p.1 < P.S+10+1/2 ∧ ¬(offer P).Legal p.2 initial} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        (((offer P).legal_measurableSet measurable_snd initial).compl))
  exact Measurable.ite hc measurable_const
    ((Acquired.receivedInput_measurable P .steady ε γ).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

theorem read_bounds (P : Preparation) {ε γ : ℝ} (hε : 0≤ε) (hγ : 0≤γ)
    (p : ℝ × Histories (fun _ : Fin 2 ↦ 4)) (i : Fin 2) (c : Content) :
    0≤read P ε γ p i c ∧ read P ε γ p i c≤jointCap ε γ := by
  have hcap : 0 ≤ Acquired.inputCap ε γ := by
    unfold Acquired.inputCap
    have := trainingReward_pos
    positivity
  have ho := Acquired.receivedInput_bounds P .steady hε hγ (p.1,p.2 i) c
  unfold read
  split_ifs
  · unfold retainedPacket jointCap
    split_ifs <;> constructor <;> nlinarith [sq_nonneg ε]
  · exact ⟨ho.1,ho.2.trans (by unfold jointCap; nlinarith [sq_nonneg ε])⟩

def world (P : Preparation) {ε γ : ℝ} (hε : 0<ε) (hγ : 0<γ) :
    PhysicalGroupWorld (Fin 2) P.H (fun _ ↦ 4) where
  read := fun t h ↦ read P ε γ (t,h)
  measurable := by
    intro h _ i
    have hp : Measurable (fun t : ℝ ↦
        (max t 0,fun j : Fin 2 ↦ actionPast (max t 0) (h j))) := by
      apply Measurable.prodMk (measurable_id.max measurable_const)
      apply Measurable.of_eval
      intro j
      exact actionPast_measurable.comp ((measurable_id.max measurable_const).prodMk measurable_const)
    exact (measurable_pi_apply i).comp ((read_measurable P ε γ).comp hp)
  nonnegative := fun h _ i t _ c ↦ (read_bounds P hε.le hγ.le (t,fun j ↦ actionPast t (h j)) i c).1
  bounded := by
    intro h _ i
    have hc : 0≤jointCap ε γ := by
      unfold jointCap Acquired.inputCap
      have := trainingReward_pos
      positivity
    refine ⟨jointCap ε γ,hc,fun t _ ↦ ?_⟩
    apply (pi_norm_le_iff_of_nonneg hc).mpr
    intro c
    rw [Real.norm_eq_abs]
    have hb := read_bounds P hε.le hγ.le (t,fun j ↦ actionPast t (h j)) i c
    exact abs_le.mpr ⟨by linarith [hb.1],hb.2⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def market (F : Acquired.ReceiptFamily) (G : EquationGround Ω (Fin 2 × Source))
    (hG : CompletedEquationGround G) (ω : Ω) :
    PhysicalGroupData (Fin 2) F.A.P.H (fun _ ↦ 4) (fun _ ↦ 2) (fun _ ↦ Unit) (fun _ ↦ Unit) :=
  { F.execution G hG ω with world := world F.A.P F.ε_pos F.γ_pos }

/-- Complete firstness is inherited from the actual chronological native
record, including all off-turn and clock-setting acts before this window. -/
theorem first_from_chronological (hist : Fin 2 → FiniteActionHistory Content) (i : Fin 2)
    (hc : ChronologicalHistory (hist i)) {index : ℕ} {s t : ℝ}
    (hs : (hist i).val index=(s,Sum.inl b)) (hst : s<t) :
    FirstMark (fun j ↦ actionPast t (hist j)) i index b s s := by
  have hp : (actionPast t (hist i)).val index=(s,Sum.inl b) := by
    simp only [actionPast,hs,hst,ite_true]
  refine ⟨by rw [hp],by rw [hp],by rw [hp],?_⟩
  intro j hj hn
  have htj : ((hist i).val j).1<t := by
    by_contra hh
    simp only [actionPast,ite_eq_right hh,emptyActionSlot,ne_eq,not_true_eq_false] at hn
  rw [show (actionPast t (hist i)).val j=(hist i).val j from by simp only [actionPast,htj,ite_true]]
  cases hl : ((hist i).val j).2 with
  | inl c => simpa only [hs] using hc.2.1 j index c b hj hl (by rw [hs])
  | inr u => cases u; simp only [actionPast,htj,ite_true,hl,ne_eq,not_true_eq_false] at hn

theorem legal_on_individuals {F : Acquired.ReceiptFamily} {G : EquationGround Ω (Fin 2 × Source)}
    {hG : CompletedEquationGround G} {ω : Ω}
    (T : ∀ i : Fin 2,NativeArmTube F .steady (personGround G i) hG ω)
    {t : ℝ} (ht : F.A.P.S+10<t) :
    (offer F.A.P).Legal
      (fun i ↦ actionPast t ((F.D .steady (personGround G i) hG ω).coupledHistory false).val) initial := by
  have hf (i : Fin 2) := first_from_chronological
    (fun j ↦ ((F.D .steady (personGround G j) hG ω).coupledHistory false).val) i
    ((F.D .steady (personGround G i) hG ω).coupledHistory false).property (T i).endpoint_event ht
  refine ⟨rfl,by norm_num [offer],by norm_num [offer,initial],
    by norm_num [offer,initial],by norm_num [offer,initial],?_,?_,?_,?_⟩
  · intro h
    cases h
  · intro h
    cases h
  · exact hf 0
  · exact hf 1

/-- The independently certified native acquisition paths solve this new
BILATERAL world on their common event. Bad histories remain actual no-trade
branches with withheld trade receipts; the constructor assumes no success. -/
theorem identifies {F : Acquired.ReceiptFamily} {G : EquationGround Ω (Fin 2 × Source)}
    {hG : CompletedEquationGround G} {ω : Ω}
    (T : ∀ i : Fin 2,NativeArmTube F .steady (personGround G i) hG ω) :
    (fun p : Fin 2 × Bool ↦ (F.D .steady (personGround G p.1) hG ω).coupledHistory p.2)=
      (market F G hG ω).history ∧
    (fun i : Fin 2 ↦ (F.D .steady (personGround G i) hG ω).coupledPath)=
      (market F G hG ω).path := by
  let D := fun i : Fin 2 ↦ F.D .steady (personGround G i) hG ω
  let hist := fun p : Fin 2 × Bool ↦ (D p.1).coupledHistory p.2
  apply physical_group_unique (market F G hG ω) (fun i ↦ (D i).coupledPath) hist
  intro i
  have hi : EqOn (((market F G hG ω).single hist i).world.input (hist (i,false)).val)
      ((D i).world.input ((D i).coupledHistory false).val) (Ico 0 F.A.P.H) := by
    intro t ht
    rw [physical_group_input]
    have ht0 : max t 0=t := max_eq_left ht.1
    rw [ht0]
    change read F.A.P F.ε F.γ (t,fun j ↦ actionPast t ((D j).coupledHistory false).val) i=_
    have hnot : ¬(F.A.P.S+10<t ∧ t<F.A.P.S+10+1/2 ∧
        ¬(offer F.A.P).Legal (fun j ↦ actionPast t ((D j).coupledHistory false).val) initial) :=
      fun h ↦ h.2.2 (legal_on_individuals T h.1)
    rw [read,ite_eq_right hnot]
    change _=(if (F.E .steady (personGround G i) hG).own.data.toPhysicalNoiseData.Good ω
      then Acquired.receivedInput F.A.P .steady F.ε F.γ
        (max t 0,actionPast (max t 0) ((D i).coupledHistory false).val) else 0)
    rw [ht0,ite_eq_left (T i).good]
  have hs := physical_coupled_solution (D i)
  refine ⟨?_,hs.2⟩
  exact physicalSolution_data_before_transfer F.A.P.horizon_positive.le (D i).data
    ((D i).world.input ((D i).coupledHistory false).val)
    (historyPulse ((D i).pause true) ((D i).coupledHistory true).val)
    (((market F G hG ω).single hist i).world.input (hist (i,false)).val)
    (historyPulse ((D i).pause true) ((D i).coupledHistory true).val)
    hi.symm (fun _ _ ↦ rfl) (D i).start.val (D i).driver
    (physicalPathValue (D i).coupledPath) hs.1

theorem legal_on_market {F : Acquired.ReceiptFamily} {G : EquationGround Ω (Fin 2 × Source)}
    {hG : CompletedEquationGround G} {ω : Ω}
    (T : ∀ i : Fin 2,NativeArmTube F .steady (personGround G i) hG ω)
    {t : ℝ} (ht : F.A.P.S+10<t) :
    (offer F.A.P).Legal (fun i ↦ actionPast t ((market F G hG ω).history (i,false)).val) initial := by
  have hh := (identifies T).1
  have hl := legal_on_individuals T ht
  convert hl using 1
  funext i
  rw [← congrFun hh (i,false)]

theorem exists_active_market {ζ : ℝ} (hζ : 0<ζ) (hζ1 : ζ<1)
    (G : EquationGround Ω (Fin 2 × Source)) (hG : CompletedEquationGround G) :
    ∃ F : Acquired.ReceiptFamily,∃ good : Set Ω,MeasurableSet good ∧ 1-ζ≤G.μ.real good ∧
      ∀ ω ∈ good,
        (∀ i : Fin 2,NativeArmTube F .steady (personGround G i) hG ω) ∧
        (∀ t : ℝ,F.A.P.S+10<t →
          (offer F.A.P).Legal
            (fun i ↦ actionPast t ((market F G hG ω).history (i,false)).val) initial) := by
  obtain ⟨F,_,good,hm,_,hp,hT⟩ := Acquired.joint_acquired_tube (by norm_num : 2≤2) hζ hζ1 G hG
  exact ⟨F,good,hm,hp,fun ω hω ↦ ⟨fun i ↦ hT ω hω i .steady,
    fun _ ht ↦ legal_on_market (fun i ↦ hT ω hω i .steady) ht⟩⟩

end
end MindFormal.A617Market.ActiveTrade
