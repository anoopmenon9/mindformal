import MindFormal.Chapters.Ch07.A595Carried.CT1CalendarPlan
import MindFormal.Chapters.Ch07Concepts.CoholdingCalendarPrice

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation CoholdingCertificate
open scoped NNReal BigOperators

variable {N : ℕ} {P : Parameters} {H : ℝ≥0} {x : ℝ → Fin N → ℝ}

namespace ControlledBank

theorem plain_trace (B : ControlledBank P H (start N) x (fun _ ↦ 0)) (t : ℝ) (i : Fin N) :
    mindTrace (B.state t) i ()=calendarTrace P x t i := by
  rw [B.trace,calendarTrace_eq_expConv]
  rfl

theorem calendar_equation (B : ControlledBank P H (start N) x (fun _ ↦ 0))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    fullBank (B.state t)=∫ s in (0 : ℝ)..t,
      calendarRelation P x (calendarTrace P x) (fun _ ↦ 0) s (fullBank (B.state s)) := by
  have he := B.bank_equation continuous_const ht
  have hz : fullBank (start N).val=0 := rfl
  rw [hz,zero_add] at he
  simpa only [B.plain_trace] using he

theorem calendar_state (B : ControlledBank P H (start N) x (fun _ ↦ 0)) (t : ℝ) :
    calendarState P x (fun s ↦ fullBank (B.state s)) t=B.state t := by
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · rfl
  · exact (B.activity t i).symm
  · exact (B.value t i b a).symm
  · cases l
    exact (B.plain_trace t i).symm

/-- The native CT1 price of this integrated bank. Controls act only on
activity; every original relation/value source is charged, both native
guards are derived, and the path starts at the plain zero state. -/
theorem priced (B : ControlledBank P H (start N) x (fun _ ↦ 0))
    (hH : 0 < H) {L : ℝ≥0} (hx : ∀ i,LipschitzWith L (fun t ↦ x t i))
    (hx₀ : x 0=0) (hxB : ∀ t ∈ Icc (0 : ℝ) H,∀ i,x t i ∈ Icc 0 1)
    {Ω : Type*} [MeasurableSpace Ω] {e δ : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N)) (hG : CompletedEquationGround G)
    (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ b : ℝ,0 < b ∧ 0 < calendarPrice H P x (fun s ↦ fullBank (B.state s)) 0 e b ∧
      calendarPrice H P x (fun s ↦ fullBank (B.state s)) 0 e b ≤ G.μ.real
        (nativeCorridor (setting H N P he G hG 0 (fun _ ↦ le_rfl))
          (calendarPath H P x (fun s ↦ fullBank (B.state s))
            (continuous_pi (fun i ↦ (hx i).continuous))
            (fullBank_continuous.comp B.continuous)) δ) := by
  let W := fun s ↦ fullBank (B.state s)
  have hW : Continuous W := fullBank_continuous.comp B.continuous
  let C := 2*Real.exp (2*sourceLK N P ‖(0 : Fin N → ℝ)‖ (1+δ)
    (‖calendarPath H P x W (continuous_pi (fun i ↦ (hx i).continuous)) hW‖+δ) δ*H)
  have hC : 0 < C := mul_pos (by norm_num) (Real.exp_pos _)
  let b := δ/(C+1)
  have hb : 0 < b := div_pos hδ (by positivity)
  have hc : sourceCalendarError H P x W (continuous_pi (fun i ↦ (hx i).continuous))
      hW 0 1 δ b < δ := by
    have hd : C*(δ/(C+1)) < δ := by
      rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < C+1)]
      nlinarith
    convert hd using 1
    dsimp only [sourceCalendarError,C,b]
    ring
  exact ⟨b,hb,native_calendar_price H hH P he G hG 0 hx hW hx₀
    (by change fullBank (B.state 0)=0; rw [B.initial]; rfl) (by norm_num) hxB
    (fun _ ↦ le_rfl) (fun t ht ↦ B.calendar_equation ht) hδ (by linarith) hb hc⟩

end ControlledBank

def leastDose : List (TrainingBlock N) → ℝ
  | [] => 1
  | b::bs => min b.dose (leastDose bs)

theorem leastDose_pos (bs : List (TrainingBlock N)) : 0 < leastDose bs := by
  induction bs with
  | nil => exact zero_lt_one
  | cons b bs ih => exact lt_min b.positive ih

theorem leastDose_le (bs : List (TrainingBlock N)) (b : TrainingBlock N) (hb : b ∈ bs) :
    leastDose bs ≤ b.dose := by
  induction bs with
  | nil => simp at hb
  | cons c cs ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hb)

def doseBankBound (N : ℕ) (D : ℝ) : ℝ := (9/10*D)*Real.exp ((1/10*N+9/10)*D)

theorem doseBankBound_nonneg {D : ℝ} (hD : 0 ≤ D) : 0 ≤ doseBankBound N D := by
  unfold doseBankBound
  positivity

theorem totalDose_pos {bs : List (TrainingBlock N)} (hbs : bs ≠ []) : 0 < totalDose bs := by
  cases bs with
  | nil => exact (hbs rfl).elim
  | cons b bs => exact add_pos_of_nonneg_of_pos (totalDose_nonneg bs) b.positive

/-- Any finite full-writer product is approximated by one acquired
continuous calendar. The gain is positive, all installed ramps are paid,
and the error is derived rather than supplied as an entering bank. -/
theorem finite_calendar_approx (bs : List (TrainingBlock N)) (hbs : bs ≠ [])
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Parameters, P.ν=1 ∧ P.rate=1 ∧
    ∃ H : ℝ≥0, 0 < H ∧ (H : ℝ)=totalDose bs/(P.m : ℝ) ∧
    ∃ B : ControlledBank P H (start N) (planActivity P.m bs) (fun _ ↦ 0),
      (∀ b ∈ bs,(P.m : ℝ) ≤ b.dose) ∧
      (∀ t ∈ Icc (0 : ℝ) H,‖fullBank (B.state t)‖ ≤ doseBankBound N (totalDose bs)) ∧
      (∀ i j,|mindRelation (B.state H) i j-idealBank bs i j| < ε) := by
  let K := doseBankBound N (totalDose bs)
  let C := (bs.length : ℝ)*(Real.sqrt N*
    ((1/10 : ℝ)*(2*N*K+N)+(9/10 : ℝ)*(3+K))*Real.exp 1)
  have hK : 0 ≤ K := doseBankBound_nonneg (totalDose_nonneg bs)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hcap : 0 < min (leastDose bs) (ε/(C+1)) :=
    lt_min (leastDose_pos bs) (div_pos hε (by positivity))
  obtain ⟨q,hq₀,hq⟩ := exists_rat_btwn hcap
  let P : Parameters := ⟨1,q,1,by norm_num,by exact_mod_cast hq₀,by norm_num⟩
  have hm : 0 < (P.m : ℝ) := hq₀
  have hsmall : ∀ b ∈ bs,(P.m : ℝ) ≤ b.dose := fun b hb ↦
    (hq.le.trans (min_le_left _ _)).trans (leastDose_le bs b hb)
  let H : ℝ≥0 := ⟨totalDose bs/(P.m : ℝ),div_nonneg (totalDose_nonneg bs) hm.le⟩
  have hH : 0 < H := div_pos (totalDose_pos hbs) hm
  obtain ⟨B⟩ := controlled_bank P H (start N) (planActivity P.m bs) (fun _ ↦ 0)
    (continuous_pi (fun i ↦ (planActivity_lipschitz _ _ i).continuous)) continuous_const
    (fun i ↦ (planActivity_lipschitz _ _ i).lipschitzOnWith.absolutelyContinuousOnInterval)
    (fun i ↦ congrFun (planActivity_zero hm bs) i)
    (fun t _ i ↦ planActivity_bounds _ _ t i) (fun _ _ _ ↦ rfl)
  have hW : ∀ t ∈ Icc (0 : ℝ) H,‖fullBank (B.state t)‖ ≤ K := by
    intro t ht
    have hd := B.dose_bound (fun _ ↦ by norm_num [start,mindTrace])
      (fun s _ i ↦ planActivity_bounds _ _ s i) continuous_const (fun _ ↦ rfl)
      (by dsimp only [H]; exact (mul_div_cancel₀ _ hm.ne').le) ht
    have hz : fullBank (start N).val=0 := rfl
    simpa only [hz,norm_zero,zero_add,K,doseBankBound]
      using hd
  refine ⟨P,rfl,rfl,H,hH,rfl,B,hsmall,hW,?_⟩
  intro i j
  have he := plan_bank_error B (by norm_num [P]) (fun _ ↦ by norm_num [start,mindTrace])
    (fun _ _ ↦ rfl) (fun t _ i ↦ planActivity_bounds _ _ t i) hK hW bs hsmall le_rfl
    (fun _ _ ↦ rfl) i
  have hc : (bs.length : ℝ)*(Real.sqrt N*sourceLW N P 0 1 K*Real.exp 1) < ε := by
    have hq' : (P.m : ℝ) < ε/(C+1) := hq.trans_le (min_le_right _ _)
    have hh := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hq'
    have ee : (bs.length : ℝ)*(Real.sqrt N*sourceLW N P 0 1 K*Real.exp 1)=(P.m : ℝ)*C := by
      dsimp only [sourceLW,C]
      ring
    rw [ee]
    nlinarith
  have hj := PiLp.norm_apply_le (euclideanLift
    (relationRow (B.state H) i-idealBank bs i)) j
  have hj' : |mindRelation (B.state H) i j-idealBank bs i j| ≤
      ‖euclideanLift (relationRow (B.state H) i-idealBank bs i)‖ := by
    simpa only [euclideanLift_apply,activityVector,WithLp.ofLp_toLp,Real.norm_eq_abs,
      Pi.sub_apply,relationRow] using hj
  exact hj'.trans_lt (he.trans_lt hc)

end
end MindFormal.A595Carried.CT1
