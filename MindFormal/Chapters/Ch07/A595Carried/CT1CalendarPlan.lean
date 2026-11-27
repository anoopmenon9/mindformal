import MindFormal.Chapters.Ch07.A595Carried.CT1BankPhase
import MindFormal.Chapters.Ch07Concepts.CoholdingCalendarRamps

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation
open scoped NNReal BigOperators

structure TrainingBlock (N : ℕ) where
  level : Fin N → ℝ
  bounded : ∀ i,level i ∈ Icc 0 1
  effective : 0 < ∑ j,level j^2
  dose : ℝ
  positive : 0 < dose

variable {N : ℕ}

/-- Lists are in reverse chronological order, as in the installed
continuous calendar. All doses include their unit physical up-ramp. -/
def totalDose : List (TrainingBlock N) → ℝ
  | [] => 0
  | b :: bs => totalDose bs+b.dose

theorem totalDose_nonneg (bs : List (TrainingBlock N)) : 0 ≤ totalDose bs := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih => exact add_nonneg ih b.positive.le

def planPhases (m : ℝ) : List (TrainingBlock N) → List (CalendarPhase N)
  | [] => []
  | b :: bs => ⟨totalDose bs/m,1,b.level⟩ :: planPhases m bs

def planActivity (m : ℝ) (bs : List (TrainingBlock N)) : ℝ → Fin N → ℝ :=
  rampCalendar (planPhases m bs)

def idealBank : List (TrainingBlock N) → Fin N → Fin N → ℝ
  | [] => 0
  | b :: bs => fun i ↦ coholdRow 1 (9/10) 0 (b.level i) b.level (idealBank bs i) b.dose

theorem planPhases_levels (m : ℝ) (bs : List (TrainingBlock N)) :
    ∀ p ∈ planPhases m bs,∀ i,p.level i ∈ Icc 0 1 := by
  induction bs with
  | nil => simp [planPhases]
  | cons b bs ih =>
    intro p hp i
    rcases List.mem_cons.mp hp with rfl | hp
    · exact b.bounded i
    · exact ih p hp i

theorem planPhases_valid {m : ℝ} (hm : 0 < m) (bs : List (TrainingBlock N)) :
    ∀ p ∈ planPhases m bs,0 < p.duration ∧ 0 ≤ p.start := by
  induction bs with
  | nil => simp [planPhases]
  | cons b bs ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨by norm_num,div_nonneg (totalDose_nonneg bs) hm.le⟩
    · exact ih p hp

theorem planActivity_bounds (m : ℝ) (bs : List (TrainingBlock N)) (t : ℝ) (i : Fin N) :
    planActivity m bs t i ∈ Icc 0 1 :=
  rampCalendar_bounds (by norm_num) _ (planPhases_levels m bs) t i

theorem planActivity_lipschitz (m : ℝ) (bs : List (TrainingBlock N)) (i : Fin N) :
    LipschitzWith (rampCalendarL 1 (planPhases m bs)) (fun t ↦ planActivity m bs t i) :=
  rampCalendar_lipschitz (by norm_num) _ (planPhases_levels m bs) i

theorem planActivity_zero {m : ℝ} (hm : 0 < m) (bs : List (TrainingBlock N)) :
    planActivity m bs 0=0 := rampCalendar_zero _ (planPhases_valid hm bs)

theorem planActivity_prefix (m : ℝ) (b : TrainingBlock N) (bs : List (TrainingBlock N))
    {t : ℝ} (ht : t ≤ totalDose bs/m) : planActivity m (b::bs) t=planActivity m bs t := by
  have hr : phaseRamp (⟨totalDose bs/m,1,b.level⟩ : CalendarPhase N) t=0 :=
    phaseRamp_before _ (by norm_num) ht
  funext i
  simp only [planActivity,planPhases,rampCalendar,phaseBlend,
    hr,sub_zero,one_mul,zero_mul,add_zero]

theorem planActivity_latest (m : ℝ) (b : TrainingBlock N) (bs : List (TrainingBlock N))
    {t : ℝ} (ht : totalDose bs/m+1 ≤ t) : planActivity m (b::bs) t=b.level :=
  rampCalendar_latest _ _ (by norm_num) ht

theorem coholdRow_dose {m : ℝ} (hm : m ≠ 0) (β U ai : ℝ) (a w : Fin N → ℝ) (D : ℝ) :
    coholdRow m β U ai a w (D/m)=coholdRow 1 β U ai a w D := by
  have h₁ : m*β*ai*(D/m)=1*β*ai*D := by field_simp
  have h₂ : m*((1-β)*(∑ j,a j^2)+β*ai)*(D/m)=1*((1-β)*(∑ j,a j^2)+β*ai)*D := by
    field_simp
  funext j
  unfold coholdRow
  rw [h₁,h₂]

/-- The finite block product is an approximation theorem for the
integrated bank, proved by induction over the actual calendar. Every
block pays its finite ramp and its own entering D4 tail once. -/
theorem plan_bank_error {P : Parameters} {H : ℝ≥0} {S : PhysicalState N 1 Unit Unit}
    {x : ℝ → Fin N → ℝ} (B : ControlledBank P H S x (fun _ ↦ 0))
    (hP : (P.rate : ℝ)=1) (hS : ∀ i,mindTrace S.val i () ≤ 1)
    (hS₀ : ∀ i j,mindRelation S.val i j=0)
    (hx : ∀ t ∈ Icc (0 : ℝ) H,∀ i,x t i ∈ Icc 0 1)
    {K : ℝ} (hK : 0 ≤ K) (hW : ∀ t ∈ Icc (0 : ℝ) H,‖fullBank (B.state t)‖ ≤ K)
    (bs : List (TrainingBlock N)) (hsmall : ∀ b ∈ bs,(P.m : ℝ) ≤ b.dose)
    (hH : totalDose bs/(P.m : ℝ) ≤ H)
    (hmatch : ∀ t ∈ Icc 0 (totalDose bs/(P.m : ℝ)),x t=planActivity P.m bs t)
    (i : Fin N) :
    ‖euclideanLift (relationRow (B.state (totalDose bs/(P.m : ℝ))) i-idealBank bs i)‖ ≤
      bs.length*(Real.sqrt N*sourceLW N P 0 1 K*Real.exp 1) := by
  have hm : 0 < (P.m : ℝ) := by exact_mod_cast P.m_pos
  induction bs with
  | nil =>
    have hz : relationRow S.val i=0 := funext (hS₀ i)
    simp [totalDose,B.initial,idealBank,hz]
  | cons b bs ih =>
    have htime : totalDose (b::bs)/(P.m : ℝ)=totalDose bs/(P.m : ℝ)+b.dose/(P.m : ℝ) := by
      simp only [totalDose,add_div]
    have hbs : totalDose bs/(P.m : ℝ) ≤ H := by
      rw [htime] at hH
      linarith [div_nonneg b.positive.le hm.le]
    have hprefix : ∀ t ∈ Icc 0 (totalDose bs/(P.m : ℝ)),x t=planActivity P.m bs t := by
      intro t ht
      have he := hmatch t ⟨ht.1,by rw [htime]; linarith [div_nonneg b.positive.le hm.le,ht.2]⟩
      exact he.trans (planActivity_prefix _ b bs ht.2)
    have hp := ih (fun c hc ↦ hsmall c (List.mem_cons_of_mem b hc)) hbs hprefix
    have hflat : ∀ t ∈ Icc (totalDose bs/(P.m : ℝ)+1)
        (totalDose bs/(P.m : ℝ)+b.dose/(P.m : ℝ)),x t=b.level := by
      intro t ht
      exact (hmatch t ⟨by linarith [div_nonneg (totalDose_nonneg bs) hm.le,ht.1],
        by rw [htime]; exact ht.2⟩).trans (planActivity_latest _ b bs ht.1)
    have he := B.phase_block_error hP hS hx (div_nonneg (totalDose_nonneg bs) hm.le)
      (div_nonneg b.positive.le hm.le) (by rwa [← htime]) b.level (idealBank bs i)
      b.bounded hflat b.effective hK hW (by intro _; norm_num) i
    rw [coholdRow_dose hm.ne'] at he
    change ‖euclideanLift (relationRow (B.state (totalDose (b::bs)/(P.m : ℝ))) i-
      idealBank (b::bs) i)‖ ≤ _
    rw [htime]
    change ‖euclideanLift (relationRow (B.state (totalDose bs/(P.m : ℝ)+b.dose/(P.m : ℝ))) i-
      coholdRow 1 (9/10) 0 (b.level i) b.level (idealBank bs i) b.dose)‖ ≤ _
    have hsum := he.trans (add_le_add hp (le_refl (Real.sqrt N*sourceLW N P 0 1 K*Real.exp 1)))
    simpa only [Pi.zero_apply,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using hsum

end
end MindFormal.A595Carried.CT1
