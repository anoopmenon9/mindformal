import MindFormal.Chapters.Ch07.A595Carried.CT1InputChange
import MindFormal.Chapters.Ch07.A595Carried.CT1CommonGain

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation
open scoped NNReal BigOperators

variable {N : ℕ}

/-- One fixed physical encoder: the view selects existing feature ports,
and every history uses this same unit triangular pulse after its blank. -/
def featurePulse (a : ℝ) (z : Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  max (1-|2*(t-a-3/2)|) 0*z i

theorem featurePulse_continuous (a : ℝ) (z : Fin N → ℝ) : Continuous (featurePulse a z) := by
  unfold featurePulse
  fun_prop

theorem featurePulse_bounds (a : ℝ) (z : Fin N → ℝ) (hz : ∀ i,z i ∈ Icc 0 1)
    (t : ℝ) (i : Fin N) : featurePulse a z t i ∈ Icc 0 1 := by
  have h : max (1-|2*(t-a-3/2)|) 0 ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_right _ _,max_le (by linarith [abs_nonneg (2*(t-a-3/2))]) zero_le_one⟩
  exact ⟨mul_nonneg h.1 (hz i).1,(mul_le_mul h.2 (hz i).2 (hz i).1 zero_le_one).trans_eq (one_mul 1)⟩

theorem featurePulse_before (a : ℝ) (z : Fin N → ℝ) {t : ℝ} (ht : t ≤ a+1) :
    featurePulse a z t=0 := by
  funext i
  have h : 1 ≤ |2*(t-a-3/2)| := by
    rw [abs_of_nonpos (by linarith : 2*(t-a-3/2) ≤ 0)]
    linarith
  simp only [featurePulse,max_eq_right (by linarith : 1-|2*(t-a-3/2)| ≤ 0),zero_mul,Pi.zero_apply]

theorem featurePulse_after (a : ℝ) (z : Fin N → ℝ) {t : ℝ} (ht : a+2 ≤ t) :
    featurePulse a z t=0 := by
  funext i
  have h : 1 ≤ |2*(t-a-3/2)| := by
    rw [abs_of_nonneg (by linarith : 0 ≤ 2*(t-a-3/2))]
    linarith
  simp only [featurePulse,max_eq_right (by linarith : 1-|2*(t-a-3/2)| ≤ 0),zero_mul,Pi.zero_apply]

def pulseBankBound (N : ℕ) (D : ℝ) : ℝ := D*Real.exp (((1/10)*(N : ℝ)+9/10)*D)

def pulsePreparationError (bs : List (TrainingBlock N)) : ℝ :=
  let K := pulseBankBound N (totalDose bs+2)
  (bs.length : ℝ)*(Real.sqrt N*((1/10)*(2*N*K+N)+(9/10)*(3+K))*Real.exp 1)+
    2*(((1/10)*N+9/10)*K+1)

theorem pulsePreparationError_nonneg (bs : List (TrainingBlock N)) :
    0 ≤ pulsePreparationError bs := by
  have hD := totalDose_nonneg bs
  unfold pulsePreparationError pulseBankBound
  positivity

/-- Actual nonnegative physical feature inputs occupy the last pulse.
Their contribution to both writers is charged, in addition to trace lag
and both ramps. The entering bank is still acquired from zero. -/
theorem prepared_pulse_gain (P : Parameters) (hrate : (P.rate : ℝ)=1)
    (hm₁ : (P.m : ℝ) < 1) (bs : List (TrainingBlock N))
    (hsmall : ∀ b ∈ bs,(P.m : ℝ) ≤ b.dose)
    (z : Fin N → ℝ) (hz : ∀ i,z i ∈ Icc 0 1) {ε : ℝ}
    (herr : (P.m : ℝ)*pulsePreparationError bs < ε) :
    ∃ H : ℝ≥0,0 < H ∧ (H : ℝ)=totalDose bs/(P.m : ℝ)+2 ∧
    ∃ B : ControlledBank P H (start N) (finishedActivity P.m bs z)
      (featurePulse (totalDose bs/(P.m : ℝ)) z),
      (∀ i,mindActivity (B.state H) i=z i) ∧
      (∀ t ∈ Icc (0 : ℝ) H,‖fullBank (B.state t)‖ ≤ pulseBankBound N (totalDose bs+2)) ∧
      (∀ i j,|mindRelation (B.state H) i j-idealBank bs i j| < ε) := by
  let D := totalDose bs
  let K := pulseBankBound N (D+2)
  let C₁ := (bs.length : ℝ)*(Real.sqrt N*
    ((1/10 : ℝ)*(2*N*K+N)+(9/10 : ℝ)*(3+K))*Real.exp 1)
  let C₂ := 2*(((1/10 : ℝ)*N+9/10)*K+1)
  have hD : 0 ≤ D := totalDose_nonneg bs
  have hK : 0 ≤ K := by dsimp only [K,pulseBankBound]; positivity
  have herror : (P.m : ℝ)*(C₁+C₂) < ε := herr
  have hm : 0 < (P.m : ℝ) := by exact_mod_cast P.m_pos
  let a := D/(P.m : ℝ)
  have ha : 0 ≤ a := div_nonneg hD hm.le
  let H : ℝ≥0 := ⟨a+2,by linarith⟩
  have hH : 0 < H := by change 0 < a+2; linarith
  let x := finishedActivity P.m bs z
  let u := featurePulse a z
  have hu : Continuous u := featurePulse_continuous a z
  have hx : ∀ t ∈ Icc (0 : ℝ) H,∀ i,x t i ∈ Icc 0 1 :=
    fun t _ i ↦ finished_bounds _ _ _ hz t i
  obtain ⟨B⟩ := controlled_bank P H (start N) x u
    (continuous_pi (fun i ↦ (finished_lipschitz _ _ _ hz i).continuous)) hu
    (fun i ↦ (finished_lipschitz _ _ _ hz i).lipschitzOnWith.absolutelyContinuousOnInterval)
    (fun i ↦ congrFun (finished_zero hm bs z) i) hx (fun _ _ _ ↦ rfl)
  have hdose : (P.m : ℝ)*H ≤ D+2 := by
    have he : (P.m : ℝ)*H=D+2*(P.m : ℝ) := by
      change (P.m : ℝ)*(D/(P.m : ℝ)+2)=D+2*(P.m : ℝ)
      field_simp
    rw [he]
    linarith
  have huB : ∀ t ∈ Icc (0 : ℝ) H,∀ i,|u t i| ≤ 1 := by
    intro t _ i
    rw [abs_of_nonneg (featurePulse_bounds a z hz t i).1]
    exact (featurePulse_bounds a z hz t i).2
  have hW : ∀ t ∈ Icc (0 : ℝ) H,‖fullBank (B.state t)‖ ≤ K := by
    intro t ht
    have hb := B.bank_bound (fun _ ↦ by norm_num [start,mindTrace]) hx hu
      (by norm_num : (0 : ℝ) ≤ 1) huB ht
    have hz₀ : fullBank (start N).val=0 := rfl
    rw [hz₀,norm_zero,zero_add] at hb
    have hf : calendarRelationM P 1 1 1*H ≤ D+2 := by
      norm_num [calendarRelationM]
      exact hdose
    have he : calendarRelationL N P 1 1*t ≤ ((1/10)*(N : ℝ)+9/10)*(D+2) := by
      dsimp only [calendarRelationL]
      nlinarith [mul_le_mul_of_nonneg_left ht.2 hm.le]
    exact hb.trans (mul_le_mul hf (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by linarith))
  let A : ℝ≥0 := ⟨a,ha⟩
  let B₀ := (B.truncate A (by change a ≤ a+2; linarith)).changeInput (fun _ ↦ 0)
    (fun t ht ↦ featurePulse_before a z (by
      have ht' : t ≤ a := ht.2
      linarith))
  have hsub (t : ℝ) (ht : t ∈ Icc (0 : ℝ) A) : t ∈ Icc (0 : ℝ) H :=
    ⟨ht.1,by change t ≤ a+2; have ht' : t ≤ a := ht.2; linarith⟩
  refine ⟨H,hH,rfl,B,?_,hW,?_⟩
  · intro i
    rw [B.activity]
    exact congrFun (finished_end _ bs z) i
  · intro i j
    have he := plan_bank_error B₀ hrate (fun _ ↦ by norm_num [start,mindTrace])
      (fun _ _ ↦ rfl) (fun t ht ↦ hx t (hsub t ht)) hK
      (fun t ht ↦ hW t (hsub t ht)) bs hsmall le_rfl
      (fun t ht ↦ finished_prefix _ bs z ht.2) i
    have hj := PiLp.norm_apply_le (euclideanLift
      (relationRow (B.state a) i-idealBank bs i)) j
    have hj' : |mindRelation (B.state a) i j-idealBank bs i j| ≤
        ‖euclideanLift (relationRow (B.state a) i-idealBank bs i)‖ := by
      simpa only [euclideanLift_apply,activityVector,WithLp.ofLp_toLp,Real.norm_eq_abs,
        Pi.sub_apply,relationRow] using hj
    have hp : |mindRelation (B.state a) i j-idealBank bs i j| ≤ (P.m : ℝ)*C₁ := by
      apply (hj'.trans he).trans_eq
      dsimp only [C₁,sourceLW]
      ring
    have hf := B.transition_bound hu (fun _ ↦ by norm_num [start,mindTrace]) hx
      (by norm_num : (0 : ℝ) ≤ 1) huB hW ⟨ha,by change a ≤ a+2; linarith⟩
      (show a+2 ∈ Icc a (H : ℝ) from ⟨by linarith,le_rfl⟩)
    have hjf := (norm_le_pi_norm (fullBank (B.state (a+2))-fullBank (B.state a)) (i,j)).trans hf
    have hf' : |mindRelation (B.state H) i j-mindRelation (B.state a) i j| ≤
        (P.m : ℝ)*C₂ := by
      apply hjf.trans_eq
      dsimp only [C₂,calendarRelationL,calendarRelationM]
      ring
    have hb := (abs_sub_le (mindRelation (B.state H) i j) (mindRelation (B.state a) i j)
      (idealBank bs i j)).trans (add_le_add hf' hp)
    have hh : (P.m : ℝ)*C₂+(P.m : ℝ)*C₁=(P.m : ℝ)*(C₁+C₂) := by ring
    rw [hh] at hb
    exact hb.trans_lt herror

end
end MindFormal.A595Carried.CT1
