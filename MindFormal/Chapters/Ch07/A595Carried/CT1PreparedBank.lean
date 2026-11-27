import MindFormal.Chapters.Ch07.A595Carried.CT1CalendarFinish

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation
open scoped NNReal BigOperators

variable {N : ℕ}

/-- The final blank and fixed physical feature pulse are integrated and
priced with the training. Any prescribed positive upper bound on the
learning/activity time-scale ratio can be met without removing II. -/
theorem prepared_bank_approx (bs : List (TrainingBlock N)) (_hbs : bs ≠ [])
    (z : Fin N → ℝ) (hz : ∀ i,z i ∈ Icc 0 1) {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) :
    ∃ P : Parameters,P.ν=1 ∧ P.rate=1 ∧ (P.m : ℝ) < μ ∧
    ∃ H : ℝ≥0,0 < H ∧ (H : ℝ)=totalDose bs/(P.m : ℝ)+2 ∧
    ∃ B : ControlledBank P H (start N) (finishedActivity P.m bs z) (fun _ ↦ 0),
      (∀ b ∈ bs,(P.m : ℝ) ≤ b.dose) ∧
      (∀ i,mindActivity (B.state H) i=z i) ∧
      (∀ t ∈ Icc (0 : ℝ) H,‖fullBank (B.state t)‖ ≤ doseBankBound N (totalDose bs+2)) ∧
      (∀ i j,|mindRelation (B.state H) i j-idealBank bs i j| < ε) := by
  let D := totalDose bs
  let K := doseBankBound N (D+2)
  let C₁ := (bs.length : ℝ)*(Real.sqrt N*
    ((1/10 : ℝ)*(2*N*K+N)+(9/10 : ℝ)*(3+K))*Real.exp 1)
  let C₂ := 2*(((1/10 : ℝ)*N+9/10)*K+9/10)
  have hD : 0 ≤ D := totalDose_nonneg bs
  have hK : 0 ≤ K := doseBankBound_nonneg (by linarith)
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  obtain ⟨q,hq₀,hqμ,hq₁,hqd,hqε⟩ := small_gain bs hε (add_nonneg hC₁ hC₂) hμ
  let P : Parameters := ⟨1,q,1,by norm_num,hq₀,by norm_num⟩
  have hm : 0 < (P.m : ℝ) := by exact_mod_cast hq₀
  let a := D/(P.m : ℝ)
  have ha : 0 ≤ a := div_nonneg hD hm.le
  let H : ℝ≥0 := ⟨a+2,by linarith⟩
  have hH : 0 < H := by change 0 < a+2; linarith
  let x := finishedActivity P.m bs z
  have hx : ∀ t ∈ Icc (0 : ℝ) H,∀ i,x t i ∈ Icc 0 1 :=
    fun t _ i ↦ finished_bounds _ _ _ hz t i
  obtain ⟨B⟩ := controlled_bank P H (start N) x (fun _ ↦ 0)
    (continuous_pi (fun i ↦ (finished_lipschitz _ _ _ hz i).continuous)) continuous_const
    (fun i ↦ (finished_lipschitz _ _ _ hz i).lipschitzOnWith.absolutelyContinuousOnInterval)
    (fun i ↦ congrFun (finished_zero hm bs z) i) hx (fun _ _ _ ↦ rfl)
  have hdose : (P.m : ℝ)*H ≤ D+2 := by
    have he : (P.m : ℝ)*H=D+2*(P.m : ℝ) := by
      change (P.m : ℝ)*(D/(P.m : ℝ)+2)=D+2*(P.m : ℝ)
      field_simp
    rw [he]
    linarith
  have hW : ∀ t ∈ Icc (0 : ℝ) H,‖fullBank (B.state t)‖ ≤ K := by
    intro t ht
    have hb := B.dose_bound (fun _ ↦ by norm_num [start,mindTrace]) hx
      continuous_const (fun _ ↦ rfl) hdose ht
    have hz₀ : fullBank (start N).val=0 := rfl
    simpa only [hz₀,norm_zero,zero_add,K,doseBankBound] using hb
  refine ⟨P,rfl,rfl,hqμ,H,hH,rfl,B,hqd,?_,hW,?_⟩
  · intro i
    rw [B.activity]
    exact congrFun (finished_end _ bs z) i
  · intro i j
    have he := plan_bank_error B (by norm_num [P]) (fun _ ↦ by norm_num [start,mindTrace])
      (fun _ _ ↦ rfl) hx hK hW bs hqd (by change a ≤ a+2; linarith)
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
    have hf := B.final_ramps_error hx hK ha (by rfl) hW i j
    have hf' : |mindRelation (B.state H) i j-mindRelation (B.state a) i j| ≤
        (P.m : ℝ)*C₂ := by
      apply hf.trans_eq
      dsimp only [C₂,calendarRelationL,calendarRelationM]
      ring
    have hb := (abs_sub_le (mindRelation (B.state H) i j) (mindRelation (B.state a) i j)
      (idealBank bs i j)).trans (add_le_add hf' hp)
    have hh : (P.m : ℝ)*C₂+(P.m : ℝ)*C₁=(P.m : ℝ)*(C₁+C₂) := by ring
    rw [hh] at hb
    exact hb.trans_lt hqε

end
end MindFormal.A595Carried.CT1
