import MindFormal.Example.A641Practice.PreparationOutcomes
import MindFormal.Example.A595Trade.Consequential

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Preparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem first_count (i : Fin 6) : RetainedClock.nextIndex (A595Carried.firstRecord i)=1 := by
  apply A595Trade.Exclusion.nextIndex_eq
  · simp [A595Carried.firstRecord,emptyActionSlot]
  · intro j hj
    have hj0 : j=0 := by omega
    simp [A595Carried.firstRecord,hj0]

theorem first_pulse (cost : ℝ) (probe changed : Bool) (prep : Bool) :
    returned cost probe changed (1/5,A595Carried.firstRecord (favored prep))=
      primary cost (Sum.inl (favored prep)) := by
  simp only [returned,pulseLabel,TaskPreparations.lastSlot,first_count]
  norm_num [A595Carried.firstRecord,diagnostic]

theorem residual_zero_bound {ε : ℝ} (he : 0 ≤ ε) (noise : ℝ) (s : State)
    (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hr : ∀ i,mindTrace s i ()∈Icc (0:ℝ) (1001/1000)) (b : Fin 2) :
    |assembledResidual (mind ε noise).drift 0 s () b| ≤ (3303/50)*ε*‖valueBank s‖ := by
  let d := (mind ε noise).drift
  have hh (j : Fin 6) : |assembledPresenceRate d s j-d.presence (mindTrace s j)/d.τ ()| ≤ (1101/100)*ε := by
    have hp := presence_bounds he noise (mindTrace s j) (fun l ↦ by cases l;exact (hr j).1)
    rw [tau_eq,div_one]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg hp.1]
      dsimp only [d]
      linarith [presence_rate_bound he noise s hx hr j,hp.2])
  have hs := TaskPreparations.sum_bound
    (fun j ↦ (assembledPresenceRate d s j-d.presence (mindTrace s j)/d.τ ())*mindValue s j b ())
    (fun j ↦ by
      rw [abs_mul]
      exact mul_le_mul (hh j) (show |mindValue s j b ()| ≤ ‖valueBank s‖ by
        simpa only [valueBank,Real.norm_eq_abs] using norm_le_pi_norm (valueBank s) (j,b))
        (abs_nonneg _) (by positivity))
  change |d.reward 0 b+∑ j,_| ≤ _
  rw [reward_eq]
  norm_num at hs ⊢
  linarith

theorem residual_shift (ε noise : ℝ) (s : State) (u : Fin 6 → ℝ) (b : Fin 2) :
    assembledResidual (mind ε noise).drift u s () b=
      u (if b=0 then 4 else 5)+assembledResidual (mind ε noise).drift 0 s () b := by
  simp only [assembledResidual,reward_eq,Pi.zero_apply,zero_add]

/-- At the primary pulse's onset, the continuous full state is shared by
the two instantaneous inputs. Both elementwise surprises increase, so the
actual nonconstant gain changes strictly. -/
theorem pulse_gain {ε : ℝ} (he : 0 ≤ ε) (he₁ : ε ≤ 1/1000000)
    (noise : ℝ) (s : State) (hx : ∀ i,mindActivity s i∈Icc (0:ℝ) (1001/1000))
    (hr : ∀ i,mindTrace s i ()∈Icc (0:ℝ) (1001/1000))
    (hv : ‖valueBank s‖ ≤ 2) (cost : ℝ) (hc : cost∈Icc (0:ℝ) 1) (prep : Bool) :
    (mind ε noise).drift.gain (fun a b ↦ |assembledResidual (mind ε noise).drift 0 s a b|) <
      (mind ε noise).drift.gain (fun a b ↦
        |assembledResidual (mind ε noise).drift (primary cost (Sum.inl (favored prep))) s a b|) := by
  have hzero (b : Fin 2) : |assembledResidual (mind ε noise).drift 0 s () b| < 1/1000 := by
    have hb := residual_zero_bound he noise s hx hr b
    have hm := mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ)≤(3303/50)*ε)
    linarith
  have hdel (b : Fin 2) : 1/10 ≤ primary cost (Sum.inl (favored prep)) (if b=0 then 4 else 5) := by
    cases prep <;> fin_cases b <;> norm_num [primary,favored]
    linarith [hc.1,hc.2]
  have hmore (b : Fin 2) :
      |assembledResidual (mind ε noise).drift 0 s () b| <
        |assembledResidual (mind ε noise).drift (primary cost (Sum.inl (favored prep))) s () b| := by
    rw [residual_shift ε noise s (primary cost (Sum.inl (favored prep))) b]
    have ha := abs_le.mp (hzero b).le
    have hh : (1/1000:ℝ) < primary cost (Sum.inl (favored prep)) (if b=0 then 4 else 5)+
        assembledResidual (mind ε noise).drift 0 s () b := by linarith [hdel b,ha.1]
    exact (hzero b).trans (hh.trans_le (le_abs_self _))
  change 0+PageFamily.gain 1 _ < 0+PageFamily.gain 1 _
  simp only [zero_add,PageFamily.gain,one_mul,add_lt_add_iff_left]
  have hleft : (0:ℝ) ≤ |assembledResidual (mind ε noise).drift 0 s () 0|+
      |assembledResidual (mind ε noise).drift 0 s () 1| := by positivity
  have hright : (0:ℝ) ≤ |assembledResidual (mind ε noise).drift (primary cost (Sum.inl (favored prep))) s () 0|+
      |assembledResidual (mind ε noise).drift (primary cost (Sum.inl (favored prep))) s () 1| := by positivity
  exact Saturation.ratio_strictMono hleft hright (add_lt_add (hmore 0) (hmore 1))

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (ε noise : ℝ) (he : 0 < ε) (hn : 0 < noise)
  (cost : ℝ) (hc : cost∈Icc (0:ℝ) 1) (prep probe changed : Bool)

theorem actual_pulse {z : Ω}
    (hz : (experiment B hB ε noise he hn cost hc prep probe changed).own.data.toPhysicalNoiseData.Good z) :
    ((experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z).input (1/5)=
      primary cost (Sum.inl (favored prep)) := by
  let G := (experiment B hB ε noise he hn cost hc prep probe changed).supportHistory z
  have hevent := initial_events G prep (actual_initial B hB ε noise he hn cost hc prep probe changed z)
    (ε:=ε) (noise:=noise) rfl horizon false
  rw [actual_input B hB ε noise he hn cost hc prep probe changed hz (by norm_num)]
  rw [A595Carried.past_firstRecord _ (favored prep) hevent (by norm_num) (by
    change (1/5:ℝ) ≤ (mind ε noise).pause false
    norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
      A595Carried.Source.withGain,scaledPresence,pageDrive,RationalMind.toInstance,data])]
  exact first_pulse cost probe changed prep

end
end MindFormal.A641Practice.Preparation
