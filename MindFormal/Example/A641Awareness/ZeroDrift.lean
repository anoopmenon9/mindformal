import MindFormal.Example.UnconfinedLearning.EnteringContrast
import MindFormal.Example.UnconfinedLearning.AttentionExcursions
import MindFormal.Equations.NativeRaceCertificate
import MindFormal.Run.NativeHeldFocus

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ZeroDrift
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology UnconfinedLearning
open scoped NNReal BigOperators

theorem target_zero (ε : ℝ) :
    normalizedTarget (mind ε).activity.σ (mind ε).activity.g
      (assembledInputs (mind ε).drift (fun _ ↦ 1) (fun _ ↦ 0) 0) 0 = 0 := by
  have he : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2:ℝ)]
  have hi : Real.exp (-2) ≤ 1/3 := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) he
  have hψ : transform.ψ (1/2) ≤ 1/6 := by
    rw [transform_formula]
    norm_num
    linarith
  have hψ0 := transform.nonneg (1/2)
  have hpool : 0 < 1+transform.ψ (1/2) := by positivity
  have hshare : transform.ψ (1/2)/(1+transform.ψ (1/2)) ≤ 1/4 := by
    apply (div_le_iff₀ hpool).mpr
    linarith
  norm_num [normalizedTarget,pool,assembledInputs,rawInput,EquationInstance.drift,
    mind,drive,mindValue,mindTrace,mindActivity,mindRelation,Fin.sum_univ_one,
    Fin.sum_univ_two]
  exact hshare

/-- All four continuous writers vanish at the same physical zero state,
with the actual positive entering primary delivery and no unfinished pulse.
The admitted coefficients, positive innovations and later modes remain active. -/
theorem writers_zero (ε : ℝ) :
    assembledDrift (mind ε).drift (fun _ ↦ 1) (fun _ ↦ 0) 0 = 0 := by
  funext c
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,v⟩ | ⟨i,l⟩))
  · simp [assembledDrift,EquationInstance.drift,mind,mindTrace,mindActivity,
      mindRelation]
  · have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change (1:ℝ)*(_-0)=0
    simpa only [one_mul,sub_zero,EquationInstance.drift] using target_zero ε
  · simp [assembledDrift,EquationInstance.drift,mind,mindTrace]
  · simp [assembledDrift,EquationInstance.drift,mind,mindTrace,mindActivity]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem first_act (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) :
    ((((global ε hε G hG ω).native H false).search 0).event)=some (0,0) := by
  let R := global ε hε G hG ω
  have hg : 0 ≤ R.reads.guards false (R.realPath 0) 0 := by
    change 0 ≤ contrast (R.state 0)-0
    rw [global_zero]
    simp [contrast,mindValue]
  obtain ⟨t,ht,he⟩ := native_first_certificate ((R.native H false).search 0) 0
    (L:=0) (U:=0) (by rw [(R.native H false).initial_release]) H.coe_nonneg
    (fun s hs hlt _ ↦ by rw [(R.native H false).initial_release] at hs; linarith)
    hg (by intro s hs j hj; exact False.elim (hj (Subsingleton.elim _ _)))
  have ht0 : t=0 := le_antisymm ht.2 ht.1
  subst t
  exact he

theorem entering_pulse_zero (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) :
    (global ε hε G hG ω).pulse 0=fun _ ↦ 0 := by
  let R := global ε hε G hG ω
  have hquiet : ∀ m,((R.native 0 true).search m).event=none := by
    apply native_schedule_quiet
    intro t ht _ i
    have ht0 : t=0 := le_antisymm ht.2 ht.1
    subst t
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    change min (mindActivity (R.state 0) 0-0)
      (mindActivity (R.state 0) 0+
        (Real.tanh (mindValue (R.state 0) 0 0 ())+Real.tanh (mindValue (R.state 0) 0 1 ()))/10-1)<0
    rw [global_zero]
    norm_num [mindActivity,mindValue]
  exact native_schedule_quiet_pulse (R.native 0 true) hquiet 0

theorem actual_entering_drift (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,assembledDrift (global ε hε G hG ω).data
      ((global ε hε G hG ω).input 0) ((global ε hε G hG ω).pulse 0)
      ((global ε hε G hG ω).state 0)=0 := by
  filter_upwards [ae_global_identification ε hε G hG] with ω hh
  rw [input_at_zero ε hε G hG ω hh.2,entering_pulse_zero,global_zero,global_drift]
  exact writers_zero ε

/-- The constructed all-time native contrast has infinitely many unit
increments larger than one. Independence and positive probability are derived
from the original Brownian block law, rather than supplied as recurrence. -/
theorem contrast_increments (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,∃ᶠ n : ℕ in atTop,
      1 < contrast ((global ε hε G hG ω).state ((n:ℝ)+1))-
        contrast ((global ε hε G hG ω).state n) := by
  let c := ε*Real.sqrt (5/4:ℝ)
  have hc : 0 < c := mul_pos hε (Real.sqrt_pos.mpr (by norm_num))
  have hB := brownian_law G
  have hs : StrictMono (fun n : ℕ ↦ (n:ℝ≥0)) := by
    intro n m h
    change (n:ℝ≥0) < (m:ℝ≥0)
    exact_mod_cast h
  let y : ℝ≥0 → ℝ := fun t ↦ (1/c+1)*(t:ℝ)
  have hr := BrownianOccupation.ae_frequently_scaledBlock_tube
    hB.toIsPreBrownianReal.isBrownianReal_mk
    hB.toIsPreBrownianReal.measurable_mk hB.toIsPreBrownianReal.continuous_mk
    hs y (by fun_prop) (by simp [y]) (by norm_num : (0:ℝ)<1)
  filter_upwards [hr,hB.mk_ae_forall_eq,ae_global_identification ε hε G hG]
    with ω hr he hid
  apply hr.mono
  intro n hn
  have h := (abs_lt.mp (hn 1 le_rfl)).1
  have hh : -1 < (brownian G ((n:ℝ≥0)+1) ω-brownian G n ω)-(1/c+1) := by
    simpa [BrownianOccupation.scaledBlock,y,he] using h
  rw [hid.1 _ (by positivity),hid.1 _ (by positivity)]
  rw [Real.toNNReal_add (by positivity) (by norm_num),Real.toNNReal_natCast,
    Real.toNNReal_one]
  have hm := mul_lt_mul_of_pos_left hh hc
  have hd : c*(1/c)=1 := mul_div_cancel₀ _ hc.ne'
  change 1 < c*brownian G ((n:ℝ≥0)+1) ω-c*brownian G n ω
  nlinarith

/-- Zero entering drift does not even force pathwise convergence of the
complete state. This witness has two unequal III rates, changing surprise
gain, original positive noise, native focus/actions and strict-past returns. -/
theorem no_state_limit (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,∀ z : MindState (Fin 1) 2 Unit Unit,
      ¬ Tendsto (fun t : ℝ ↦ (global ε hε G hG ω).state t) atTop (𝓝 z) := by
  filter_upwards [contrast_increments ε hε G hG] with ω hi z hz
  have hc : Continuous (contrast : MindState (Fin 1) 2 Unit Unit → ℝ) := by
    unfold contrast mindValue
    fun_prop
  have hn : Tendsto (fun n : ℕ ↦ contrast ((global ε hε G hG ω).state n))
      atTop (𝓝 (contrast z)) := (hc.tendsto z).comp (hz.comp tendsto_natCast_atTop_atTop)
  have hn' : Tendsto (fun n : ℕ ↦ contrast ((global ε hε G hG ω).state ((n:ℝ)+1)))
      atTop (𝓝 (contrast z)) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using hn.comp (tendsto_add_atTop_nat 1)
  have hd := hn'.sub hn
  rw [sub_self] at hd
  have hl : ∀ᶠ n : ℕ in atTop,
      contrast ((global ε hε G hG ω).state ((n:ℝ)+1))-
        contrast ((global ε hε G hG ω).state n)<1 :=
    hd.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨n,hn,hn'⟩ := (hi.and_eventually hl).exists
  exact (not_lt_of_gt hn) hn'

end
end MindFormal.A641Awareness.ZeroDrift
