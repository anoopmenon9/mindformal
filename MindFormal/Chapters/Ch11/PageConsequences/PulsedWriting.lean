import MindFormal.Chapters.Ch11.PageConsequences.AttentionAssembly
import MindFormal.Example.PageRoleBounds
import MindFormal.Chapters.Ch11.PageReductions.FlatEnclosure
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory Page PageReductions.Flat
open scoped NNReal BigOperators

set_option maxHeartbeats 1600000 in
-- Full finite-coordinate dynamics require this elaboration budget.
/-- P3 uses the complete finite effective-input calendar, including earlier
native pulses and their expiries. The equality `calendar` describes the
actual pulse field, not a prescribed replacement schedule. Full activity and
D4 relaxation costs are derived without a quiet-focus hypothesis. -/
theorem pulsed_relaxation {N : ℕ} (P : Parameters N)
    (G : PhysicalGlobalData N 1 Unit Unit)
    (hd : G.data=canonicalPresenceData (mind P).drift) (hres : P.residue=0)
    (H : ℝ≥0) (start : G.state 0=0)
    {K : Type*} [Fintype K] (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ)
    (hc : ∀ k,0 ≤ cut k) {X Kw bx : ℝ}
    (hbx : 0 ≤ bx) (_hKw : 0 ≤ Kw) (hX : 1-P.activity.g ≤ X)
    (model : ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump t) i=
        stepSignal cut targetJump t i)
    (calendar : ∀ᵐ t ∂volume,t ∈ Icc (0:ℝ) H →
      (fun i ↦ G.input t i+P.focus*G.pulse t i)=stepSignal cut inputJump t)
    (caps : ∀ t ∈ Icc (0:ℝ) H, ∀ i,mindActivity (G.state t) i ≤ X)
    (rows : ∀ t ∈ Icc (0:ℝ) H, ∀ i j,|mindRelation (G.state t) i j| ≤ Kw)
    (noise : ∀ t ∈ Icc (0:ℝ) H, ∀ i,|G.driver t.toNNReal (.inr (.inl i))| ≤ bx) :
    ∀ i,(∫ t in (0:ℝ)..(H:ℝ),|mindActivity (G.state t) i-stepSignal cut targetJump t i|) ≤
      activityError P X Kw (jumpVariation cut targetJump H) bx H ∧
      (∫ t in (0:ℝ)..(H:ℝ),|mindTrace (G.state t) i ()-
        expConv P.rate 0 (fun s ↦ stepSignal cut targetJump s i) t|) ≤
      activityError P X Kw (jumpVariation cut targetJump H) bx H := by
  intro i
  have hν : G.data.activity.ν=P.activity.ν := by rw [hd]; rfl
  have hrate : G.data.rate ()=P.rate := by rw [hd]; rfl
  let S := fun t ↦ stepSignal cut targetJump t i
  let x := fun t ↦ mindActivity (G.state t) i
  let y := expConv P.activity.ν 0 S
  let z := expConv P.activity.ν 0 (G.target i)
  have Si := stepSignal_integrable cut targetJump i 0 (H:ℝ)
  have xi : IntervalIntegrable x volume 0 H :=
    ((by unfold x mindActivity; fun_prop : Continuous x).intervalIntegrable 0 H)
  have Ti := G.target_integrable i H.coe_nonneg
  have yi : IntervalIntegrable y volume 0 H :=
    (expConv_integral (ν := P.activity.ν) (x₀ := 0) H.coe_nonneg
      Si).1.continuousOn.intervalIntegrable
  have zi : IntervalIntegrable z volume 0 H :=
    (expConv_integral (ν := P.activity.ν) (x₀ := 0) H.coe_nonneg
      Ti).1.continuousOn.intervalIntegrable
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have targetBound : ∀ᵐ t ∂volume,t ∈ Icc (0:ℝ) H →
      |G.target i t-S t| ≤ targetError P X Kw := by
    filter_upwards [calendar] with t ht htH
    have hh := active_target_error P hres (G.state t) (G.input t) (G.pulse t)
      (G.realPath t).property (G.input_nonneg t)
      (fun j ↦ (G.pulse_mem t j).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ zero_le_one))
      (caps t htH) (rows t htH) i
    have he : G.target i t=normalizedTarget P.activity.σ P.activity.g
        (assembledInputs (canonicalPresenceData (mind P).drift)
          (G.input t) (G.pulse t) (G.state t)) i := by
      unfold PhysicalGlobalData.target
      rw [hd]
      rfl
    rw [← he,ht htH,model t htH i] at hh
    exact hh
  have terr : (∫ t in (0:ℝ)..(H:ℝ),|G.target i t-S t|) ≤ H*targetError P X Kw := by
    have hh := intervalIntegral.integral_mono_ae_restrict (μ := volume) H.coe_nonneg
      (Ti.sub Si).abs (intervalIntegrable_const (c := targetError P X Kw)) (by
        filter_upwards [ae_restrict_of_ae targetBound,ae_restrict_mem measurableSet_Icc] with t
          ht hmem
        exact ht hmem)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hh
  have near : (∫ t in (0:ℝ)..(H:ℝ),|x t-z t|) ≤ H*(2*bx) := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) H.coe_nonneg (xi.sub zi).abs
      (intervalIntegrable_const (c := 2*bx)) (by
        intro t ht
        have he := G.activity_near_targetConv i (fun s hs ↦ noise s hs i) t ht
        change |x t-expConv G.data.activity.ν (mindActivity (G.state 0) i) (G.target i) t| ≤ _
          at he
        rw [hν,start] at he
        exact he)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hh
  have conv : (∫ t in (0:ℝ)..(H:ℝ),|z t-y t|) ≤ H*targetError P X Kw :=
    (expConv_integral_abs_sub P.activity.ν_pos H.coe_nonneg Ti Si).trans terr
  have lag := stepSignal_lag P.activity.ν_pos H.coe_nonneg cut targetJump hc i
  have xbound : (∫ t in (0:ℝ)..(H:ℝ),|x t-S t|) ≤
      activityError P X Kw (jumpVariation cut targetJump H) bx H := by
    have tri := intervalIntegral.integral_mono_on (μ := volume) H.coe_nonneg (xi.sub Si).abs
      (((xi.sub zi).abs.add (zi.sub yi).abs).add (yi.sub Si).abs) (by
        intro t ht
        linarith [abs_sub_le (x t) (z t) (S t),abs_sub_le (z t) (y t) (S t)])
    rw [intervalIntegral.integral_add ((xi.sub zi).abs.add (zi.sub yi).abs) (yi.sub Si).abs,
      intervalIntegral.integral_add (xi.sub zi).abs (zi.sub yi).abs] at tri
    dsimp [activityError]
    nlinarith [mul_nonneg H.coe_nonneg hbx]
  refine ⟨xbound,?_⟩
  have tr : (∫ t in (0:ℝ)..(H:ℝ),|mindTrace (G.state t) i ()-expConv P.rate 0 S t|)=
      ∫ t in (0:ℝ)..(H:ℝ),|expConv P.rate 0 x t-expConv P.rate 0 S t| := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le H.coe_nonneg] at ht
    have he := Logic.actual_trace_convolution G i () ht.1
    rw [start,hrate] at he
    change mindTrace (G.state t) i ()=Real.exp (-P.rate*t)*0+
      P.rate*∫ s in (0:ℝ)..t,Real.exp (-P.rate*(t-s))*x s at he
    dsimp only
    rw [he]
    simp only [expConv_eq,mul_zero,zero_add]
  rw [tr]
  exact (expConv_integral_abs_sub P.rate_pos H.coe_nonneg xi Si).trans xbound

set_option maxHeartbeats 1600000 in
-- Full finite-coordinate dynamics require this elaboration budget.
/-- Complete P3 segment dose to the actual native-pulse run. The cap is
closed using both writers with the maximal possible focus drive; the finite
calendar includes every pulse's identity, start and expiry. The error pays
the complete target variation, activity lag, D4 lag and all continuing losses. -/
theorem pulsed_write {N : ℕ} (P : Parameters N)
    (hsat : P.saturated=false) (hres : P.residue=0)
    (G : PhysicalGlobalData N 1 Unit Unit)
    (hd : G.data=canonicalPresenceData (mind P).drift)
    (H : ℝ≥0) (start : G.state 0=0)
    {C : Type*} [Fintype C] (cut : C → ℝ) (inputJump targetJump : C → Fin N → ℝ)
    (hc : ∀ k,0 ≤ cut k) (U X K bx bw : ℝ)
    (hU : 0 ≤ U) (hK : 0 ≤ K) (hbx : 0 ≤ bx) (hbw : 0 ≤ bw)
    (hX : 1-P.activity.g+2*bx ≤ X)
    (external : ∀ t ∈ Icc (0:ℝ) H, ∀ i,G.input t i ≤ U)
    (signal : ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      0 ≤ stepSignal cut inputJump t i ∧ stepSignal cut inputJump t i ≤ U+P.focus)
    (model : ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump t) i=
        stepSignal cut targetJump t i)
    (calendar : ∀ᵐ t ∂volume,t ∈ Icc (0:ℝ) H →
      (fun i ↦ G.input t i+P.focus*G.pulse t i)=stepSignal cut inputJump t)
    (nx : ∀ t ∈ Icc (0:ℝ) H, ∀ i,|G.driver t.toNNReal (.inr (.inl i))| ≤ bx)
    (nw : ∀ t ∈ Icc (0:ℝ) H, ∀ i j,|G.driver t.toNNReal (.inl (i,j))| ≤ bw)
    (close : P.gain*((1-P.β)*X*(U+P.focus+N*K*X)+P.β*X*(X+K))*H+bw < K) :
    ∀ i j,|mindRelation (G.state H) i j-firstOrderMatrix P cut inputJump targetJump i j H| ≤
      linkError P (U+P.focus) X K (jumpVariation cut targetJump H) bx bw H := by
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have cap := flat_active_cap P hsat G hd H U X 0 K bx bw hU hbx hbw hK
    (by simpa [start,mindActivity,max_eq_right (by linarith [P.activity.g_lt_one] :
      0 ≤ 1-P.activity.g)] using hX)
    (fun i ↦ by simpa [start,mindTrace] using hX0)
    (fun i j ↦ by simp [start,mindRelation]) external nx nw (by simpa only [zero_add] using close)
  have caps := fun t ht i ↦ ((cap t ht).1 i).1
  have rows := fun t ht i j ↦ ((cap t ht).2 i j).le
  have dis := pulsed_relaxation P G hd hres H start cut inputJump targetJump hc hbx hK
    (by linarith) model calendar caps rows nx
  have ref := reference_bounds P cut inputJump targetJump (X := X) (t := H) (by linarith)
    (fun t ht i ↦ (signal t ht i).1) model
  intro i j
  let rbar := expConv P.rate 0 (fun t ↦ stepSignal cut targetJump t j)
  let dose := fun t ↦ P.gain*rbar t*((1-P.β)*stepSignal cut inputJump t i+
    P.β*stepSignal cut targetJump t i)
  let C := (1-P.β)*(U+P.focus)+P.β*X
  let A := P.β*X
  let bill := fun t ↦ P.gain*(C*|mindTrace (G.state t) j ()-rbar t|+
    A*|mindActivity (G.state t) i-stepSignal cut targetJump t i|+loss P X*K)
  have eps : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have β := P.β_pos.le
  have ell := P.gain_pos.le
  have hC : 0 ≤ C := by dsimp [C]; positivity [P.focus_pos.le]
  have hA : 0 ≤ A := mul_nonneg β hX0
  have dri := physicalGlobal_drift_coordinate_integrable G (.inl (i,j)) le_rfl H.coe_nonneg
  have doi : IntervalIntegrable dose volume 0 H := firstOrder_integrable P cut inputJump
    targetJump i j H.coe_nonneg
  have ri : IntervalIntegrable (fun t ↦ |mindTrace (G.state t) j ()-rbar t|) volume 0 H :=
    (((by unfold mindTrace; fun_prop : Continuous fun t ↦ mindTrace (G.state t) j
      ()).intervalIntegrable 0 H).sub
      (expConv_integral (ν := P.rate) (x₀ := 0) H.coe_nonneg
        (stepSignal_integrable cut targetJump j 0 H)).1.continuousOn.intervalIntegrable).abs
  have xi : IntervalIntegrable (fun t ↦ |mindActivity (G.state t) i-stepSignal cut targetJump t
    i|) volume 0 H :=
    (((by unfold mindActivity; fun_prop : Continuous fun t ↦ mindActivity (G.state t)
      i).intervalIntegrable 0 H).sub
      (stepSignal_integrable cut targetJump i 0 H)).abs
  have bi : IntervalIntegrable bill volume 0 H :=
    (((ri.const_mul C).add (xi.const_mul A)).add intervalIntegrable_const).const_mul P.gain
  have point : ∀ᵐ t ∂volume,t ∈ Icc (0:ℝ) H →
      |assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j))-dose t| ≤ bill t
        := by
    filter_upwards [calendar] with t ht htH
    have hx (k) : |mindActivity (G.state t) k| ≤ X := by
      have hn : 0 ≤ mindActivity (G.state t) k := (G.realPath t).property.1 k
      rw [abs_of_nonneg hn]
      exact caps t htH k
    have hr : |mindTrace (G.state t) j ()| ≤ X := by
      have hn : 0 ≤ mindTrace (G.state t) j () := (G.realPath t).property.2 j ()
      rw [abs_of_nonneg hn]
      exact ((cap t htH).1 j).2
    have htarg : |stepSignal cut targetJump t i| ≤ X := by
      rw [abs_of_nonneg (ref t htH i).1.1]
      exact (ref t htH i).1.2
    have hu : |stepSignal cut inputJump t i| ≤ U+P.focus := by
      rw [abs_of_nonneg (signal t htH i).1]
      exact (signal t htH i).2
    have he : |drive P.focus (G.input t i) (G.pulse t i)
        (mindValue (G.state t) i)-stepSignal cut inputJump t i| ≤ 4*(0:ℝ) := by
      change |(fun j ↦ G.input t j+P.focus*G.pulse t j) i-stepSignal cut inputJump t i| ≤ _
      rw [ht htH]
      simp
    have alg := PageFamily.role_writer_error (N := N) (rbar := rbar t) β P.β_lt_one.le
      (by linarith [P.gain_pos] : 0 ≤ P.gain/2) hX0
      (by rw [abs_of_pos P.gain_pos]; linarith : |P.gain| ≤ 2*(P.gain/2))
      hr (hx i) htarg hu he (prediction_bound (G.state t) hx i (rows t htH i)) (rows t htH i j)
    rw [hd]
    change |((1-P.β)*PageFamily.presence P.saturated (mindTrace (G.state t) j)*
      (drive P.focus (G.input t i) (G.pulse t i) (mindValue (G.state t) i)-
        ∑ k,mindRelation (G.state t) i k*mindActivity (G.state t) k)+
      P.β*mindActivity (G.state t) i*(PageFamily.presence P.saturated
        (mindTrace (G.state t) j)-mindRelation (G.state t) i j))*P.gain-dose t| ≤ bill t
    simp only [PageFamily.presence,hsat,Bool.false_eq_true,ite_false]
    exact alg.trans_eq (by dsimp [dose,bill,C,A,loss]; ring)
  have intBound : (∫ t in (0:ℝ)..(H:ℝ),
      |assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j))-dose t|) ≤
      P.gain*((C+A)*activityError P X K (jumpVariation cut targetJump H) bx H+loss P X*K*H) := by
    have step := intervalIntegral.integral_mono_ae_restrict H.coe_nonneg (dri.sub doi).abs bi (by
      filter_upwards [ae_restrict_of_ae point,ae_restrict_mem measurableSet_Icc] with t ht hmem
      exact ht hmem)
    have val : (∫ t in (0:ℝ)..(H:ℝ),bill t) ≤
        P.gain*((C+A)*activityError P X K (jumpVariation cut targetJump H) bx H+loss P X*K*H) :=
          by
      dsimp only [bill]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((ri.const_mul C).add (xi.const_mul A))
          intervalIntegrable_const,
        intervalIntegral.integral_add (ri.const_mul C) (xi.const_mul A),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
      simp only [sub_zero,smul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ ell
      have r := mul_le_mul_of_nonneg_left (dis j).2 hC
      have x := mul_le_mul_of_nonneg_left (dis i).1 hA
      nlinarith only [r,x]
    exact step.trans val
  have eq := physicalGlobal_increment G (.inl (i,j)) rfl le_rfl H.coe_nonneg
  change mindRelation (G.state H) i j-mindRelation (G.state 0) i j=_ at eq
  simp only [start,mindRelation,Pi.zero_apply,Real.toNNReal_zero,Real.toNNReal_coe,
    G.driver_zero,sub_zero] at eq
  have diff : mindRelation (G.state H) i j-firstOrderMatrix P cut inputJump targetJump i j H=
      (∫ t in (0:ℝ)..(H:ℝ),assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl
        (i,j))-dose t)+
        G.driver H (.inl (i,j)) := by
    rw [intervalIntegral.integral_sub dri doi]
    change mindRelation (G.state H) i j-(∫ t in (0:ℝ)..(H:ℝ),dose t)=_
    dsimp only [mindRelation]
    linarith only [eq]
  rw [diff]
  have tri := abs_add_le (∫ t in (0:ℝ)..(H:ℝ),
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j))-dose t)
    (G.driver H (.inl (i,j)))
  have integral := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun t ↦
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j))-dose t) H.coe_nonneg
  have no := nw H ⟨H.coe_nonneg,le_rfl⟩ i j
  simp only [Real.toNNReal_coe] at no
  have out := tri.trans (add_le_add (integral.trans intBound) no)
  exact out.trans_eq (by dsimp [C,A,linkError]; ring)

end
end MindFormal.PageConsequences
