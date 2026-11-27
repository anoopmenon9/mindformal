import MindFormal.Example.A617Settling.ResidualGainDensity
import MindFormal.Example.A617Settling.ResidualForecast
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Actual surprise-gain variation from every finite full preparation.
Countably many endpoint null-level statements and the continuous forecast
coefficient rule out constancy on every initial positive interval. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def nativeGain (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (t : ℝ≥0) (ω : Ω) : ℝ :=
  gainAt ε ((native ε hε G complete s a ω).input t)
    ((native ε hε G complete s a ω).state t)

theorem forecast_continuous (R : Evolution 1 2 Unit Unit) :
    Continuous (fun t : ℝ ↦ presenceRate (R.state t) - presence (R.state t)) := by
  exact (presenceRate_continuous.sub presence_continuous).comp R.realPath.continuous

theorem native_gain_avoids_bar (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) (bar : ℝ) :
    ∀ᵐ ω ∂G.μ, ∀ δ : ℝ≥0, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ t < δ ∧
      nativeGain ε hε G complete s a t ω ≠ bar := by
  have hq (q : ℚ) : ∀ᵐ ω ∂G.μ, 0 < (q : ℝ) →
      presenceRate ((native ε hε G complete s a ω).state (q : ℝ).toNNReal) -
        presence ((native ε hε G complete s a ω).state (q : ℝ).toNNReal) ≠ 0 →
      nativeGain ε hε G complete s a (q : ℝ).toNNReal ω ≠ bar := by
    by_cases hq : 0 < (q : ℝ)
    · exact (native_gain_ne ε hε G complete s a (q : ℝ).toNNReal
        (ne_of_gt (Real.toNNReal_pos.mpr hq)) bar).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hq h).elim
  filter_upwards [ae_all_iff.mpr hq,native_forecast_nonzero ε hε G complete s a]
    with ω hω hf δ hδ
  let R := native ε hε G complete s a ω
  let f := fun t : ℝ ↦ presenceRate (R.state t) - presence (R.state t)
  have hopen : IsOpen (Ioo (0 : ℝ) δ ∩ {t | f t ≠ 0}) :=
    isOpen_Ioo.inter ((isClosed_eq (forecast_continuous R) continuous_const).isOpen_compl)
  obtain ⟨t,ht0,htδ,hft⟩ := hf δ hδ
  have hnonempty : (Ioo (0 : ℝ) δ ∩ {t | f t ≠ 0}).Nonempty :=
    ⟨t,⟨ht0,htδ⟩,hft⟩
  obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open hopen hnonempty
  have hqp : 0 < (q : ℝ) := hq.1.1
  have hqf : presenceRate (R.state (q : ℝ).toNNReal) -
      presence (R.state (q : ℝ).toNNReal) ≠ 0 := by
    have hh : presenceRate (R.state (q : ℝ)) - presence (R.state (q : ℝ)) ≠ 0 := hq.2
    simpa only [Real.coe_toNNReal (q : ℝ) hqp.le] using hh
  refine ⟨(q : ℝ).toNNReal,Real.toNNReal_pos.mpr hqp,?_,hω q hqp hqf⟩
  exact (Real.toNNReal_lt_iff_lt_coe hqp.le).mpr hq.1.2

theorem native_gain_varies (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) :
    ∀ᵐ ω ∂G.μ, ∀ δ : ℝ≥0, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ t < δ ∧
      nativeGain ε hε G complete s a t ω ≠ nativeGain ε hε G complete s a 0 ω := by
  let bar := fun bits : A → Bool ↦ gainPair (A595Continuing.received bits a)
    (presenceRate (s.1 a).1.val - presence (s.1 a).1.val)
    (value (s.1 a).1.val 0) (value (s.1 a).1.val 1)
  filter_upwards [ae_all_iff.mpr fun bits : A → Bool ↦
    native_gain_avoids_bar ε hε G complete s a (bar bits)] with ω hω δ hδ
  obtain ⟨bits,hbits⟩ := native_input_range ε hε G complete s a 0 ω
  change (native ε hε G complete s a ω).input (0 : ℝ) 0 =
    A595Continuing.received bits a at hbits
  have hzero : nativeGain ε hε G complete s a 0 ω = bar bits := by
    unfold nativeGain
    change gainAt ε ((native ε hε G complete s a ω).input 0)
      ((native ε hε G complete s a ω).realPath 0).val = _
    rw [gainAt_pair ε _ ((native ε hε G complete s a ω).realPath 0)]
    change gainPair ((native ε hε G complete s a ω).input 0 0)
      (presenceRate ((native ε hε G complete s a ω).state 0) -
        presence ((native ε hε G complete s a ω).state 0))
      (value ((native ε hε G complete s a ω).state 0) 0)
      (value ((native ε hε G complete s a ω).state 0) 1) = _
    rw [native_state_zero,hbits]
  rw [hzero]
  exact hω bits δ hδ

end
end MindFormal.A617Settling.Residual
