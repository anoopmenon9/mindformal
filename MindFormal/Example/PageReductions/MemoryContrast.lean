import MindFormal.Example.PageReductions.MemoryWorld
import MindFormal.Example.PageReductions.ScalarContrast
set_option linter.style.header false

/-! Exact retained contrast on the original coupled physical run. -/
namespace MindFormal.PageReductions.Memory
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The source's value difference. -/
def contrast (z : MindState (Fin 1) 2 Unit Unit) : ℝ :=
  mindValue z 0 0 () - mindValue z 0 1 ()

/-- The actual presence rate, computed from the canonical physical derivative. -/
theorem presence_rate (s : ℝ) (hs : 0 < s)
    (z : MindState (Fin 1) 2 Unit Unit) (hz : PhysicalMindState z) :
    assembledPresenceRate (canonicalPresenceData (mind s hs).drift) z 0 =
      (mindActivity z 0 - mindTrace z 0 ()) / (1 + mindTrace z 0 ()) ^ 2 := by
  change (∑ l : Unit, canonicalPresenceGradient (PageFamily.presence true)
    (mindTrace z 0) l * 1 * (mindActivity z 0 - mindTrace z 0 l)) = _
  simp only [Fintype.sum_unique, canonicalPresenceGradient]
  rw [PageFamily.presence_fderiv true (mindTrace z 0) (hz.2 0)]
  simp
  ring

/-- Equal rates, responses and delivered primary reward cancel all external
forcing in the contrast. No activity, trace, focus, gain or input is frozen. -/
theorem drift_contrast (s : ℝ) (hs : 0 < s) (u q : Fin 1 → ℝ)
    (z : MindState (Fin 1) 2 Unit Unit) :
    contrast (assembledDrift (canonicalPresenceData (mind s hs).drift) u q z) =
      PageFamily.presence true (mindTrace z 0) *
        (assembledPresenceRate (canonicalPresenceData (mind s hs).drift) z 0 -
          PageFamily.presence true (mindTrace z 0)) * contrast z := by
  change _ * 1 * (u 0 + ∑ j : Fin 1, (_ - _ / 1) * mindValue z j 0 ()) -
    _ * 1 * (u 0 + ∑ j : Fin 1, (_ - _ / 1) * mindValue z j 1 ()) = _
  simp only [Fin.sum_univ_one, div_one, mul_one]
  unfold contrast
  change PageFamily.presence true (mindTrace z 0) *
      (u 0 + (_ - PageFamily.presence true (mindTrace z 0)) * mindValue z 0 0 ()) -
    PageFamily.presence true (mindTrace z 0) *
      (u 0 + (_ - PageFamily.presence true (mindTrace z 0)) * mindValue z 0 1 ()) = _
  ring

/-- A path lemma over the existing PhysicalGlobalData. Its two hypotheses
are discharged from primitive equality and shared own noise below. -/
theorem path_contrast (s : ℝ) (hs : 0 < s) (G : PhysicalGlobalData 1 2 Unit Unit)
    (hdata : G.data = canonicalPresenceData (mind s hs).drift) {H : ℝ}
    (hH : 0 ≤ H)
    (hnoise : ∀ t ∈ Icc 0 H,
      G.driver t.toNNReal (.inr (.inr (.inl (0, 0, ())))) =
      G.driver t.toNNReal (.inr (.inr (.inl (0, 1, ()))))) :
    contrast (G.state H) = contrast (G.state 0) *
      Real.exp ((PageFamily.presence true (mindTrace (G.state H) 0) ^ 2 -
        PageFamily.presence true (mindTrace (G.state 0) 0) ^ 2) / 2 -
        ∫ t in (0 : ℝ)..H, PageFamily.presence true (mindTrace (G.state t) 0) ^ 2) := by
  let C := fun t ↦ PageFamily.presence true (mindTrace (G.state t) 0)
  let D := fun t ↦ (mindActivity (G.state t) 0 - mindTrace (G.state t) 0 ()) /
    (1 + mindTrace (G.state t) 0 ()) ^ 2
  let w := fun t ↦ contrast (G.state t)
  have hr : Continuous (fun t ↦ mindTrace (G.state t) 0 ()) := by
    unfold mindTrace
    fun_prop
  have hx : Continuous (fun t ↦ mindActivity (G.state t) 0) := by
    unfold mindActivity
    fun_prop
  have hn (t : ℝ) : 1 + mindTrace (G.state t) 0 () ≠ 0 := by
    have h := (G.realPath t).property.2 0 ()
    change 0 ≤ mindTrace (G.state t) 0 () at h
    linarith
  have hC : Continuous C := hr.div (continuous_const.add hr) hn
  have hD : Continuous D := (hx.sub hr).div ((continuous_const.add hr).pow 2)
    (fun t ↦ pow_ne_zero _ (hn t))
  have hw : Continuous w := by unfold w contrast mindValue; fun_prop
  have hd : ∀ t ∈ Ici 0, HasDerivWithinAt C (D t) (Ici 0) t := by
    intro t ht
    have hc : ∀ r : Unit → ℝ, 0 ≤ r → HasFDerivWithinAt G.data.presence
        (presenceDifferential G.data r) {r | 0 ≤ r} r := by
      rw [hdata]
      exact canonicalPresence_hasFDeriv _ (admission s hs).presence_differentiable
    have he := physicalGlobal_presence_derivative G hc t ht 0
    rw [hdata, presence_rate s hs (G.state t) (G.realPath t).property] at he
    exact he
  have he : ∀ t ∈ Icc 0 H, w t = w 0 +
      ∫ u in (0 : ℝ)..t, (C u * (D u - C u)) * w u := by
    intro t ht
    have h0 := physicalGlobal_coordinate_equation G t ht.1 (.inr (.inr (.inl (0, 0, ()))))
    have h1 := physicalGlobal_coordinate_equation G t ht.1 (.inr (.inr (.inl (0, 1, ()))))
    have hint := intervalIntegral.integral_sub
      (physicalGlobal_drift_coordinate_integrable G (.inr (.inr (.inl (0, 0, ())))) le_rfl ht.1)
      (physicalGlobal_drift_coordinate_integrable G (.inr (.inr (.inl (0, 1, ())))) le_rfl ht.1)
    have hf : (fun u ↦ (C u * (D u - C u)) * w u) = fun u ↦
        contrast (assembledDrift G.data (G.input u) (G.pulse u) (G.state u)) := by
      funext u
      rw [hdata, drift_contrast, presence_rate s hs (G.state u) (G.realPath u).property]
    rw [hf]
    change w t = w 0 + ∫ u in (0 : ℝ)..t,
      assembledDrift G.data (G.input u) (G.pulse u) (G.state u) (.inr (.inr (.inl (0, 0, ())))) -
      assembledDrift G.data (G.input u) (G.pulse u) (G.state u) (.inr (.inr (.inl (0, 1, ()))))
    rw [hint]
    dsimp [w, contrast, mindValue]
    rw [hnoise t ht] at h0
    simp only [add_zero] at h0 h1
    linarith
  have hh := contrast_integral_solution hH hw (hC.mul (hD.sub hC)) he
  simp only [Pi.mul_apply, Pi.sub_apply] at hh
  rw [contrast_exponent hH hC hD hd] at hh
  exact hh

variable {Ω : Type*} [MeasurableSpace Ω]

/-- One fixed primitive memory/world/start family retains the bit on EVERY
finite horizon. The only probability assumptions are the original completed
Brownian ground; every source-to-contrast step is derived. -/
theorem retained_bit (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (bit : Bool) :
    ∀ᵐ ω ∂G.μ, ∀ t ∈ Icc (0 : ℝ) H,
      (0 < contrast (((experiment s hs G hG H bit).supportHistory ω).state t)) ↔ bit = true := by
  filter_upwards [shared_value_driver s hs G hG H bit] with ω hn t ht
  let R := (experiment s hs G hG H bit).supportHistory ω
  have he := path_contrast s hs R rfl ht.1 (fun u hu ↦
    hn u.toNNReal (by simpa using (Real.toNNReal_le_toNNReal (hu.2.trans ht.2))))
  have hstart : contrast (R.state 0) = if bit then 1 else -1 := by
    rw [physicalGlobal_state_zero]
    change contrast (start bit).val = _
    cases bit <;> norm_num [start, contrast, mindValue]
  rw [he, hstart]
  cases bit <;> simp [Real.exp_pos, le_of_lt (Real.exp_pos _)]

end
end MindFormal.PageReductions.Memory
