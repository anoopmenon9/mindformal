import MindFormal.Example.PageReductions.PreparedBitPaths
set_option linter.style.header false

/-! PAGE1 A6: both complete value equations, their cancelling common noise,
and the exact pair of retained contrasts on every finite horizon. -/
namespace MindFormal.PageReductions.NativeBit
noncomputable section
open Set MeasureTheory
open scoped NNReal

def valueContrast (z : MindState (Fin 2) 2 Unit Unit) (i : Fin 2) : ℝ :=
  mindValue z i 0 () - mindValue z i 1 ()

def commonRate (z : MindState (Fin 2) 2 Unit Unit) : ℝ :=
  (mindActivity z 0 - mindTrace z 0 ()) / (1 + mindTrace z 0 ())^2

theorem prepared_presence_rate (z : MindState (Fin 2) 2 Unit Unit)
    (hz : PhysicalMindState z) (i : Fin 2) :
    assembledPresenceRate (canonicalPresenceData (mind preparedParameters).drift) z i =
      (mindActivity z i - mindTrace z i ()) / (1 + mindTrace z i ())^2 := by
  change (∑ l : Unit, canonicalPresenceGradient (PageFamily.presence true)
    (mindTrace z i) l * 1 * (mindActivity z i - mindTrace z i l)) = _
  simp only [Fintype.sum_unique, canonicalPresenceGradient]
  rw [PageFamily.presence_fderiv true (mindTrace z i) (hz.2 i)]
  simp
  ring

/-- Subtract III before using symmetry; delivery and innovations cancel,
but both complete residual sums and both value writers are retained. -/
theorem prepared_drift_contrast (u q : Fin 2 → ℝ)
    (z : MindState (Fin 2) 2 Unit Unit) (hz : PhysicalMindState z)
    (hx : mindActivity z 0 = mindActivity z 1)
    (hr : mindTrace z 0 () = mindTrace z 1 ()) (i : Fin 2) :
    valueContrast (assembledDrift
      (canonicalPresenceData (mind preparedParameters).drift) u q z) i =
      PageFamily.presence true (mindTrace z 0) *
        (commonRate z - PageFamily.presence true (mindTrace z 0)) *
          (valueContrast z 0 + valueContrast z 1) := by
  have htr : mindTrace z 1 = mindTrace z 0 := by funext l; cases l; exact hr.symm
  have hp (j : Fin 2) :
      PageFamily.presence true (mindTrace z j) = PageFamily.presence true (mindTrace z 0) := by
    fin_cases j
    · rfl
    · change PageFamily.presence true (mindTrace z 1) = _
      rw [htr]
  have hd (j : Fin 2) :
      assembledPresenceRate (canonicalPresenceData (mind preparedParameters).drift) z j =
        commonRate z := by
    rw [prepared_presence_rate z hz]
    fin_cases j
    · rfl
    · change (mindActivity z 1 - mindTrace z 1 ()) / (1 + mindTrace z 1 ())^2 = _
      rw [← hx, ← hr]; rfl
  change _ * 1 * (sumPair u 0 + ∑ j : Fin 2, (_ - _ / 1) * mindValue z j 0 ()) -
    _ * 1 * (sumPair u 1 + ∑ j : Fin 2, (_ - _ / 1) * mindValue z j 1 ()) = _
  simp only [div_one, mul_one, Fin.sum_univ_two]
  change PageFamily.presence true (mindTrace z i) *
    (sumPair u 0 + ((_ - PageFamily.presence true (mindTrace z 0)) * mindValue z 0 0 () +
      (_ - PageFamily.presence true (mindTrace z 1)) * mindValue z 1 0 ())) -
    PageFamily.presence true (mindTrace z i) *
    (sumPair u 1 + ((_ - PageFamily.presence true (mindTrace z 0)) * mindValue z 0 1 () +
      (_ - PageFamily.presence true (mindTrace z 1)) * mindValue z 1 1 ())) = _
  rw [hp i, hp 1, hd 0, hd 1]
  dsimp [valueContrast, sumPair]
  ring

/-- The exact path consequence of the primitive shared covariance. The
activity and trace equalities used here are discharged on the own run below. -/
theorem prepared_path_contrasts (R : PhysicalGlobalData 2 2 Unit Unit)
    (hdata : R.data = canonicalPresenceData (mind preparedParameters).drift)
    {H : ℝ}
    (hx : ∀ t ∈ Icc 0 H, mindActivity (R.state t) 0 = mindActivity (R.state t) 1)
    (hr : ∀ t ∈ Icc 0 H, mindTrace (R.state t) 0 () = mindTrace (R.state t) 1 ())
    (hn : ∀ t ∈ Icc 0 H, ∀ i : Fin 2,
      R.driver t.toNNReal (.inr (.inr (.inl (i, 0, ())))) =
        R.driver t.toNNReal (.inr (.inr (.inl (i, 1, ())))))
    (hzero : valueContrast (R.state 0) 0 + valueContrast (R.state 0) 1 = 0) :
    ∀ t ∈ Icc 0 H, ∀ i, valueContrast (R.state t) i = valueContrast (R.state 0) i := by
  let C := fun t ↦ PageFamily.presence true (mindTrace (R.state t) 0)
  let D := fun t ↦ commonRate (R.state t)
  let a := fun t ↦ C t * (D t - C t)
  let w := fun i t ↦ valueContrast (R.state t) i
  have hc : Continuous C := (PageFamily.presence_lipschitz true).continuousOn.comp_continuous
    (by unfold mindTrace; fun_prop) (fun t ↦ (R.realPath t).property.2 0)
  have hd : Continuous D := by
    unfold D commonRate mindActivity mindTrace
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro t
    apply pow_ne_zero
    have hh := (R.realPath t).property.2 0 ()
    change 0 ≤ R.state t (.inr (.inr (.inr (0, ())))) at hh
    linarith
  have ha : Continuous a := hc.mul (hd.sub hc)
  have hw (i : Fin 2) : Continuous (w i) := by unfold w valueContrast mindValue; fun_prop
  have he (t : ℝ) (ht : t ∈ Icc 0 H) (i : Fin 2) :
      w i t = w i 0 + ∫ s in (0 : ℝ)..t, a s * (w 0 s + w 1 s) := by
    have h₀ := physicalGlobal_coordinate_equation R t ht.1 (.inr (.inr (.inl (i, 0, ()))))
    have h₁ := physicalGlobal_coordinate_equation R t ht.1 (.inr (.inr (.inl (i, 1, ()))))
    have hi₀ := physicalGlobal_drift_coordinate_integrable R
      (.inr (.inr (.inl (i, 0, ())))) le_rfl ht.1
    have hi₁ := physicalGlobal_drift_coordinate_integrable R
      (.inr (.inr (.inl (i, 1, ())))) le_rfl ht.1
    have heq : (∫ s in (0 : ℝ)..t, a s * (w 0 s + w 1 s)) =
        ∫ s in (0 : ℝ)..t, valueContrast
          (assembledDrift R.data (R.input s) (R.pulse s) (R.state s)) i := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      dsimp only
      rw [hdata, prepared_drift_contrast (R.input s) (R.pulse s) (R.state s) (R.realPath s).property
        (hx s ⟨hs.1, hs.2.trans ht.2⟩) (hr s ⟨hs.1, hs.2.trans ht.2⟩)]
    rw [heq]
    unfold valueContrast mindValue
    rw [intervalIntegral.integral_sub hi₀ hi₁]
    rw [hn t ht i] at h₀
    simp only [add_zero] at h₀ h₁
    dsimp only [w, valueContrast, mindValue]
    linarith
  have hs (t : ℝ) (ht : t ∈ Icc 0 H) : w 0 t + w 1 t = 0 := by
    have hh := contrast_integral_solution ht.1 ((hw 0).add (hw 1))
      (continuous_const.mul ha) (a := fun s ↦ 2 * a s) (by
        intro u hu
        have h₀ := he u ⟨hu.1, hu.2.trans ht.2⟩ 0
        have h₁ := he u ⟨hu.1, hu.2.trans ht.2⟩ 1
        change w 0 u + w 1 u = w 0 0 + w 1 0 + ∫ s in (0 : ℝ)..u, 2 * a s * (w 0 s + w 1 s)
        rw [show (fun s ↦ 2 * a s * (w 0 s + w 1 s)) =
          fun s ↦ 2 * (a s * (w 0 s + w 1 s)) by funext s; ring,
          intervalIntegral.integral_const_mul]
        linarith)
    dsimp only [Pi.add_apply] at hh
    rw [show w 0 0 + w 1 0 = 0 from hzero, zero_mul] at hh
    exact hh
  intro t ht i
  change w i t = w i 0
  rw [he t ht i]
  have hi : (∫ s in (0 : ℝ)..t, a s * (w 0 s + w 1 s)) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [] with u hu
    rw [uIoc_of_le ht.1] at hu
    rw [hs u ⟨hu.1.le, hu.2.trans ht.2⟩, mul_zero]
  rw [hi, add_zero]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A6 holds on every finite original own run, with every coordinate noise
strictly positive and with native attention left active. -/
theorem prepared_contrasts (G : EquationGround Ω (Coord 2))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (bit : Bool) :
    ∀ᵐ ω ∂G.μ, ∀ t ∈ Icc (0 : ℝ) H, ∀ i : Fin 2,
      valueContrast (((preparedExperiment G hG H bit).supportHistory ω).state t) i =
        (if i = 0 then 1 else -1) * (if bit then 1 else -1) := by
  filter_upwards [prepared_shared_drivers G hG H bit,
    prepared_equal_activity_trace G hG H bit] with ω hn he
  let R := (preparedExperiment G hG H bit).supportHistory ω
  have hh := prepared_path_contrasts R rfl
    (fun t ht ↦ (he t ht).1) (fun t ht ↦ (he t ht).2)
    (fun t ht ↦ (hn t.toNNReal (by simpa using Real.toNNReal_le_toNNReal ht.2)).2)
    (by
      rw [physicalGlobal_state_zero]
      change valueContrast (preparedStart bit).val 0 + valueContrast (preparedStart bit).val 1 = 0
      cases bit <;> norm_num [valueContrast, preparedStart, mindValue])
  intro t ht i
  rw [hh t ht i, physicalGlobal_state_zero]
  change valueContrast (preparedStart bit).val i = _
  cases bit <;> fin_cases i <;> norm_num [preparedStart, valueContrast, mindValue]

end
end MindFormal.PageReductions.NativeBit
