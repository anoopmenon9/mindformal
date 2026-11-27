import MindFormal.Chapters.Ch19.SilentExampleSymmetry
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.SilentExample
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- The fixed sender-equality subspace. -/
def senderSpace : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := {z | z 1 = z 2}
  zero_mem' := rfl
  add_mem' := fun hx hy ↦ congrArg₂ (fun a b : ℝ ↦ a + b) hx hy
  smul_mem' := fun c _ hz ↦ congrArg (fun a : ℝ ↦ c * a) hz

theorem senderSpace_proper : senderSpace ≠ ⊤ := by
  intro h
  have hz : WithLp.toLp 2 (![0,1,0] : Fin 3 → ℝ) ∈ senderSpace := by rw [h]; trivial
  change (1:ℝ) = 0 at hz
  norm_num at hz

theorem preparation_orthogonal (c : ℝ) (i : Fin 3) :
    WithLp.toLp 2 (preparation c i) ∈ senderSpaceᗮ := by
  rw [Submodule.mem_orthogonal']
  intro z hz
  change z 1 = z 2 at hz
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  fin_cases i <;> simp [preparation, Fin.sum_univ_succ, hz]

/-- The symmetric entering state gives the two senders identical activities,
traces, values and incoming rows; the prepared change leaves those entries alone. -/
theorem entering_senders (c : ℝ) :
    mindActivity (start c).val 1 = mindActivity (start c).val 2 ∧
    mindTrace (start c).val 1 = mindTrace (start c).val 2 ∧
    mindValue (start c).val 1 = mindValue (start c).val 2 ∧
    mindRelation (start c).val 1 = mindRelation (start c).val 2 ∧
    mindActivity (start c).val 0 = 1/4 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · funext b a; rfl
  · funext j; norm_num [start, ProjectedWriter.shift, mindRelation, preparation, data]
  · norm_num [start, ProjectedWriter.shift, mindActivity, data]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The act-responsive world returns the actual record equally at all
ports, in either preparation. In particular the sender inputs agree. -/
theorem own_inputs_equal (c : ℝ) (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (ω : Ω) (t : ℝ) (i j : Fin 3) :
    ((experiment c G hG).supportHistory ω).input t i =
      ((experiment c G hG).supportHistory ω).input t j := by
  classical
  let E := experiment c G hG
  let R := E.supportHistory ω
  have hr (s : ℝ) (h : FiniteActionHistory (Fin 3)) : R.read s h i = R.read s h j := by
    change (if E.own.data.toPhysicalNoiseData.Good ω then returnRead h else 0) i =
      (if E.own.data.toPhysicalNoiseData.Good ω then returnRead h else 0) j
    split_ifs <;> rfl
  exact hr _ _

/-- Both native clocks really fire: at every available integer release,
only the receiver is selected. This holds for either preparation on every draw. -/
theorem own_releases (c : ℝ) (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (ω : Ω) (H : ℝ) (clock : Bool) (m : ℕ) (hm : (m : ℝ) ≤ H) :
    ((((experiment c G hG).supportHistory ω).native H clock).search m).event =
      some ((m : ℝ), 0) :=
  releases _ rfl (by change mind.pause = _; norm_num [mind, RationalMind.toInstance, data]) H
    clock m hm

/-- Strict positive receiver dose at every positive time follows from its
positive entering activity, continuity, nonnegative activity and the admitted
gain floor. No positive-dose premise is imposed on the example. -/
theorem receiver_dose_pos (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (ω : Ω) {t : ℝ} (ht : 0 < t) :
    0 < ∫ s in (0:ℝ)..t, ProjectedHistory.loss ((experiment 0 G hG).supportHistory ω) 0 s := by
  let E := experiment 0 G hG
  let R := E.supportHistory ω
  have hc : Continuous (fun s ↦ R.x s 0) := by
    change Continuous (fun s ↦ R.state s (.inr (.inl 0)))
    exact (continuous_apply _).comp R.state.continuous
  have hx (s : ℝ) : 0 ≤ R.x s 0 := (R.realPath s).property.1 0
  have hstart : R.x 0 0 = 1/4 := by
    change mindActivity (R.state 0) 0 = _
    rw [physicalGlobal_state_zero]
    exact (entering_senders 0).2.2.2.2
  have hp : 0 < ∫ s in (0:ℝ)..t, R.x s 0 :=
    intervalIntegral.integral_pos ht hc.continuousOn (fun s _ ↦ hx s)
      ⟨0,⟨le_rfl,ht.le⟩,by rw [hstart]; norm_num⟩
  have hle : (1/2:ℝ) * (∫ s in (0:ℝ)..t, R.x s 0) ≤
      ∫ s in (0:ℝ)..t, ProjectedHistory.loss R 0 s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht.le
      ((hc.const_mul (1/2)).intervalIntegrable 0 t) (ProjectedHistory.loss_integrable R 0 ht.le)
    intro s _
    have hg := ProjectedHistory.own_gain_floor E ω s
    have hfloor : E.mind.gain 0 = 1 := by
      norm_num [E,experiment,mind,RationalMind.toInstance,data,Fin.sum_univ_succ]
    rw [hfloor] at hg
    have hβ : R.data.β = 1/2 := by
      change mind.β = 1/2
      norm_num [mind,RationalMind.toInstance,data]
    unfold ProjectedHistory.loss
    rw [hβ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) (hx s)]
  exact (mul_pos (by norm_num : (0:ℝ) < 1/2) hp).trans_le hle

/-- An actual admitted mind and two preparations on its own noise. The
proper sender-equality subspace is derived by exchange and coupled uniqueness.
All other coordinates, inputs, focus pulses, regulators and both complete native
records agree, while the receiver's sender contrast is exactly 2c exp(-dose).
Its absolute size is strictly below its initial size at every positive time.
The contrast is prepared; no acquired-contrast claim is made. -/
theorem prepared_silent_loss (c : ℝ) (hc : c ≠ 0)
    (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,
      (∀ t, 0 ≤ t →
        WithLp.toLp 2 (((experiment 0 G hG).supportHistory ω).x t) ∈ senderSpace ∧
        WithLp.toLp 2 (((experiment 0 G hG).supportHistory ω).p t) ∈ senderSpace) ∧
      (∀ H : ℝ≥0, SilentTwin.Agreement ((experiment 0 G hG).supportHistory ω)
        ((experiment c G hG).supportHistory ω) H (preparation c)) ∧
      ∀ t, 0 ≤ t →
        let R := (experiment 0 G hG).supportHistory ω
        let R' := (experiment c G hG).supportHistory ω
        let contrast := mindRelation (R'.state t) 0 1 - mindRelation (R'.state t) 0 2
        contrast = 2*c*Real.exp (-∫ s in (0:ℝ)..t, ProjectedHistory.loss R 0 s) ∧
        (0 < t → |contrast| < |2*c|) := by
  have hs (ω : Ω) : ((experiment c G hG).start.state ω).val =
      ProjectedWriter.shift ((experiment 0 G hG).start.state ω).val (preparation c) := by
    funext k
    rcases k with ⟨i,j⟩ | (i | (iba | il)) <;>
      simp [experiment,start,ProjectedWriter.shift,preparation]
  have ha := SilentTwin.silent_twin_own_constant (experiment 0 G hG) (experiment c G hG)
    constant rfl rfl rfl rfl (fun _ ↦ preparation c) hs senderSpace
    (fun _ i ↦ preparation_orthogonal c i)
  filter_upwards [own_symmetry G hG,ha] with ω hsym hagree
  have hS (t : ℝ) (ht : 0 ≤ t) :
      WithLp.toLp 2 (((experiment 0 G hG).supportHistory ω).x t) ∈ senderSpace ∧
      WithLp.toLp 2 (((experiment 0 G hG).supportHistory ω).p t) ∈ senderSpace :=
    (hsym t ht).2
  have hA (H : ℝ≥0) := hagree H (fun t ht ↦ (hS t ht.1).1)
  refine ⟨hS,hA,?_⟩
  intro t ht
  dsimp only
  let R := (experiment 0 G hG).supportHistory ω
  let R' := (experiment c G hG).supportHistory ω
  have hW := congrArg (fun s ↦ mindRelation s 0 1) (hsym t ht).1
  have he0 : mindRelation (R.state t) 0 1 = mindRelation (R.state t) 0 2 := by
    simpa [ContentPermutation.relation,exchange,Equiv.swap_apply_def] using hW.symm
  have h1 := (hA ⟨t,ht⟩).row ⟨ht,le_rfl⟩ 0 1
  have h2 := (hA ⟨t,ht⟩).row ⟨ht,le_rfl⟩ 0 2
  simp only [preparation,ite_true,show (2:Fin 3) ≠ 1 by decide,ite_false] at h1 h2
  have he : mindRelation (R'.state t) 0 1 - mindRelation (R'.state t) 0 2 =
      2*c*Real.exp (-∫ s in (0:ℝ)..t, ProjectedHistory.loss R 0 s) := by
    change _ = 2*c*Real.exp (-∫ s in (0:ℝ)..t, R.gain s * (R.data.β * R.x s 0))
    dsimp only [R,R'] at *
    linarith
  refine ⟨he,?_⟩
  intro ht'
  rw [he,abs_mul,abs_of_pos (Real.exp_pos _)]
  have hex : Real.exp (-∫ s in (0:ℝ)..t, ProjectedHistory.loss R 0 s) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (receiver_dose_pos G hG ω ht'))
  exact (mul_lt_mul_of_pos_left hex (abs_pos.mpr (mul_ne_zero (by norm_num) hc))).trans_eq
    (mul_one _)

/-- The retained fraction cannot increase between any two nonnegative times;
this is derived from the admitted loss sign and integral monotonicity. -/
theorem receiver_retention_antitone (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (ω : Ω) :
    AntitoneOn (doseRetention
      (ProjectedHistory.loss ((experiment 0 G hG).supportHistory ω) 0)) (Ici 0) := by
  intro a ha b _ hab
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact intervalIntegral.integral_mono_interval le_rfl ha hab
    (Filter.Eventually.of_forall fun s ↦
      ProjectedHistory.own_loss_nonneg (experiment 0 G hG) ω 0 s)
    (ProjectedHistory.loss_integrable _ 0 (ha.trans hab))

/-- On the actual prepared run the absolute sender-link contrast is
nonincreasing throughout use. Together with prepared_silent_loss, its
positive entering activity gives strict loss from the initial size at
every positive time. -/
theorem prepared_contrast_antitone (c : ℝ) (hc : c ≠ 0)
    (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, AntitoneOn (fun t ↦
      |mindRelation (((experiment c G hG).supportHistory ω).state t) 0 1 -
        mindRelation (((experiment c G hG).supportHistory ω).state t) 0 2|) (Ici 0) := by
  filter_upwards [prepared_silent_loss c hc G hG] with ω h a ha b hb hab
  dsimp only
  rw [(h.2.2 a ha).1, (h.2.2 b hb).1]
  simpa only [doseRetention, abs_mul, abs_of_pos (Real.exp_pos _)] using
    mul_le_mul_of_nonneg_left (receiver_retention_antitone G hG ω ha hb hab) (abs_nonneg (2*c))

end
end MindFormal.SilentExample
