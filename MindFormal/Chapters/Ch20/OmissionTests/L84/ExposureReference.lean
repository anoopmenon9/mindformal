import MindFormal.Chapters.Ch20.OmissionTests.L84.ExposureDynamics

set_option linter.style.header false

/-! A complete exposure reference constructed from its primitive input
and the proved moving rows. Its prescribed zero focus is a comparison;
native focus discrepancies still have to be paid by an actual-run event. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def exposureReference (d : MindDriftData (Fin 6) 1 Unit Unit) (H : ℝ≥0)
    (m a σ g residue w0 W0 v : ℝ)
    (hm : 0 < m) (hβ : 0 < d.β) (hβ1 : d.β < 1)
    (ha : 0 < a) (hσ : 0 < σ) (hg : 0 ≤ g) (hw0 : 0 ≤ w0)
    (hmass : a + g < 1) (hstrong : 1 ≤ a + 2 * g)
    (hσd : d.activity.σ = σ) (hgd : d.activity.g = g)
    (htransform : ∀ z, d.transform.ψ z = max z 0)
    (hdrive : ∀ u, d.drive u 0 0 = u)
    (hresidue : ∀ r, d.residue r = residue * r ())
    (hpresence : ∀ r, d.presence r = r ())
    (hgain : ∀ z, d.gain z = m)
    (hreward : ∀ u : Fin 6 → ℝ, u 5 = 0 → d.reward u = 0)
    (hresponse : d.response 0 = 0)
    (hbudget : ∀ t ∈ Icc (0 : ℝ) H,
      exposureSelf (selfRate m d.β a) (exposureRate m d.β a)
          (selfConstant m d.β a (exposureScale g a) σ residue)
          (selfCoupling m d.β a (exposureScale g a)) w0 W0 t * a + residue * a ≤
        exposureScale g a * (σ + exposureLink (exposureRate m d.β a) w0 t * a)) :
    LearningReference d H := by
  let X := exposurePath m d.β g a σ residue w0 W0 v
  let w := exposureLink (exposureRate m d.β a) w0
  let W := exposureSelf (selfRate m d.β a) (exposureRate m d.β a)
    (selfConstant m d.β a (exposureScale g a) σ residue)
    (selfCoupling m d.β a (exposureScale g a)) w0 W0
  let u : ℝ → Fin 6 → ℝ := fun t ↦ exposureInput g a σ residue (w t) (W t)
  let V : ℝ → MindState (Fin 6) 1 Unit Unit :=
    fun t ↦ exposureVelocity m d.β g a σ residue (w t) (W t)
  have hd (t : ℝ) : HasDerivAt X (V t) t :=
    exposurePath_derivative hm hβ hβ1 ha t
  have hc : Continuous X := continuous_iff_continuousAt.mpr (fun t ↦ (hd t).continuousAt)
  have hv : Continuous V := by
    apply continuous_pi
    intro j
    rcases j with ij | j
    · dsimp only [V, exposureVelocity, Sum.elim_inl]
      split_ifs <;> first | exact continuous_const |
        (dsimp [w, W, exposureLink, exposureSelf, twoRateKernel]; fun_prop)
    · exact continuous_const
  have hu : Continuous u := by
    apply continuous_pi
    intro i
    dsimp only [u, exposureInput]
    split_ifs <;> first | exact continuous_const |
      (dsimp [w, W, exposureLink, exposureSelf, twoRateKernel]; fun_prop)
  let path : C(HorizonTime (H : ℝ), MindState (Fin 6) 1 Unit Unit) :=
    ⟨fun t ↦ X t, hc.comp continuous_subtype_val⟩
  let start : PhysicalState 6 1 Unit Unit :=
    ⟨X 0, exposureState_physical ha.le _ _ _⟩
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
      learningForcing d H.coe_nonneg u (fun _ ↦ 0) path t = V t := by
    unfold learningForcing
    rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem _ _ ht]
    change assembledDrift d (u t) 0 (exposureState a (w t) (W t) v) = V t
    apply exposure_assembledDrift d hσd hgd htransform (fun i ↦ hdrive _)
      (fun i ↦ by rw [hresidue]; split_ifs <;> simp_all)
      hpresence hgain (hreward _ (by norm_num [u, exposureInput])) hresponse
      hg ha.le hσ (mul_nonneg hw0 (Real.exp_pos _).le) hmass hstrong
  have hi : IntervalIntegrable (learningForcing d H.coe_nonneg u (fun _ ↦ 0) path)
      volume 0 H := by
    apply (hv.intervalIntegrable 0 (H : ℝ)).congr
    intro t ht
    rw [uIoc_of_le H.coe_nonneg] at ht
    exact (hf t ⟨ht.1.le, ht.2⟩).symm
  have hfree : forcingInput H.coe_nonneg _ hi start.val 0 = path := by
    ext t j
    have he : (∫ s in (0 : ℝ)..t, learningForcing d H.coe_nonneg u (fun _ ↦ 0) path s) =
        ∫ s in (0 : ℝ)..t, V s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      exact hf s ⟨hs.1, hs.2.trans t.property.2⟩
    have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s (_ : s ∈ uIcc (0 : ℝ) t) ↦ hd s) (hv.intervalIntegrable 0 t)
    change (X 0 + (∫ s in (0 : ℝ)..t,
      learningForcing d H.coe_nonneg u (fun _ ↦ 0) path s) + 0) j = X t j
    rw [he, ht]
    simp
  have hreflect : productReflection mindFloor path = path := by
    ext t j
    rcases j with ij | (i | (iba | il))
    · rfl
    · have hz : floorRegulator (pathCoordinate path (.inr (.inl i))) t = 0 := by
        apply le_antisymm
        · apply floorRegulator_le _ _ le_rfl
          intro s _
          exact neg_nonpos.mpr ((exposureState_physical ha.le (w s) (W s) v).1 i)
        · exact (floorReflection_nonnegative _ _).1
      change (if i = 2 then a else 0) +
        floorRegulator (pathCoordinate path (.inr (.inl i))) t = _
      rw [hz, add_zero]
      rfl
    · rfl
    · rfl
  exact {
    start := start
    input := u
    mode := fun _ ↦ 0
    input_measurable := hu.measurable
    mode_measurable := measurable_const
    input_nonnegative := fun t ht ↦ exposureInput_nonneg (hbudget t ht)
    mode_binary := fun _ _ _ ↦ by simp
    path := path
    physical := fun t ↦ exposureState_physical ha.le _ _ _
    integrable := hi
    equation := by rw [reflectedForcing, hfree, hreflect] }

end
end MindFormal.OmissionTests.L84
