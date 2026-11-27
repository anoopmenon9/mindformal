import MindFormal.Chapters.Ch20.OmissionTests.L84.MaskedDynamics

set_option linter.style.header false

/-! Construction of the continued branch's complete learning reference
with a common instruction. Its native focus and its partner branch still
require their own proofs. No paired outcome is a premise here. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def maskedReference (d : MindDriftData (Fin 6) 1 Unit Unit) (H : ℝ≥0)
    (m a σ g residue w0 W0 r B v : ℝ)
    (hm : 0 < m) (hβ : 0 < d.β) (hβ1 : d.β < 1)
    (ha : 0 < a) (hσ : 0 < σ) (hg : 0 ≤ g) (hw0 : 0 ≤ w0)
    (hB : 0 ≤ B) (hkv : exposureRate m d.β a < v) (hAv : selfRate m d.β a ≠ v)
    (hmass : a + g < 1) (hstrong : 1 ≤ a + 2 * g)
    (hσd : d.activity.σ = σ) (hgd : d.activity.g = g)
    (htransform : ∀ q, d.transform.ψ q = max q 0)
    (hdrive : ∀ u, d.drive u 0 0 = u)
    (hresidue : ∀ q, d.residue q = residue * q ())
    (hpresence : ∀ q, d.presence q = q ())
    (hgain : ∀ q, d.gain q = m)
    (hreward : ∀ u : Fin 6 → ℝ, u 5 = 0 → d.reward u = 0)
    (hresponse : d.response 0 = 0)
    (hbudget : ∀ t ∈ Icc (0 : ℝ) H,
      (exposureSelf (selfRate m d.β a) (exposureRate m d.β a)
          (selfConstant m d.β a (exposureScale g a) σ residue)
          (selfCoupling m d.β a (exposureScale g a)) w0 W0 t +
          maskSelfExtra m d.β g a B v t) * a + residue * a ≤
        exposureScale g a * (σ + exposureLink (exposureRate m d.β a) w0 t * a +
          maskInstruction B v t + maskSilentLink m d.β a B v t * a)) :
    LearningReference d H := by
  let X := maskedPath m d.β g a σ residue w0 W0 r B v
  let w := exposureLink (exposureRate m d.β a) w0
  let W := fun t ↦ exposureSelf (selfRate m d.β a) (exposureRate m d.β a)
    (selfConstant m d.β a (exposureScale g a) σ residue)
    (selfCoupling m d.β a (exposureScale g a)) w0 W0 t + maskSelfExtra m d.β g a B v t
  let Q := maskInstruction B v
  let z := maskSilentLink m d.β a B v
  let u : ℝ → Fin 6 → ℝ := fun t ↦ maskedInput g a σ residue (w t) (W t) (Q t) (z t)
  let V : ℝ → MindState (Fin 6) 1 Unit Unit :=
    fun t ↦ maskedVelocity m d.β g a σ residue (w t) (W t) (Q t) (z t)
  have hd (t : ℝ) : HasDerivAt X (V t) t :=
    maskedPath_derivative hm hβ hβ1 ha hAv hkv.ne' t
  have hc : Continuous X := continuous_iff_continuousAt.mpr (fun t ↦ (hd t).continuousAt)
  have hv : Continuous V := by
    apply continuous_pi
    intro j
    rcases j with ij | j
    · dsimp only [V, maskedVelocity, Sum.elim_inl]
      split_ifs <;> first | exact continuous_const |
        (dsimp [w,W,Q,z,exposureLink,exposureSelf,twoRateKernel,
          maskInstruction,maskSelfExtra,maskTripleKernel,maskSilentLink]; fun_prop)
    · exact continuous_const
  have hu : Continuous u := by
    apply continuous_pi
    intro i
    dsimp only [u, maskedInput]
    split_ifs <;> first | exact continuous_const |
      (dsimp [w,W,Q,z,exposureLink,exposureSelf,twoRateKernel,
        maskInstruction,maskSelfExtra,maskTripleKernel,maskSilentLink]; fun_prop)
  let path : C(HorizonTime (H : ℝ), MindState (Fin 6) 1 Unit Unit) :=
    ⟨fun t ↦ X t, hc.comp continuous_subtype_val⟩
  let start : PhysicalState 6 1 Unit Unit :=
    ⟨X 0, maskedState_physical ha.le _ _ _ _⟩
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
      learningForcing d H.coe_nonneg u (fun _ ↦ 0) path t = V t := by
    unfold learningForcing
    rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem _ _ ht]
    change assembledDrift d (u t) 0 (maskedState a (w t) (W t) r (z t)) = V t
    apply masked_assembledDrift d hσd hgd htransform (fun i ↦ hdrive _)
      (fun i ↦ by rw [hresidue]; split_ifs <;> simp_all)
      hpresence hgain (hreward _ (by norm_num [u, maskedInput])) hresponse
      hg ha.le hσ (mul_nonneg hw0 (Real.exp_pos _).le)
      (maskInstruction_nonneg hB) _ hmass hstrong
    exact maskSilentLink_nonneg hm.le hβ1.le ha.le hB hkv.ne' ht.1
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
          exact neg_nonpos.mpr ((maskedState_physical ha.le (w s) (W s) r (z s)).1 i)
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
    input_nonnegative := fun t ht ↦ maskedInput_nonneg (maskInstruction_nonneg hB) (hbudget t ht)
    mode_binary := fun _ _ _ ↦ by simp
    path := path
    physical := fun t ↦ maskedState_physical ha.le _ _ _ _
    integrable := hi
    equation := by rw [reflectedForcing, hfree, hreflect] }

end
end MindFormal.OmissionTests.L84
