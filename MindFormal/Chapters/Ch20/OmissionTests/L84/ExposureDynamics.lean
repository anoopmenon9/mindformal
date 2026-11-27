import MindFormal.Chapters.Ch20.OmissionTests.L84.ExposurePool
import MindFormal.Example.OmissionTests.PrimitiveMind

set_option linter.style.header false

/-! The strong-question exposure solves the complete deterministic drift.
This does not supply a native pulse schedule or the later paired read. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set
open scoped BigOperators

def exposureVelocity (m β g a σ residue w W : ℝ) : MindState (Fin 6) 1 Unit Unit :=
  Sum.elim
    (fun ij ↦ if ij = (0, 2) then -exposureRate m β a * w
      else if ij = (2, 2) then
        selfConstant m β a (exposureScale g a) σ residue +
          selfCoupling m β a (exposureScale g a) * w - selfRate m β a * W
      else 0)
    (fun _ ↦ 0)

/-- Every state coordinate is checked against I, both II terms, full III
and D4. Inactive reference coordinates have zero drift by these equations. -/
theorem exposure_assembledDrift (d : MindDriftData (Fin 6) 1 Unit Unit)
    {m a σ g residue w W v : ℝ}
    (hσd : d.activity.σ = σ) (hgd : d.activity.g = g)
    (htransform : ∀ z, d.transform.ψ z = max z 0)
    (hdrive : ∀ i, d.drive (exposureInput g a σ residue w W i) 0 0 =
      exposureInput g a σ residue w W i)
    (hresidue : ∀ i, d.residue (fun _ ↦ if i = (2 : Fin 6) then a else 0) =
      if i = 2 then residue * a else 0)
    (hpresence : ∀ r, d.presence r = r ())
    (hgain : ∀ z, d.gain z = m)
    (hreward : d.reward (exposureInput g a σ residue w W) = 0)
    (hresponse : d.response 0 = 0)
    (hg : 0 ≤ g) (ha : 0 ≤ a) (hσ : 0 < σ) (hw : 0 ≤ w)
    (hmass : a + g < 1) (hstrong : 1 ≤ a + 2 * g) :
    assembledDrift d (exposureInput g a σ residue w W) 0 (exposureState a w W v) =
      exposureVelocity m d.β g a σ residue w W := by
  have hi := exposure_assembledInputs d (v := v) htransform hdrive hresidue hg ha hσ hw hmass
  have htarget (i : Fin 6) :
      normalizedTarget σ g (exposureLoads g a σ w) i = if i = 2 then a else 0 := by
    by_cases hc : i = 2
    · subst i
      simpa using exposure_cue_target ha hσ hw hmass
    · rw [ite_eq_right hc]
      by_cases hr : i = 0
      · subst i
        exact exposure_answer_target hg ha hσ hw hmass hstrong
      · exact exposure_other_target hg i hr hc
  have hres : assembledResidual d (exposureInput g a σ residue w W)
      (exposureState a w W v) = 0 := by
    ext t b
    simp [assembledResidual, hreward, mindValue, exposureState]
  ext j
  rcases j with ⟨i, j⟩ | (i | (iba | il))
  · have hp := exposureState_prediction a w W v i
    change ((1 - d.β) * d.presence (mindTrace (exposureState a w W v) j) *
      (d.drive (exposureInput g a σ residue w W i) 0 0 - _) +
        d.β * mindActivity (exposureState a w W v) i *
          (d.presence (mindTrace (exposureState a w W v) j) -
            mindRelation (exposureState a w W v) i j)) * _ = _
    rw [hp, hdrive, hgain, hpresence]
    fin_cases i <;> fin_cases j <;>
      norm_num [mindTrace, mindActivity, mindRelation, exposureState,
        exposureInput, exposureVelocity, exposureRate, selfRate, selfConstant,
        selfCoupling] <;> ring
  · change d.activity.ν * (normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (exposureInput g a σ residue w W) 0 (exposureState a w W v)) i -
        mindActivity (exposureState a w W v) i) = 0
    rw [hi, hσd, hgd, htarget]
    simp [mindActivity, exposureState]
  · change d.presence (mindTrace (exposureState a w W v) iba.1) * d.η iba.2.1 *
      d.response (assembledResidual d (exposureInput g a σ residue w W)
        (exposureState a w W v) iba.2.2) iba.2.1 = 0
    rw [hres, Pi.zero_apply, hresponse]
    simp
  · change d.rate il.2 * (mindActivity (exposureState a w W v) il.1 -
      mindTrace (exposureState a w W v) il.1 il.2) = 0
    simp [mindActivity, mindTrace, exposureState]

def exposurePath (m β g a σ residue w0 W0 v : ℝ) (t : ℝ) :
    MindState (Fin 6) 1 Unit Unit :=
  exposureState a (exposureLink (exposureRate m β a) w0 t)
    (exposureSelf (selfRate m β a) (exposureRate m β a)
      (selfConstant m β a (exposureScale g a) σ residue)
      (selfCoupling m β a (exposureScale g a)) w0 W0 t) v

/-- The explicit answer and source rows give the derivative of the
entire finite state, rather than a held activity assignment alone. -/
theorem exposurePath_derivative {m β g a σ residue w0 W0 v : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (t : ℝ) :
    HasDerivAt (exposurePath m β g a σ residue w0 W0 v)
      (exposureVelocity m β g a σ residue
        (exposureLink (exposureRate m β a) w0 t)
        (exposureSelf (selfRate m β a) (exposureRate m β a)
          (selfConstant m β a (exposureScale g a) σ residue)
          (selfCoupling m β a (exposureScale g a)) w0 W0 t)) t := by
  obtain ⟨hk, hAk⟩ := exposure_rates hm hβ hβ1 ha
  apply hasDerivAt_pi.mpr
  intro j
  rcases j with ⟨i, j⟩ | (i | (iba | il))
  · by_cases hr : (i, j) = (0, 2)
    · rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
      simpa [exposurePath, exposureState, exposureVelocity] using
        exposureLink_derivative (exposureRate m β a) w0 t
    · by_cases hc : (i, j) = (2, 2)
      · rcases Prod.mk.inj hc with ⟨rfl, rfl⟩
        simpa [exposurePath, exposureState, exposureVelocity] using
          exposureSelf_derivative (hk.trans hAk).ne' hAk.ne' t
      · simpa [exposurePath, exposureState, exposureVelocity, hr, hc] using
          (hasDerivAt_const t (if (i, j) = (1, 3) then v else 0))
  · exact hasDerivAt_const t _
  · exact hasDerivAt_const t _
  · exact hasDerivAt_const t _

end
end MindFormal.OmissionTests.L84
