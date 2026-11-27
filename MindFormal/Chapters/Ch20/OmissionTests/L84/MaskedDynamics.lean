import MindFormal.Chapters.Ch20.OmissionTests.L84.MaskedPool

set_option linter.style.header false

/-! A moving complete-drift reference for the continued exposure with
the common instruction. Neither learned receiver row is frozen. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set
open scoped BigOperators

def maskedVelocity (m β g a σ residue w W Q z : ℝ) : MindState (Fin 6) 1 Unit Unit :=
  Sum.elim
    (fun ij ↦ if ij = (0,2) then -exposureRate m β a * w
      else if ij = (2,2) then
        selfConstant m β a (exposureScale g a) σ residue + 
          selfCoupling m β a (exposureScale g a) * w-selfRate m β a * W + 
          maskSelfCoefficient m β g a * (Q + z * a)
      else if ij = (4,2) then m * (1-β) * a * Q-exposureRate m β a * z
      else 0)
    (fun _ ↦ 0)

/-- The common input is charged to the instruction receiver's full
error writer and to the cue's self writer. All other II and III rows
and every trace equation are checked in the same state. -/
theorem masked_assembledDrift (d : MindDriftData (Fin 6) 1 Unit Unit)
    {m a σ g residue w W r Q z : ℝ}
    (hσd : d.activity.σ = σ) (hgd : d.activity.g = g)
    (htransform : ∀ q, d.transform.ψ q = max q 0)
    (hdrive : ∀ i, d.drive (maskedInput g a σ residue w W Q z i) 0 0 =
      maskedInput g a σ residue w W Q z i)
    (hresidue : ∀ i, d.residue (fun _ ↦ if i = (2 : Fin 6) then a else 0) =
      if i = 2 then residue * a else 0)
    (hpresence : ∀ q, d.presence q = q ())
    (hgain : ∀ q, d.gain q = m)
    (hreward : d.reward (maskedInput g a σ residue w W Q z) = 0)
    (hresponse : d.response 0 = 0)
    (hg : 0 ≤ g) (ha : 0 ≤ a) (hσ : 0 < σ) (hw : 0 ≤ w)
    (hQ : 0 ≤ Q) (hz : 0 ≤ z) (hmass : a + g < 1) (hstrong : 1 ≤ a + 2 * g) :
    assembledDrift d (maskedInput g a σ residue w W Q z) 0 (maskedState a w W r z) =
      maskedVelocity m d.β g a σ residue w W Q z := by
  have hi := masked_assembledInputs d (r := r) htransform hdrive hresidue
    hg ha hσ hw hQ hz hmass
  have htarget (i : Fin 6) :
      normalizedTarget σ g (maskedLoads g a σ w Q z) i = if i = 2 then a else 0 := by
    by_cases hc : i = 2
    · subst i
      simpa using masked_cue_target ha hσ hw hQ hz hmass
    · rw [ite_eq_right hc]
      exact masked_other_target hg ha hσ hw hQ hz hmass hstrong i hc
  have hres : assembledResidual d (maskedInput g a σ residue w W Q z)
      (maskedState a w W r z) = 0 := by
    ext t b
    simp [assembledResidual,hreward,mindValue,maskedState]
  ext j
  rcases j with ⟨i,j⟩ | (i | (iba | il))
  · have hp := maskedState_prediction a w W r z i
    change ((1-d.β) * d.presence (mindTrace (maskedState a w W r z) j) * 
      (d.drive (maskedInput g a σ residue w W Q z i) 0 0-_) + 
        d.β * mindActivity (maskedState a w W r z) i * 
          (d.presence (mindTrace (maskedState a w W r z) j)-
            mindRelation (maskedState a w W r z) i j)) * _ = _
    rw [hp,hdrive,hgain,hpresence]
    fin_cases i <;> fin_cases j <;>
      norm_num [mindTrace,mindActivity,mindRelation,maskedState,
        maskedInput,maskedVelocity,exposureRate,selfRate,selfConstant,
        selfCoupling,maskSelfCoefficient] <;> ring
  · change d.activity.ν * (normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (maskedInput g a σ residue w W Q z) 0 (maskedState a w W r z)) i-
        mindActivity (maskedState a w W r z) i) = 0
    rw [hi,hσd,hgd,htarget]
    simp [mindActivity,maskedState]
  · change d.presence (mindTrace (maskedState a w W r z) iba.1) * d.η iba.2.1 * 
      d.response (assembledResidual d (maskedInput g a σ residue w W Q z)
        (maskedState a w W r z) iba.2.2) iba.2.1 = 0
    rw [hres,Pi.zero_apply,hresponse]
    simp
  · change d.rate il.2 * (mindActivity (maskedState a w W r z) il.1-
      mindTrace (maskedState a w W r z) il.1 il.2) = 0
    simp [mindActivity,mindTrace,maskedState]

def maskedPath (m β g a σ residue w0 W0 r B v : ℝ) (t : ℝ) :
    MindState (Fin 6) 1 Unit Unit :=
  maskedState a (exposureLink (exposureRate m β a) w0 t)
    (exposureSelf (selfRate m β a) (exposureRate m β a)
      (selfConstant m β a (exposureScale g a) σ residue)
      (selfCoupling m β a (exposureScale g a)) w0 W0 t + maskSelfExtra m β g a B v t)
    r (maskSilentLink m β a B v t)

theorem maskedPath_zero (m β g a σ residue w0 W0 r B v : ℝ) :
    maskedPath m β g a σ residue w0 W0 r B v 0 = exposureState a w0 W0 r := by
  ext j
  rcases j with ⟨i,j⟩ | (i | (iba | il))
  · fin_cases i <;> fin_cases j <;>
      simp [maskedPath,maskedState,exposureState,exposureLink_zero,exposureSelf_zero,
        maskSelfExtra_zero,maskSilentLink_zero]
  · rfl
  · rfl
  · rfl

/-- Every coordinate derivative of the closed form, including the
instruction and self responses, agrees with the complete velocity. -/
theorem maskedPath_derivative {m β g a σ residue w0 W0 r B v : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (hβ1 : β < 1) (ha : 0 < a)
    (hAv : selfRate m β a ≠ v) (hvk : v ≠ exposureRate m β a) (t : ℝ) :
    HasDerivAt (maskedPath m β g a σ residue w0 W0 r B v)
      (maskedVelocity m β g a σ residue
        (exposureLink (exposureRate m β a) w0 t)
        (exposureSelf (selfRate m β a) (exposureRate m β a)
          (selfConstant m β a (exposureScale g a) σ residue)
          (selfCoupling m β a (exposureScale g a)) w0 W0 t + maskSelfExtra m β g a B v t)
        (maskInstruction B v t) (maskSilentLink m β a B v t)) t := by
  obtain ⟨hk,hAk⟩ := exposure_rates hm hβ hβ1 ha
  apply hasDerivAt_pi.mpr
  intro j
  rcases j with ⟨i,j⟩ | (i | (iba | il))
  · by_cases hr : (i,j) = (0,2)
    · rcases Prod.mk.inj hr with ⟨rfl,rfl⟩
      simpa [maskedPath,maskedState,maskedVelocity] using
        exposureLink_derivative (exposureRate m β a) w0 t
    · by_cases hc : (i,j) = (2,2)
      · rcases Prod.mk.inj hc with ⟨rfl,rfl⟩
        have h := (exposureSelf_derivative
          (F := selfConstant m β a (exposureScale g a) σ residue)
          (G := selfCoupling m β a (exposureScale g a)) (w0 := w0) (W0 := W0)
          (hk.trans hAk).ne' hAk.ne' t).add
          (maskSelfExtra_derivative (g := g) (B := B) hAk.ne' hAv hvk t)
        convert h using 1
        · rfl
        · dsimp only [maskedPath,maskedState,maskedVelocity,Sum.elim_inl]
          norm_num only [reduceIte,Fin.reduceEq,Prod.mk.injEq,and_self,
            false_and,true_and,and_false,and_true]
          ring
      · by_cases hz : (i,j) = (4,2)
        · rcases Prod.mk.inj hz with ⟨rfl,rfl⟩
          simpa [maskedPath,maskedState,maskedVelocity] using
            maskSilentLink_derivative hvk t
        · simpa [maskedPath,maskedState,maskedVelocity,hr,hc,hz] using
            (hasDerivAt_const t (if (i,j) = (1,3) then r else 0))
  · exact hasDerivAt_const t _
  · exact hasDerivAt_const t _
  · exact hasDerivAt_const t _

end
end MindFormal.OmissionTests.L84
