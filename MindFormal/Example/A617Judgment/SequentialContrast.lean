import MindFormal.Example.A617Judgment.SequentialPulse
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Judgment.Sequential
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B} {ω : Ω}

namespace PathCertificate

section General
variable {different boost : Bool} {r : Native different boost hB} {L : r.Regulator}
  (C : PathCertificate L ω)

theorem path_contrast_bounds {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ))
    {box : RationalMind.Var 5 2 Unit Unit → ℚ × ℚ} {a b : ℚ}
    (hc : contrastCheck box a b)
    (hm : RExpr.InBox box
      (Sum.elim (C.path.state t) (Sum.elim (C.path.input t) (C.path.pulse t)))) :
    (a : ℝ) ≤ C.path.target 0 t - C.path.target 1 t ∧
    C.path.target 0 t - C.path.target 1 t ≤ (b : ℝ) := by
  have hp (i : Fin 5) (hi : i=0 ∨ i=1) :
      0 < normalizedTarget 1 (1 / 10000)
        (assembledInputs mind.drift (C.path.input t) (C.path.pulse t) (C.path.state t)) i := by
    rw [← C.target_eq]
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 10000) (C.output_positive ht i hi)
  rw [C.target_eq,C.target_eq]
  exact contrast_checked_bounds hc hm hp
end General

section Different
variable {r : Native true false hB} {L : r.Regulator} (C : PathCertificate L ω)

theorem first_contrast {t : ℝ} (ht : t ∈ Icc 0 (11 / 10 : ℝ)) :
    -7 / 5000 ≤ C.path.target 0 t - C.path.target 1 t := by
  have htH : t ∈ Icc 0 (11 / 5 : ℝ) := ⟨ht.1,by linarith [ht.2]⟩
  have hk : stage t = 0 ∨ stage t = 1 := by
    unfold stage; split_ifs <;> norm_num <;> linarith [ht.2]
  have hm : RExpr.InBox (priorBox (stage t))
      (Sum.elim (C.path.state t) (Sum.elim (C.path.input t) (C.path.pulse t))) := by
    apply C.mem_point htH
    intro i
    have hb := (C.box htH).1 i
    refine ⟨by simpa using hb.1,?_⟩
    by_cases h3 : i=3
    · subst i
      simpa using C.first_slot3 ht
    · have hf := C.fine_mem htH (.inl (.inr (.inl i)))
      simpa [pointBox,fineBox,mindActivity,h3] using hf.2
  simpa using (C.path_contrast_bounds htH (contrast_checked.1 (stage t) hk) hm).1

theorem second_contrast {t : ℝ} (ht : t ∈ Icc (11 / 10) (11 / 5 : ℝ)) :
    1 / 1000 ≤ C.path.target 0 t - C.path.target 1 t := by
  have htH : t ∈ Icc 0 (11 / 5 : ℝ) := ⟨by linarith [ht.1],ht.2⟩
  have hk : stage t ≠ 0 := by
    unfold stage
    split_ifs <;> (solve | norm_num | linarith [ht.1])
  have hm : RExpr.InBox (lateBox (stage t))
      (Sum.elim (C.path.state t) (Sum.elim (C.path.input t) (C.path.pulse t))) := by
    apply C.mem_point htH
    intro i
    have hb := (C.box htH).1 i
    have hf := C.fine_mem htH (.inl (.inr (.inl i)))
    constructor
    · by_cases h2 : i=2
      · subst i
        simpa using C.retained_slot2 ht
      · simpa [h2] using hb.1
    · exact hf.2
  simpa using (C.path_contrast_bounds htH (contrast_checked.2.1 (stage t) hk) hm).1

end Different

section Same
variable {r : Native false false hB} {L : r.Regulator} (C : PathCertificate L ω)

theorem same_contrast {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ)) :
    C.path.target 0 t - C.path.target 1 t ≤ -1 / 10000 := by
  have hm : RExpr.InBox (sameBox false false (stage t))
      (Sum.elim (C.path.state t) (Sum.elim (C.path.input t) (C.path.pulse t))) := by
    apply C.mem_point ht
    intro i
    have hb := (C.box ht).1 i
    constructor
    · simpa using hb.1
    · by_cases h2 : i=2
      · subst i
        simpa using C.same_slot2 ht
      · have hf := C.fine_mem ht (.inl (.inr (.inl i)))
        simpa [pointBox,fineBox,mindActivity,h2] using hf.2
  simpa using (C.path_contrast_bounds ht (contrast_checked.2.2.1 (stage t)) hm).2

end Same

section Boosted
variable {r : Native true true hB} {L : r.Regulator} (C : PathCertificate L ω)

theorem boosted_contrast {t : ℝ} (ht : t ∈ Icc 0 (11 / 5 : ℝ)) :
    C.path.target 0 t - C.path.target 1 t ≤ -1 / 200000 := by
  have hm : RExpr.InBox (sameBox true true (stage t))
      (Sum.elim (C.path.state t) (Sum.elim (C.path.input t) (C.path.pulse t))) := by
    simpa [sameBox,fineBox]
      using C.fine_mem ht
  simpa using (C.path_contrast_bounds ht (contrast_checked.2.2.2 (stage t)) hm).2

end Boosted

end PathCertificate

end
end MindFormal.A617Judgment.Sequential
