import MindFormal.Chapters.Ch07.ExtinctionWriter
import MindFormal.Chapters.Ch07.ExtinctionCases
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The complete LI4.1 condition and its two admitted write-level cases. -/
namespace MindFormal.ExtinctionAcquisition
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
open ExtinctionWriter

theorem acquisition {J : Type*} [Fintype J] (I : EquationInstance N n T Λ J)
    (A : InstanceAdmission I) {H : ℝ≥0}
    (R : LearningReference I.drift H) (i k : Fin N) {t : ℝ} (ht : 0 ≤ t) (hH : t ≤ H)
    (hL : IntervalIntegrable (fun w ↦ loss I.drift (R.input w) (R.realPath w).val i k) volume 0 t)
    (hF : IntervalIntegrable (fun w ↦ force I.drift (R.input w) (R.mode w) (R.realPath w).val i k) volume 0 t) :
    let L := fun w ↦ loss I.drift (R.input w) (R.realPath w).val i k
    let F := fun w ↦ force I.drift (R.input w) (R.mode w) (R.realPath w).val i k
    let W := fun w ↦ mindRelation (R.realPath w).val i k
    W t=Real.exp (-(∫ w in (0:ℝ)..t, L w))*(W 0+∫ w in (0:ℝ)..t,
      Real.exp (∫ u in (0:ℝ)..w, L u)*F w) ∧
    (W t<0 ↔ W 0+∫ w in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..w,L u)*F w<0) ∧
    (∀ w, assembledDrift I.drift (R.input w) (R.mode w) (R.realPath w).val (.inl (i,k))=
      F w-L w*W w) ∧
    (∀ w, I.drift.β<1 → 0<currentGain I.drift (R.input w) (R.realPath w).val →
      0<I.drift.presence (mindTrace (R.realPath w).val k) →
      (F w<0 ↔ other I.drift (R.realPath w).val i k>
        I.drift.drive (R.input w i) (R.mode w i) (mindValue (R.realPath w).val i)+
          I.drift.β*mindActivity (R.realPath w).val i/(1-I.drift.β))) ∧
    (∀ w, 0 ≤ L w) := by
  intro L F W
  have h := reference R i k ht hH hL hF
  refine ⟨h.1,h.2,fun w ↦ full_writer I.drift _ _ _ i k,
    fun w hb hm hc ↦ forcing_sign _ _ _ i k hb hm hc,?_⟩
  intro w
  dsimp only [L,loss]
  apply mul_nonneg (currentGain_pos A _ _).le
  have hb : 0 ≤ 1-I.β := by linarith [A.binding_lt_one]
  have hc := A.presence_nonnegative _ ((R.realPath w).property.2 k)
  change 0 ≤ (1-I.β)*I.presence (mindTrace (R.realPath w).val k)*mindActivity (R.realPath w).val k+
    I.β*mindActivity (R.realPath w).val i
  exact add_nonneg
    (mul_nonneg (mul_nonneg hb hc) ((R.realPath w).property.1 k))
    (mul_nonneg A.binding_positive.le ((R.realPath w).property.1 i))

theorem omission_case :
    ∃ (I : EquationInstance 3 1 Unit Unit Unit), InstanceAdmission I ∧
      ∃ s : PhysicalState 3 1 Unit Unit,
        ExtinctionCases.input 0=0 ∧ mindRelation s.val 0 2=0 ∧
        0<assembledDrift I.drift ExtinctionCases.input ExtinctionCases.focus s.val (.inl (0,2)) := by
  refine ⟨ExtinctionCases.mind (1/8),ExtinctionCases.admission _,ExtinctionCases.state _,?_,?_,
    ExtinctionCases.writes.2.1⟩
  · norm_num [ExtinctionCases.input]
  · norm_num [ExtinctionCases.state,ExtinctionCases.stateQ,mindRelation]

theorem weakening_case :
    ∃ (I : EquationInstance 3 1 Unit Unit Unit), InstanceAdmission I ∧
      ∃ s : PhysicalState 3 1 Unit Unit,
        ExtinctionCases.input 0=0 ∧
        assembledDrift I.drift ExtinctionCases.input ExtinctionCases.focus s.val (.inl (0,2))<0 ∧
        0 < mindRelation s.val 0 1 ∧
        assembledDrift I.drift ExtinctionCases.input ExtinctionCases.focus s.val (.inl (0,1))<0 := by
  exact ⟨ExtinctionCases.mind (1/2),ExtinctionCases.admission _,ExtinctionCases.state _,
    by norm_num [ExtinctionCases.input],ExtinctionCases.writes.1,
    ExtinctionCases.writes.2.2.1,ExtinctionCases.writes.2.2.2⟩

theorem omission_control {J : Type*} [Fintype J] (I : EquationInstance N n T Λ J)
    (A : InstanceAdmission I) {H : ℝ≥0} (R : LearningReference I.drift H) (i k : Fin N)
    {t : ℝ} (ht : 0 ≤ t) (hH : t ≤ H)
    (hL : IntervalIntegrable (fun w ↦ loss I.drift (R.input w) (R.realPath w).val i k) volume 0 t)
    (hF : IntervalIntegrable (fun w ↦ force I.drift (R.input w) (R.mode w) (R.realPath w).val i k) volume 0 t)
    (initial : 0 ≤ mindRelation (R.realPath 0).val i k)
    (bounded_other : ∀ w ∈ Icc 0 t, other I.drift (R.realPath w).val i k ≤
      I.drive (R.input w i) (R.mode w i) (mindValue (R.realPath w).val i)+
        I.β*mindActivity (R.realPath w).val i/(1-I.β)) :
    0 ≤ mindRelation (R.realPath t).val i k ∧
    ∃ (I' : EquationInstance 3 1 Unit Unit Unit), InstanceAdmission I' ∧
      ∃ s : PhysicalState 3 1 Unit Unit,
        ExtinctionCases.input 0=0 ∧ mindRelation s.val 0 2=0 ∧
        0<assembledDrift I'.drift ExtinctionCases.input ExtinctionCases.focus s.val (.inl (0,2)) :=
  ⟨control I A R i k ht hH hL hF initial bounded_other,omission_case⟩

end
end MindFormal.ExtinctionAcquisition
