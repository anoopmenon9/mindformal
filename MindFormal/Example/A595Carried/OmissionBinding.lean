import MindFormal.Example.A595Carried.OmissionBox
import MindFormal.Run.A595Carried.NeutralWriteBounds
import MindFormal.Run.A595Carried.ForcingComparison

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def Parameters.withBinding (P : Parameters) (β : ℝ) (hβ : β ∈ Ioo (0 : ℝ) 1) : Parameters :=
  {P with β := β,β_pos := hβ.1,β_lt_one := hβ.2}

def neutralData (N : ℕ) (P : Parameters) := canonicalPresenceData (mind N P 1).drift

theorem neutral_relation (N : ℕ) (P : Parameters) (s : State N) (u : Fin N → ℝ) (i j : Fin N) :
    assembledDrift (neutralData N P) u 0 s (.inl (i,j))=
      P.m*((1-P.β)*mindTrace s j ()*(u i-∑ l,mindRelation s i l*mindActivity s l)+
        P.β*mindActivity s i*(mindTrace s j ()-mindRelation s i j)) := by
  simp [assembledDrift,neutralData,canonicalPresenceData,EquationInstance.drift,mind,
    CoholdingExample.mind,RationalMind.toInstance,CoholdingExample.rationalData]
  ring

/-- Varying the binding share changes only the complete II coordinate,
with both writers included in the coefficient difference. -/
theorem binding_field_bound {N : ℕ} (P : Parameters) (β : ℝ)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (s : State N) (u : Fin N → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1)
    (hx : ∀ i, mindActivity s i ∈ Icc (0 : ℝ) 1)
    (hr : ∀ i, mindTrace s i () ∈ Icc (0 : ℝ) 1)
    (hw : ∀ i j, |mindRelation s i j| ≤ 1) :
    ‖assembledDrift (neutralData N (P.withBinding β hβ)) u 0 s-
      assembledDrift (neutralData N P) u 0 s‖ ≤ P.m*(N+3)*|β-P.β| := by
  have hm := P.m_pos
  have hn : (0 : ℝ)≤N := Nat.cast_nonneg _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro c
  rw [Real.norm_eq_abs]
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · simp only [Pi.sub_apply,neutral_relation,Parameters.withBinding]
    let pred : ℝ := ∑ l,mindRelation s i l*mindActivity s l
    have hp : |pred| ≤ N := by
      have hh := neutral_prediction_bound s (by norm_num : (0 : ℝ)≤1)
        (by norm_num : (0 : ℝ)≤1)
        (fun j ↦ by rw [abs_of_nonneg (hx j).1]; exact (hx j).2) hw i
      simpa only [mul_one] using hh
    have he : |u i-pred| ≤ 1+N :=
      (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (hu i).1]; exact (hu i).2) hp)
    have hrabs : |mindTrace s j ()| ≤ 1 := by
      rw [abs_of_nonneg (hr j).1]
      exact (hr j).2
    have hb : |mindTrace s j ()-mindRelation s i j| ≤ 2 := by
      have hh := (abs_sub _ _).trans (add_le_add hrabs (hw i j))
      linarith
    have ha : |mindTrace s j ()*(u i-pred)| ≤ 1+N := by
      rw [abs_mul,abs_of_nonneg (hr j).1]
      exact (mul_le_mul_of_nonneg_left he (hr j).1).trans (by nlinarith [(hr j).2])
    have hc : |mindActivity s i*(mindTrace s j ()-mindRelation s i j)| ≤ 2 := by
      rw [abs_mul,abs_of_nonneg (hx i).1]
      exact (mul_le_mul_of_nonneg_left hb (hx i).1).trans (by nlinarith [(hx i).2])
    have hdiff : |mindActivity s i*(mindTrace s j ()-mindRelation s i j)-
        mindTrace s j ()*(u i-pred)| ≤ N+3 := by
      exact (abs_sub _ _).trans ((add_le_add hc ha).trans_eq (by ring))
    have heq : P.m*((1-β)*mindTrace s j ()*(u i-pred)+
        β*mindActivity s i*(mindTrace s j ()-mindRelation s i j))-
      P.m*((1-P.β)*mindTrace s j ()*(u i-pred)+
        P.β*mindActivity s i*(mindTrace s j ()-mindRelation s i j))=
      P.m*(β-P.β)*(mindActivity s i*(mindTrace s j ()-mindRelation s i j)-
        mindTrace s j ()*(u i-pred)) := by ring
    change |P.m*((1-β)*mindTrace s j ()*(u i-pred)+
        β*mindActivity s i*(mindTrace s j ()-mindRelation s i j))-
      P.m*((1-P.β)*mindTrace s j ()*(u i-pred)+
        P.β*mindActivity s i*(mindTrace s j ()-mindRelation s i j))| ≤ _
    rw [heq,abs_mul,abs_mul,abs_of_pos hm]
    have hh := mul_le_mul_of_nonneg_left hdiff (mul_nonneg hm.le (abs_nonneg (β-P.β)))
    nlinarith
  · change |(assembledDrift (neutralData N (P.withBinding β hβ)) u 0 s) (.inr (.inl i))-
      (assembledDrift (neutralData N P) u 0 s) (.inr (.inl i))| ≤ _
    have he : (assembledDrift (neutralData N (P.withBinding β hβ)) u 0 s) (.inr (.inl i))=
      (assembledDrift (neutralData N P) u 0 s) (.inr (.inl i)) := rfl
    rw [he,sub_self,abs_zero]
    positivity
  · have he : (assembledDrift (neutralData N (P.withBinding β hβ)) u 0 s) (.inr (.inr (.inl (i,b,a))))=
      (assembledDrift (neutralData N P) u 0 s) (.inr (.inr (.inl (i,b,a)))) := rfl
    simp only [Pi.sub_apply]
    rw [he,sub_self,abs_zero]
    positivity
  · have he : (assembledDrift (neutralData N (P.withBinding β hβ)) u 0 s) (.inr (.inr (.inr (i,l))))=
      (assembledDrift (neutralData N P) u 0 s) (.inr (.inr (.inr (i,l)))) := rfl
    simp only [Pi.sub_apply]
    rw [he,sub_self,abs_zero]
    positivity

end
end MindFormal.A595Carried.Omission
