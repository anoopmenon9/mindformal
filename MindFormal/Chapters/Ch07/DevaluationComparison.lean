import MindFormal.Chapters.Ch07.ExtinctionWriter
import MindFormal.Chapters.Ch07.ActRace
import MindFormal.Chapters.Ch07.PracticeSequence
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! LI3.2 derived from complete verified references, including III during
every test interval. No value-credit path is supplied as a separate premise. -/
namespace MindFormal.DevaluationComparison
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def credit {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i : Fin N) (b : Fin n) (a : T) (s : ℝ) :=
  d.presence (mindTrace (R.realPath s).val i)*d.η b*
    d.response (assembledResidual d (R.input s) (R.realPath s).val a) b

theorem value {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i : Fin N) (b : Fin n) (a : T)
    {t : ℝ} (ht : 0 ≤ t) (hH : t ≤ H) :
    mindValue (R.realPath t).val i b a=mindValue (R.realPath 0).val i b a+
      ∫ s in (0:ℝ)..t, credit R i b a s := by
  have h := learningReference_coordinate R ⟨t,ht,hH⟩ (.inr (.inr (.inl (i,b,a))))
  have h0 : (R.realPath 0).val=R.start.val := by
    dsimp [LearningReference.realPath]
    rw [IccExtend_of_mem _ _ ⟨le_rfl,H.coe_nonneg⟩]
    exact learningReference_initial R
  have hreal : (R.realPath t).val=R.path ⟨t,ht,hH⟩ := by
    dsimp [LearningReference.realPath]
    rw [IccExtend_of_mem _ _ ⟨ht,hH⟩]
  simp only [mindFloor,Sum.elim_inr,Sum.elim_inl,Bool.false_eq_true,ite_false,add_zero] at h
  change R.path ⟨t,ht,hH⟩ (.inr (.inr (.inl (i,b,a))))=R.start.val (.inr (.inr (.inl (i,b,a))))+
    (∫ s in (0:ℝ)..t, credit R i b a s) at h
  simpa only [mindValue,hreal,h0] using h

theorem comparison {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (C D : LearningReference d H) (i : Fin N) (weight : Fin n → T → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hH : t ≤ H) :
    let O := fun (R : LearningReference d H) w ↦ mindActivity (R.realPath w).val i+
      ∑ b, ∑ a, weight b a*mindValue (R.realPath w).val i b a
    O D t-O C t=
      Real.exp (-d.activity.ν*t)*(mindActivity (D.realPath 0).val i-mindActivity (C.realPath 0).val i)+
      d.activity.ν*(∫ s in (0:ℝ)..t, Real.exp (-d.activity.ν*(t-s))*(D.target i s-C.target i s))+
      (∑ b, ∑ a, weight b a*(mindValue (D.realPath 0).val i b a-mindValue (C.realPath 0).val i b a))+
      ∑ b, ∑ a, weight b a*(∫ s in (0:ℝ)..t, credit D i b a s-credit C i b a s) := by
  intro O
  have act (R : LearningReference d H) : mindActivity (R.realPath t).val i=
      Real.exp (-d.activity.ν*t)*mindActivity (R.realPath 0).val i+
        d.activity.ν*∫ s in (0:ℝ)..t, Real.exp (-d.activity.ν*(t-s))*R.target i s := by
    have h := learningReference_activity_shift R i le_rfl ht hH
    change mindActivity (R.realPath t).val i=Real.exp (-d.activity.ν*(t-0))*
      mindActivity (R.realPath 0).val i+d.activity.ν*∫ s in (0:ℝ)..t,
        Real.exp (-d.activity.ν*(t-s))*R.target i s at h
    simpa only [sub_zero] using h
  have hi (R : LearningReference d H) c : IntervalIntegrable
      (fun s ↦ learningForcing d H.coe_nonneg R.input R.mode R.path s c) volume 0 t := by
    have h := R.integrable.mono_set (by
      rw [uIcc_of_le ht,uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl hH)
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj c
    exact ⟨proj.integrable_comp h.1,proj.integrable_comp h.2⟩
  have hc (R : LearningReference d H) b a : IntervalIntegrable (credit R i b a) volume 0 t :=
    hi R (.inr (.inr (.inl (i,b,a))))
  have hT (R : LearningReference d H) : IntervalIntegrable
      (fun s ↦ Real.exp (-d.activity.ν*(t-s))*R.target i s) volume 0 t := by
    apply IntervalIntegrable.continuousOn_mul
    · exact (learningReference_target_integrable R i).mono_set
        (by rw [uIcc_of_le ht,uIcc_of_le H.coe_nonneg];exact Icc_subset_Icc le_rfl hH)
    · fun_prop
  have hval b a := (value D i b a ht hH)
  have hvalC b a := (value C i b a ht hH)
  have hv : (∑ b, ∑ a, weight b a*mindValue (D.realPath t).val i b a)-
      (∑ b, ∑ a, weight b a*mindValue (C.realPath t).val i b a)=
      (∑ b, ∑ a, weight b a*(mindValue (D.realPath 0).val i b a-mindValue (C.realPath 0).val i b a))+
      ∑ b, ∑ a, weight b a*∫ s in (0:ℝ)..t, credit D i b a s-credit C i b a s := by
    simp_rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro a ha
    rw [hval,hvalC,intervalIntegral.integral_sub (hc D b a) (hc C b a)]
    ring
  have hx := act D
  have hxC := act C
  have hint : (∫ s in (0:ℝ)..t, Real.exp (-d.activity.ν*(t-s))*(D.target i s-C.target i s))=
      (∫ s in (0:ℝ)..t,Real.exp (-d.activity.ν*(t-s))*D.target i s)-
      ∫ s in (0:ℝ)..t, Real.exp (-d.activity.ν*(t-s))*C.target i s := by
    rw [show (fun s ↦ Real.exp (-d.activity.ν*(t-s))*(D.target i s-C.target i s)) =
        (fun s ↦ Real.exp (-d.activity.ν*(t-s))*D.target i s-
          Real.exp (-d.activity.ν*(t-s))*C.target i s) by
      funext s
      ring]
    exact intervalIntegral.integral_sub (hT D) (hT C)
  dsimp only [O]
  rw [hint]
  linarith

theorem native {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (C D : LearningReference d H) (i : Fin N) (weight : Fin n → T → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hH : t ≤ H) :
    let O := fun (R : LearningReference d H) w ↦ mindActivity (R.realPath w).val i+
      ∑ b, ∑ a, weight b a*mindValue (R.realPath w).val i b a
    (O D t-O C t=
      Real.exp (-d.activity.ν*t)*(mindActivity (D.realPath 0).val i-mindActivity (C.realPath 0).val i)+
      d.activity.ν*(∫ s in (0:ℝ)..t, Real.exp (-d.activity.ν*(t-s))*(D.target i s-C.target i s))+
      (∑ b, ∑ a, weight b a*(mindValue (D.realPath 0).val i b a-mindValue (C.realPath 0).val i b a))+
      ∑ b, ∑ a, weight b a*(∫ s in (0:ℝ)..t, credit D i b a s-credit C i b a s) ) ∧
    (∀ (G : PhysicalGlobalData N n T Λ) (Htest : ℝ) (k : ℕ) (u : ℝ),
      ((G.native Htest false).search k).event=some (u,i) ↔
        (G.native Htest false).release k ≤ u ∧ u ≤ Htest ∧
        0 ≤ G.reads.guards false (G.realPath u) i ∧
        (∀ s, (G.native Htest false).release k ≤ s → s < u →
          ∀ j, G.reads.guards false (G.realPath s) j < 0) ∧
        (∀ j, 0 ≤ G.reads.guards false (G.realPath u) j →
          PracticeSequence.score G u j ≤ PracticeSequence.score G u i) ∧
        (∀ j, 0 ≤ G.reads.guards false (G.realPath u) j →
          PracticeSequence.score G u j=PracticeSequence.score G u i → i ≤ j)) ∧
    (∀ c v omega : ℝ, c-omega ≥ c-v ↔ omega ≤ v) ∧
    (∀ ci cj di dj : ℝ, ci-cj ≥ (ci-di)-(cj-dj) ↔ dj ≤ di) := by
  intro O
  refine ⟨comparison C D i weight ht hH,fun G Htest k u ↦ ?_,?_,?_⟩
  · exact native_event_iff ((G.native Htest false).search k) i
  · intro c v omega
    constructor <;> intro h <;> linarith
  · intro ci cj di dj
    constructor <;> intro h <;> linarith

end
end MindFormal.DevaluationComparison
