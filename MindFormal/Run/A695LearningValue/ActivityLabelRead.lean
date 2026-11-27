import MindFormal.Run.A695LearningValue.NativeWindow
import MindFormal.Equations.NativeRecordMeasurability
import MindFormal.Run.RestartedActivity

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n K : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def activityGuard (G : PhysicalGlobalData N n T Λ) (a H α : ℝ) (ι : Fin K → Fin N) :
    C(HorizonTime H, Fin K → ℝ) :=
  ⟨fun t i ↦ mindActivity (G.state (a + t)) (ι i)-α,by
    apply continuous_pi
    intro i
    exact (((continuous_apply (.inr (.inl (ι i)))).comp G.state.continuous).comp
      (continuous_const.add continuous_subtype_val)).sub continuous_const⟩

def activityLabel (G : PhysicalGlobalData N n T Λ) (a : ℝ) {H : ℝ} (hH : 0 ≤ H)
    (α : ℝ) (ι : Fin K → Fin N) : Fin (K+1) :=
  (compactNativeRecord hH (0,activityGuard G a H α ι) (fun _ _ ↦ 0)).2

def labelCode (w : Option (Fin K)) : Fin (K+1) := w.elim (Fin.last K) Fin.castSucc

/-- Restrict a first-passage read to its sole possible arriving label.
The restricted experiment still searches for that content's actual hit;
it does not relabel a rival hit as no arrival. -/
theorem activity_label_singleton (G : PhysicalGlobalData N n T Λ) (a : ℝ)
    {H : ℝ} (hH : 0 ≤ H) (α : ℝ) (ι : Fin K → Fin N) (j : Fin K)
    (w : Option (Fin K)) (hw : ∀ k, w = some k → k = j)
    (he : activityLabel G a hH α ι = labelCode w) :
    activityLabel G a hH α (fun _ : Fin 1 ↦ ι j)=labelCode (w.map (fun _ ↦ (0:Fin 1))) := by
  classical
  let p : NativeSearchData H K := (0,activityGuard G a H α ι)
  let S := compactNativeSearch hH p (fun _ _ ↦ 0)
  let q : NativeSearchData H 1 := (0,activityGuard G a H α (fun _ : Fin 1 ↦ ι j))
  let R := compactNativeSearch hH q (fun _ _ ↦ 0)
  have hguard (t : ℝ) (ht : t ∈ Icc 0 H) :
      q.2.IccExtend hH t 0=p.2.IccExtend hH t j := by
    rw [show q.2.IccExtend hH t=q.2 ⟨t,ht⟩ from Set.IccExtend_val hH q.2 ⟨t,ht⟩,
      show p.2.IccExtend hH t=p.2 ⟨t,ht⟩ from Set.IccExtend_val hH p.2 ⟨t,ht⟩]
    rfl
  unfold activityLabel at he ⊢
  rw [compactNativeRecord_exact] at he ⊢
  change (S.event.elim (H+1,Fin.last K) (fun q ↦ (q.1,q.2.castSucc))).2=labelCode w at he
  change (R.event.elim (H+1,Fin.last 1) (fun q ↦ (q.1,q.2.castSucc))).2=_
  cases hS : S.event with
  | none =>
    have hR : R.event=none := by
      apply (native_none_iff R).mpr
      intro t ht i
      have hi : i=0 := Subsingleton.elim _ _
      subst i
      rw [hguard t ht]
      exact (native_none_iff S).mp hS t ht j
    have hn : w=none := by
      cases w with
      | none => rfl
      | some k =>
        have hh := congrArg Fin.val he
        simp [hS,labelCode] at hh
        omega
    simp [hR,hn,labelCode]
  | some pair =>
    have hn : w=some pair.2 := by
      cases w with
      | none =>
        have hh := congrArg Fin.val he
        simp [hS,labelCode] at hh
        omega
      | some k =>
        have hh := congrArg Fin.val he
        simp [hS,labelCode] at hh
        exact congrArg some (Fin.ext hh.symm)
    have hj := hw pair.2 hn
    have ha := S.attained pair.1 pair.2 hS
    obtain ⟨t,i,hR,_⟩ := native_qualified_by R (t := pair.1) ⟨ha.1,ha.2.1⟩ 0 (by
      rw [hguard pair.1 ⟨ha.1,ha.2.1⟩,← hj]
      exact ha.2.2)
    have hi : i=0 := Subsingleton.elim _ _
    simp [hR,hn,hi,labelCode]

/-- The record is an actual first crossing of continuous native activities.
One qualified endpoint and strict rival clearances determine its label;
the separate last code records no arrival. -/
theorem activity_label_of_envelope (G : PhysicalGlobalData N n T Λ) (a : ℝ)
    {H : ℝ} (hH : 0 ≤ H) (α : ℝ) (ι : Fin K → Fin N) (w : Option (Fin K))
    (henv : ∀ i, if w = some i then α ≤ mindActivity (G.state (a + H)) (ι i)
      else ∀ t ∈ Icc 0 H, mindActivity (G.state (a + t)) (ι i) < α) :
    activityLabel G a hH α ι = labelCode w := by
  classical
  let p : NativeSearchData H K := (0,activityGuard G a H α ι)
  let S := compactNativeSearch hH p (fun _ _ ↦ 0)
  have hguard (t : ℝ) (ht : t ∈ Icc 0 H) (i : Fin K) :
      p.2.IccExtend hH t i=mindActivity (G.state (a + t)) (ι i)-α := by
    rw [show p.2.IccExtend hH t=p.2 ⟨t,ht⟩ from Set.IccExtend_val hH p.2 ⟨t,ht⟩]
    rfl
  unfold activityLabel
  rw [compactNativeRecord_exact]
  change (S.event.elim (H+1,Fin.last K) (fun q ↦ (q.1,q.2.castSucc))).2=labelCode w
  cases w with
  | none =>
    have he : S.event=none := by
      apply (native_none_iff S).mpr
      intro t ht i
      rw [hguard t ht i]
      have hh := henv i
      simp only [reduceCtorEq,↓reduceIte] at hh
      linarith [hh t ht]
    simp [he,labelCode]
  | some w =>
    have hw := henv w
    simp only [↓reduceIte] at hw
    obtain ⟨t,j,he,_⟩ := native_qualified_by S (t := H) ⟨hH,le_rfl⟩ w (by
      rw [hguard H ⟨hH,le_rfl⟩ w]
      linarith)
    have ha := S.attained t j he
    have hj : j=w := by
      by_contra hn
      have hh := henv j
      rw [ite_eq_right (by simpa only [Option.some.injEq] using Ne.symm hn)] at hh
      have hq := ha.2.2
      rw [hguard t ⟨ha.1,ha.2.1⟩ j] at hq
      linarith [hh t ⟨ha.1,ha.2.1⟩]
    simp [he,hj,labelCode]

/-- The restart uses the original activity driver and full normalized
native target. Its hypotheses are target margins and noise budgets;
the first label is a conclusion. -/
theorem activity_label_from_bounds (G : PhysicalGlobalData N n T Λ) {a H : ℝ}
    (ha : 0 ≤ a) (hH : 0 ≤ H) (hν : G.data.activity.ν = 1)
    (α m d b : ℝ) (hb : 0 ≤ b) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (ι : Fin K → Fin N) (w : Option (Fin K))
    (hbar : d + 2 * b < α)
    (hend : α ≤ m * (1 - Real.exp (-H)) - 2 * b)
    (hstart : ∀ i, w ≠ some i → mindActivity (G.state a) (ι i) ≤ d)
    (hξ : ∀ t ∈ Icc a (a + H), ∀ i,
      |G.driver t.toNNReal (.inr (.inl (ι i))) -
        G.driver a.toNNReal (.inr (.inl (ι i)))| ≤ b)
    (hT : ∀ t ∈ Ioc a (a + H), ∀ i,
      if w = some i then m ≤ G.target (ι i) t ∧ G.target (ι i) t ≤ 1
      else G.target (ι i) t = 0) :
    activityLabel G a hH α ι = labelCode w := by
  apply activity_label_of_envelope
  intro i
  split_ifs with hw
  · have hh := (G.activity_from_bounds (ι i) ha (le_add_of_nonneg_right hH)
      hm (by norm_num) hm1 hb
      (fun t ht ↦ by simpa only [hw,↓reduceIte] using hT t ht i)
      (fun t ht ↦ hξ t ht i)).1
    rw [hν] at hh
    have hx : 0 ≤ mindActivity (G.state a) (ι i) := (G.realPath a).property.1 _
    simp only [referenceActivity,add_sub_cancel_left,neg_mul,one_mul] at hh
    nlinarith [Real.exp_pos (-H)]
  · intro t ht
    have hh := (G.activity_from_bounds (ι i) (t := a+t) ha (by linarith [ht.1])
      (lo := 0) (hi := 0) (b := b) le_rfl le_rfl le_rfl hb
      (by
        intro r hr
        have hz := hT r ⟨hr.1,by linarith [hr.2,ht.2]⟩ i
        rw [ite_eq_right hw] at hz
        simp only [hz,le_refl,and_self])
      (fun r hr ↦ hξ r ⟨hr.1,by linarith [hr.2,ht.2]⟩ i)).2
    rw [hν] at hh
    have hx : 0 ≤ mindActivity (G.state a) (ι i) := (G.realPath a).property.1 _
    have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    simp only [referenceActivity,neg_mul,one_mul,sub_zero,zero_add,add_sub_cancel_left] at hh
    have hh' := mul_le_of_le_one_right hx he
    linarith [hstart i hw]

end
end MindFormal.A695LearningValue
