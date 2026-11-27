import MindFormal.Run.A641Awareness.DirectorRead

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.DirectorComparison
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : Bool → CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB}
  {listener : A} {correct : Fin (N listener)} {H : ℝ≥0}

abbrev Family := ActivityFamilyBounds E (fun _ ↦ listener) (fun _ ↦ correct) H

def lower (D : Family (E:=E) (listener:=listener) (correct:=correct) (H:=H))
    (b : Bool) (ω : Ω) (t : ℝ≥0) : ℝ :=
  expConv ((E b).observed.member listener).activity.ν (D.startLo b ω) (D.lower b ω) t

def upper (D : Family (E:=E) (listener:=listener) (correct:=correct) (H:=H))
    (b : Bool) (ω : Ω) (t : ℝ≥0) : ℝ :=
  expConv ((E b).observed.member listener).activity.ν (D.startHi b ω) (D.upper b ω) t

def bank (b : Bool) (ω : Ω) (t : ℝ≥0) :=
  mindValue ((E b).observed.path listener t ω) correct

def deficit (d : Ω → ℝ → ℝ) (ω : Ω) (t : ℝ≥0) : ℝ :=
  ((E false).observed.member listener).activity.ν*
    ∫ s in (0:ℝ)..(t:ℝ),
      Real.exp (-((E false).observed.member listener).activity.ν*(t-s))*d ω s

/-- Primitive complete-target and read moduli on the attained comparison
range. The three activity error tests evaluate the primitive read at
reference endpoints only. They contain no actual score order or event. -/
structure Moduli (D : Family (E:=E) (listener:=listener) (correct:=correct) (H:=H)) where
  same : (E true).observed.member listener=(E false).observed.member listener
  entering : ∀ ω ∈ D.enclosure,D.startLo false ω=D.startHi true ω
  d : Ω → ℝ → ℝ
  d_integrable : ∀ ω ∈ D.enclosure,IntervalIntegrable (d ω) volume 0 H
  d_lower : ∀ ω ∈ D.enclosure,∀ s ∈ Icc (0:ℝ) H,
    0≤ d ω s ∧ d ω s≤ D.lower false ω s-D.upper true ω s
  ell : ℝ
  ell_pos : 0<ell
  valueLip : ℝ
  activityLip : Bool → ℝ
  activityLip_nonnegative : ∀ b,0≤ activityLip b
  strong : ∀ ω ∈ D.enclosure,∀ t : ℝ≥0,t≤ H →
    upper D true ω t≤ lower D false ω t →
    ell*(lower D false ω t-upper D true ω t)≤ 
      outputRead ((E false).observed.member listener) (lower D false ω t) (bank (E:=E) (correct:=correct) false ω t)-
      outputRead ((E false).observed.member listener) (upper D true ω t) (bank (E:=E) (correct:=correct) false ω t)
  values : ∀ ω ∈ D.enclosure,∀ t : ℝ≥0,t≤ H →
    |outputRead ((E false).observed.member listener) (upper D true ω t) (bank (E:=E) (correct:=correct) false ω t)-
      outputRead ((E false).observed.member listener) (upper D true ω t) (bank (E:=E) (correct:=correct) true ω t)|≤ 
      valueLip*‖bank (E:=E) (correct:=correct) false ω t-bank (E:=E) (correct:=correct) true ω t‖
  controlLower : ∀ ω ∈ D.enclosure,∀ t : ℝ≥0,t≤ H →
    |outputRead ((E false).observed.member listener) (max (lower D false ω t-D.allowance false) 0)
      (bank (E:=E) (correct:=correct) false ω t)-
      outputRead ((E false).observed.member listener) (lower D false ω t) (bank (E:=E) (correct:=correct) false ω t)|≤ 
      activityLip false*|max (lower D false ω t-D.allowance false) 0-lower D false ω t|
  upperError : ∀ ω ∈ D.enclosure,∀ b (t : ℝ≥0),t≤ H →
    |outputRead ((E b).observed.member listener) (upper D b ω t+D.allowance b) (bank (E:=E) (correct:=correct) b ω t)-
      outputRead ((E b).observed.member listener) (upper D b ω t) (bank (E:=E) (correct:=correct) b ω t)|≤ 
      activityLip b*|upper D b ω t+D.allowance b-upper D b ω t|

namespace Moduli
variable {D : Family (E:=E) (listener:=listener) (correct:=correct) (H:=H)} (M : Moduli D)

def gap (ω : Ω) (t : ℝ≥0) : ℝ :=
  M.ell*deficit (E:=E) (listener:=listener) M.d ω t-
    M.valueLip*‖bank (E:=E) (correct:=correct) false ω t-bank (E:=E) (correct:=correct) true ω t‖-
    M.activityLip false*D.allowance false-M.activityLip true*D.allowance true

def controlCeiling (ω : Ω) (t : ℝ≥0) : ℝ :=
  outputRead ((E false).observed.member listener) (upper D false ω t)
    (bank (E:=E) (correct:=correct) false ω t)+M.activityLip false*D.allowance false

theorem pointwise (ω : Ω) (hω : ω ∈ D.enclosure) (t : ℝ≥0) (ht : t≤ H)
    (bounds : ∀ b,D.lo ω t b ≤  mindActivity ((E b).observed.path listener t ω) correct ∧
      mindActivity ((E b).observed.path listener t ω) correct≤ D.hi ω t b) :
    deficit (E:=E) (listener:=listener) M.d ω t≤ lower D false ω t-upper D true ω t ∧
    M.gap ω t≤ GivenHistoryRecords.score (E false).observed H listener ω t correct-
      GivenHistoryRecords.score (E true).observed H listener ω t correct ∧
    GivenHistoryRecords.score (E false).observed H listener ω t correct≤ M.controlCeiling ω t := by
  have subint (b : Bool) := (D.integrable ω hω b)
  have hint (b : Bool) : IntervalIntegrable (D.lower b ω) volume 0 t ∧
      IntervalIntegrable (D.upper b ω) volume 0 t := by
    have hs : uIcc (0:ℝ) t ⊆ uIcc (0:ℝ) H := by
      rw [uIcc_of_le t.coe_nonneg,uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl ht
    exact ⟨(subint b).1.mono_set hs,(subint b).2.mono_set hs⟩
  have nn (b : Bool) (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
      0≤ D.lower b ω s ∧ 0≤ D.upper b ω s := by
    have h := D.target ω hω b ⟨s,hs.1⟩ (hs.2.trans ht)
    change 0≤ D.lower b ω s ∧ D.lower b ω s≤ _ ∧ _≤ D.upper b ω s at h
    exact ⟨h.1,h.1.trans (h.2.1.trans h.2.2)⟩
  have hν : 0<((E false).observed.member listener).activity.ν :=
    ((E false).observed.member listener).activity.ν_pos
  have hc0 : 0≤ lower D false ω t := expConv_nonnegative hν.le t.coe_nonneg
    (D.initial ω hω false).1 (fun s hs ↦ (nn false s hs).1)
  have hu0 (b : Bool) : 0≤ upper D b ω t := expConv_nonnegative
    (((E b).observed.member listener).activity.ν_pos.le) t.coe_nonneg
    ((D.initial ω hω b).1.trans ((D.initial ω hω b).2.1.trans (D.initial ω hω b).2.2))
    (fun s hs ↦ (nn b s hs).2)
  have hdint : IntervalIntegrable (M.d ω) volume 0 t :=
    (M.d_integrable ω hω).mono_set (by
      rw [uIcc_of_le t.coe_nonneg,uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl ht)
  have hd := director_activity_deficit (x₀:=D.startLo false ω) hν t.coe_nonneg
    (D.lower false ω) (D.upper true ω) (M.d ω) (hint false).1 (hint true).2 hdint
    (fun s hs ↦ (M.d_lower ω hω s ⟨hs.1,hs.2.trans ht⟩).2)
  change deficit (E:=E) (listener:=listener) M.d ω t≤ _ at hd
  have hid : expConv ((E false).observed.member listener).activity.ν
      (D.startLo false ω) (D.upper true ω) t=upper D true ω t := by
    unfold upper
    rw [M.same,M.entering ω hω]
  rw [hid] at hd
  change deficit (E:=E) (listener:=listener) M.d ω t ≤
    lower D false ω t-upper D true ω t at hd
  have hd0 : 0≤ deficit (E:=E) (listener:=listener) M.d ω t := by
    exact mul_nonneg hν.le (intervalIntegral.integral_nonneg t.coe_nonneg
      (fun s hs ↦ mul_nonneg (Real.exp_pos _).le
        (M.d_lower ω hω s ⟨hs.1,hs.2.trans ht⟩).1))
  have refgap := director_score_deficit
    (fun x v ↦ outputRead ((E false).observed.member listener) x v)
    (bank (E:=E) (correct:=correct) false ω t) (bank (E:=E) (correct:=correct) true ω t)
    M.ell_pos.le hd (M.strong ω hω t ht (by linarith)) (M.values ω hω t ht)
  have cl := native_score_lower (E false).observed H listener ω t ht correct
    ((E false).admitted listener) hc0 (D.positive false).le (M.activityLip_nonnegative false)
    (bounds false).1 (M.controlLower ω hω t ht)
  have iu := native_score_upper (E true).observed H listener ω t ht correct
    ((E true).admitted listener) (hu0 true) (D.positive true).le (M.activityLip_nonnegative true)
    (bounds true).2 (M.upperError ω hω true t ht)
  have cu := native_score_upper (E false).observed H listener ω t ht correct
    ((E false).admitted listener) (hu0 false) (D.positive false).le (M.activityLip_nonnegative false)
    (bounds false).2 (M.upperError ω hω false t ht)
  rw [M.same] at iu
  refine ⟨hd,?_,cu⟩
  dsimp only [gap,bank] at refgap ⊢
  linarith

end Moduli
end
end MindFormal.A641Awareness.DirectorComparison
