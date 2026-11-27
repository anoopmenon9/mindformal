import MindTag
import MindFormal.Run.A641Awareness.FamilyBounds
import MindFormal.Chapters.Ch19.MeaningGroup

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld Awareness
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

namespace CompleteRecognition
variable (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

def margin (bar : A → ℝ) (t : ℝ≥0) (ω : Ω) (a : A) (i : Fin (N a)) : ℝ :=
  mindActivity (E.observed.path a t ω) i-bar a

omit [Nonempty A] in
theorem continuous_margin (bar : A → ℝ) (ω : Ω) (a : A) (i : Fin (N a)) :
    Continuous (fun t ↦ margin E bar t ω a i) := by
  exact ((continuous_apply _).comp (E.observed.continuous a ω)).sub continuous_const

omit [Nonempty A] in
theorem continuous_guard (bar : A → ℝ) (ω : Ω) (role : Role) (a : A) (cue i : Fin (N a)) :
    Continuous (fun t ↦ roleGuard role cue (margin E bar t ω a) i) := by
  cases role
  · exact continuous_margin E bar ω a cue
  · exact continuous_margin E bar ω a i
  · exact (continuous_margin E bar ω a cue).min (continuous_margin E bar ω a i)

def anyTime (bar : A → ℝ) (role : Role) (cue : (a : A) → Fin (N a))
    (carriers : (a : A) → Finset (Fin (N a))) : Ω → WithTop ℝ≥0 :=
  nativeTime (fun t ω (p : (a : A) × roleCarriers role (cue a) (carriers a)) ↦
    roleGuard role (cue p.1) (margin E bar t ω p.1) p.2) (fun _ ↦ 0)

def allTime (bar : A → ℝ) (role : Role) (cue : (a : A) → Fin (N a))
    (carriers : (a : A) → Finset (Fin (N a))) : Ω → WithTop ℝ≥0 :=
  nativeTime (fun t ω (choice : (a : A) → roleCarriers role (cue a) (carriers a)) ↦
    Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ roleGuard role (cue a) (margin E bar t ω a) (choice a))) (fun _ ↦ 0)

omit [Nonempty A] in
theorem anyTime_le_iff (bar : A → ℝ) (role : Role) (cue : (a : A) → Fin (N a))
    (carriers : (a : A) → Finset (Fin (N a))) (ω : Ω) (H : ℝ≥0) :
    anyTime E bar role cue carriers ω ≤ H ↔ ∃ t ≤ H,∃ a,
      (0 : WithBot ℝ) ≤ roleMargin role (cue a) (carriers a) (margin E bar t ω a) := by
  unfold anyTime
  rw [nativeTime_le_iff (fun p : (a : A) × roleCarriers role (cue a) (carriers a) ↦
    continuous_guard E bar ω role p.1 (cue p.1) p.2) H]
  simp only [zero_le,true_and,Sigma.exists,Subtype.exists,roleMargin,
    carrierMargin_nonneg,exists_prop]

theorem allTime_le_iff (bar : A → ℝ) (role : Role) (cue : (a : A) → Fin (N a))
    (carriers : (a : A) → Finset (Fin (N a))) (ω : Ω) (H : ℝ≥0) :
    allTime E bar role cue carriers ω ≤ H ↔ ∃ t ≤ H,∀ a,
      (0 : WithBot ℝ) ≤ roleMargin role (cue a) (carriers a) (margin E bar t ω a) := by
  classical
  unfold allTime
  rw [nativeTime_le_iff (fun choice : (a : A) → roleCarriers role (cue a) (carriers a) ↦
    Continuous.finset_inf'_apply Finset.univ_nonempty (fun a _ ↦
      continuous_guard E bar ω role a (cue a) (choice a))) H]
  simp only [zero_le,true_and,Finset.le_inf'_iff,Finset.mem_univ,forall_const,
    roleMargin,carrierMargin_nonneg]
  constructor
  · rintro ⟨t,ht,choice,hc⟩
    exact ⟨t,ht,fun a ↦ ⟨choice a,(choice a).property,hc a⟩⟩
  · rintro ⟨t,ht,h⟩
    choose i hi hm using h
    exact ⟨t,ht,(fun a ↦ ⟨i a,hi a⟩),hm⟩

end CompleteRecognition

/-- The complete coupled/isolated finite certificate for both valid
recognition comparisons. Each protocol is an arbitrary supplied native
continuation with its own pool, writers, modes, original noises and causal
returns. The primitive bounds give one computed all-coordinate event;
the common enclosure is charged once. The recognized role requires cue
and a valid meaning carrier concurrently in each qualifying member.
The isolated upper margins stay strictly negative at every earlier time,
so their earliest entry is strictly after the coupled deadline. -/
@[clause "23.10" 37 38]
theorem result_23_10_recognition_L645 [Finite J]
    (E : Bool → CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (H : ℝ≥0) (bar : A → ℝ)
    (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a)))
    (D : ActivityFamilyBounds (fun p : Bool × ((a : A) × Fin (N a)) ↦ E p.1)
      (fun p ↦ p.2.1) (fun p ↦ p.2.2) H) :
    ∃ good : Set Ω,MeasurableSet good ∧ good ⊆ D.enclosure ∧
      1-D.price ≤ μ.real good ∧ ∀ ω ∈ good,∀ t ≤ H,
      (∀ s ≤ t,∀ a,roleMargin .recognized (cue a) (carriers a)
        (fun i ↦ D.hi ω s (true,⟨a,i⟩)-bar a) < (0 : WithBot ℝ)) →
      ((∀ a,(0 : WithBot ℝ) ≤ roleMargin .recognized (cue a) (carriers a)
        (fun i ↦ D.lo ω t (false,⟨a,i⟩)-bar a)) →
        CompleteRecognition.allTime (E false) bar .recognized cue carriers ω ≤ t ∧
        (t : WithTop ℝ≥0) < CompleteRecognition.anyTime (E true) bar .recognized cue carriers ω) ∧
      ((∃ a,(0 : WithBot ℝ) ≤ roleMargin .recognized (cue a) (carriers a)
        (fun i ↦ D.lo ω t (false,⟨a,i⟩)-bar a)) →
        CompleteRecognition.anyTime (E false) bar .recognized cue carriers ω ≤ t ∧
        (t : WithTop ℝ≥0) < CompleteRecognition.anyTime (E true) bar .recognized cue carriers ω) := by
  obtain ⟨good,hm,he,hp,hg⟩ := D.certificate
  refine ⟨good,hm,he,hp,?_⟩
  intro ω hω t ht habs
  have hiso : (t : WithTop ℝ≥0) <
      CompleteRecognition.anyTime (E true) bar .recognized cue carriers ω := by
    apply lt_of_not_ge
    intro hn
    obtain ⟨s,hs,a,ha⟩ := (CompleteRecognition.anyTime_le_iff
      (E true) bar .recognized cue carriers ω t).mp hn
    apply not_le_of_gt (habs s hs a)
    apply role_present_mono .recognized (cue a) (carriers a) _ ha
    intro i hi
    have hbound := (hg ω hω (true,⟨a,i⟩) s (hs.trans ht)).2
    change 0 ≤ D.hi ω s (true,⟨a,i⟩)-bar a
    change 0 ≤ mindActivity ((E true).observed.path a s ω) i-bar a at hi
    linarith
  have hcoupled (a : A) :
      (0 : WithBot ℝ) ≤ roleMargin .recognized (cue a) (carriers a)
        (fun i ↦ D.lo ω t (false,⟨a,i⟩)-bar a) →
      (0 : WithBot ℝ) ≤ roleMargin .recognized (cue a) (carriers a)
        (CompleteRecognition.margin (E false) bar t ω a) := by
    apply role_present_mono
    intro i hi
    have hbound := (hg ω hω (false,⟨a,i⟩) t ht).1
    change 0 ≤ mindActivity ((E false).observed.path a t ω) i-bar a
    linarith
  constructor
  · intro h
    exact ⟨(CompleteRecognition.allTime_le_iff (E false) bar .recognized cue carriers ω t).mpr
      ⟨t,le_rfl,fun a ↦ hcoupled a (h a)⟩,hiso⟩
  · rintro ⟨a,h⟩
    exact ⟨(CompleteRecognition.anyTime_le_iff (E false) bar .recognized cue carriers ω t).mpr
      ⟨t,le_rfl,a,hcoupled a h⟩,hiso⟩

end
end MindFormal.A641Awareness
