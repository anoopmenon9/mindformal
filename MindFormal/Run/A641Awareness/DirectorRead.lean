import MindFormal.Run.A641Awareness.FamilyBounds
import MindFormal.Run.GivenHistoryRecords.Windows
import MindFormal.Tools.A641Awareness.ReadBrackets
import MindFormal.Tools.A641Awareness.Director

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators

def outputRead {N n : ℕ} {V Λ J : Type*} (I : EquationInstance N n V Λ J)
    (x : ℝ) (v : Fin n → V → ℝ) : ℝ :=
  I.reads.output ⟨(max x 0,v),le_max_right _ _⟩

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

theorem native_score_output (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (ω : Ω) (t : ℝ≥0) (ht : t≤ H) (i : Fin (N a)) :
    GivenHistoryRecords.score r H a ω t i=
      outputRead (r.member a) (mindActivity (r.path a t ω) i) (mindValue (r.path a t ω) i) := by
  unfold GivenHistoryRecords.score GivenHistoryRecords.nativePath
  rw [show (retractPath (processPath (r.continuous a) H ω)).IccExtend H.coe_nonneg t=
    retractPath (processPath (r.continuous a) H ω) ⟨t,t.coe_nonneg,ht⟩ from
      Set.IccExtend_val H.coe_nonneg (retractPath (processPath (r.continuous a) H ω))
        ⟨t,t.coe_nonneg,ht⟩]
  simp only [PhysicalNativeReads.scores,ContinuousMap.coe_mk,Bool.false_eq_true,ite_false,
    physicalReadState,retractPath,processPath,physicalRetract,Real.toNNReal_coe,
    mindActivity,outputRead]
  rfl

theorem outputRead_monotone {N n : ℕ} {V Λ J : Type*}
    [Fintype V] [Fintype Λ]
    (I : EquationInstance N n V Λ J) (hI : HSInstanceAdmission I) (v : Fin n → V → ℝ) :
    MonotoneOn (fun x ↦ outputRead I x v) (Ici 0) := by
  intro x hx y hy hxy
  have h := hI.output_activity_monotone v (a:=⟨x,hx⟩) (b:=⟨y,hy⟩) hxy
  change I.reads.output ⟨(x,v),_⟩≤ I.reads.output ⟨(y,v),_⟩ at h
  simpa only [outputRead,max_eq_left (show 0≤ x from hx),
    max_eq_left (show 0≤ y from hy)] using h

theorem native_score_lower (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (ω : Ω) (t : ℝ≥0) (ht : t≤ H) (i : Fin (N a))
    (hI : HSInstanceAdmission (r.member a)) {m e L : ℝ}
    (hm : 0≤ m) (he : 0≤ e) (hL : 0≤ L)
    (hx : m-e ≤  mindActivity (r.path a t ω) i)
    (lip : |outputRead (r.member a) (max (m-e) 0) (mindValue (r.path a t ω) i)-
      outputRead (r.member a) m (mindValue (r.path a t ω) i)|≤ L*|max (m-e) 0-m|) :
    outputRead (r.member a) m (mindValue (r.path a t ω) i)-L*e≤ 
      GivenHistoryRecords.score r H a ω t i := by
  rw [native_score_output r H a ω t ht i]
  simpa only [outputRead,max_assoc,max_self] using read_lower_bracket _ hm he hL hx
    (outputRead_monotone _ hI _) lip

theorem native_score_upper (r : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (ω : Ω) (t : ℝ≥0) (ht : t≤ H) (i : Fin (N a))
    (hI : HSInstanceAdmission (r.member a)) {m e L : ℝ}
    (hm : 0≤ m) (he : 0≤ e) (hL : 0≤ L)
    (hx : mindActivity (r.path a t ω) i≤ m+e)
    (lip : |outputRead (r.member a) (m+e) (mindValue (r.path a t ω) i)-
      outputRead (r.member a) m (mindValue (r.path a t ω) i)|≤ L*|m+e-m|) :
    GivenHistoryRecords.score r H a ω t i≤ 
      outputRead (r.member a) m (mindValue (r.path a t ω) i)+L*e := by
  rw [native_score_output r H a ω t ht i]
  simpa only [outputRead,max_assoc,max_self] using read_upper_bracket _ hm he hL hx
    (outputRead_monotone _ hI _) lip

end
end MindFormal.A641Awareness
