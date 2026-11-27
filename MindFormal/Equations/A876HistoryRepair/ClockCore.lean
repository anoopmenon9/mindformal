import MindFormal.Equations.A876HistoryRepair.ClockDynamics

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set

abbrev ClockCoreCoord := CoordinateIndex (Fin 2) 0 Unit Unit

def clockCoreIndex : ClockCoreCoord → ClockCoord
  | .inl ij => .inl ij
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr (.inl (_,b,_))) => Fin.elim0 b
  | .inr (.inr (.inr il)) => .inr (.inr (.inr il))

def clockCore (s : ClockState) : MindState (Fin 2) 0 Unit Unit := s ∘ clockCoreIndex

/-- Auxiliary coefficient field for the W/x/r projection on the plateau.
This is an analytic projection, not a replacement admitted mind. -/
def clockCoreData : MindDriftData (Fin 2) 0 Unit Unit where
  activity := clockMind.drift.activity
  transform := clockMind.drift.transform
  β := 1/2
  η := fun b ↦ Fin.elim0 b
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  drive := fun u _ _ ↦ u
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  presenceDerivative := fun _ ↦ 0
  reward := fun _ _ ↦ 0
  response := fun _ _ ↦ 0
  gain := fun _ ↦ 1

theorem clockCore_regular : PhysicalCoefficientRegularity clockCoreData := by
  refine ⟨clockMind_admission.regular.transform,?_,?_,?_,?_,?_,?_,?_,
    by norm_num [clockCoreData],by norm_num [clockCoreData],?_,?_,?_,?_⟩
  · intro q _
    exact lipschitzOnBalls_of_locallyLipschitz LipschitzWith.prod_fst.locallyLipschitz _
  · exact lipschitzOnBalls_of_locallyLipschitz (LipschitzWith.const _).locallyLipschitz _
  · exact lipschitzOnBalls_of_locallyLipschitz (LipschitzWith.const _).locallyLipschitz _
  · exact lipschitzOnBalls_of_locallyLipschitz (LipschitzWith.const _).locallyLipschitz _
  · exact lipschitzOnBalls_of_locallyLipschitz (LipschitzWith.const _).locallyLipschitz _
  · exact (LipschitzWith.const _).locallyLipschitz
  · exact lipschitzOnBalls_of_locallyLipschitz (LipschitzWith.const _).locallyLipschitz _
  · refine ⟨1,by norm_num,fun u hu _ _ v ↦ ?_⟩
    change |u| ≤ 1*(1+u+‖v‖)
    rw [abs_of_nonneg hu]
    linarith [norm_nonneg v]
  · refine ⟨0,le_rfl,fun _ _ ↦ ?_⟩
    have hz : (fun _ : Fin 0 ↦ (0:ℝ)) = 0 := by ext i; exact Fin.elim0 i
    change ‖fun _ : Fin 0 ↦ (0:ℝ)‖ ≤ _
    rw [hz,norm_zero]
    simp
  · refine ⟨0,le_rfl,fun _ ↦ ?_⟩
    have hz : (fun _ : Fin 0 ↦ (0:ℝ)) = 0 := by ext i; exact Fin.elim0 i
    change ‖fun _ : Fin 0 ↦ (0:ℝ)‖ ≤ _
    rw [hz,norm_zero]
    simp
  · exact ⟨1,by norm_num,fun _ _ ↦ by norm_num [clockCoreData]⟩

/-- No value coordinate has been held or removed from the original
equations. Its projected coefficient happens to be independent of v on
this plateau because the declared gain is constant. -/
theorem clockCore_drift (s : ClockState) (u q : Fin 2 → ℝ)
    (hp : ∀ i, plateauPresence (mindTrace s i) = 1)
    (e : Fin 2 → ℝ) (he : ∀ i, min (u i) 1 + q i = e i) :
    clockCore (assembledDrift clockMind.drift u q s) =
      assembledDrift clockCoreData e 0 (clockCore s) := by
  have hc (i : Fin 2) : clockMind.drift.presence (mindTrace s i) = 1 := hp i
  have hd (i : Fin 2) : clockMind.drift.drive (u i) (q i) (mindValue s i) = e i := he i
  have hg (z : Unit → Fin 2 → ℝ) : clockMind.drift.gain z = 1 := by
    norm_num [clockMind,EquationInstance.drift,RationalMind.toInstance,clockData]
  have hβ : clockMind.drift.β = 1/2 := by
    norm_num [clockMind,EquationInstance.drift,RationalMind.toInstance,clockData]
  have hrate : clockMind.drift.rate = fun _ ↦ 1 := by
    funext l
    norm_num [clockMind,EquationInstance.drift,RationalMind.toInstance,clockData]
  have hres (r : Unit → ℝ) : clockMind.drift.residue r = 0 := by
    norm_num [clockMind,EquationInstance.drift,RationalMind.toInstance,clockData]
  have hinput : assembledInputs clockMind.drift u q s =
      assembledInputs clockCoreData e 0 (clockCore s) := by
    funext i
    have hW : mindRelation (clockCore s) = mindRelation s := rfl
    have hx : mindActivity (clockCore s) = mindActivity s := rfl
    simp only [assembledInputs,hd,hres,clockCoreData,hW,hx]
  funext j
  rcases j with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · change assembledDrift clockMind.drift u q s (.inl (i,j)) = _
    simp only [assembledDrift,Sum.elim_inl,hc,hd,hg,hβ,clockCoreData,clockCore,
      mindTrace,mindActivity,mindRelation,Function.comp_apply,clockCoreIndex]
  · change assembledDrift clockMind.drift u q s (.inr (.inl i)) = _
    simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,hinput,clockCoreData,clockCore,
      mindActivity,Function.comp_apply,clockCoreIndex]
  · exact Fin.elim0 b
  · change assembledDrift clockMind.drift u q s (.inr (.inr (.inr (i,l)))) = _
    simp only [assembledDrift,Sum.elim_inr,hrate,clockCoreData,clockCore,
      mindActivity,mindTrace,Function.comp_apply,clockCoreIndex]

end
end MindFormal.A876HistoryRepair
