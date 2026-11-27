import MindFormal.Equations.CompanionNoisePilot.GrainPreparation
import MindFormal.Run.CompanionNoisePilot.GrainEmpty
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- Primitive constant-U preparation used only for first-win reachability.
The native feedback after the first record is retained in GrainPair. -/
structure GrainReferenceData (D : PhysicalCouplingData ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ) 1 2 Unit Unit)
    (x w : ℝ) (z : Fin 2 → ℝ) (U : ℝ) : Prop where
  data : D.data = coarseGrainData
  start : D.start.val = grainPrepared x w z
  empty_input : D.world.input (emptyHistory (Fin 1)) = fun _ _ ↦ 2 * U

def grainReference (D : PhysicalCouplingData ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ) 1 2 Unit Unit)
    {x : ℝ} (hx : 0 ≤ x) (w : ℝ) (z : Fin 2 → ℝ) (i : Fin 2) :
    C(HorizonTime ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ), CoarseGrain) :=
  AccessibleOutcome.referenceInnovation (H := (⟨1, by norm_num⟩ : ℝ≥0)) D (grainProposal x w z i)
    (grainProposal_physical hx w z i)

theorem grainReference_zero {D : PhysicalCouplingData ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ) 1 2 Unit Unit}
    {x w : ℝ} {z : Fin 2 → ℝ} {U : ℝ} (S : GrainReferenceData D x w z U)
    (hx : 0 ≤ x) (i) : grainReference D hx w z i ⟨0,by norm_num,by norm_num⟩ = 0 := by
  change grainProposal x w z i ⟨0,by norm_num,by norm_num⟩ - D.start.val -
    (∫ s in (0 : ℝ)..0, AccessibleOutcome.quietForcing (H := (⟨1, by norm_num⟩ : ℝ≥0))
      D (grainProposal x w z i) s) = 0
  rw [grainProposal_zero,S.start]
  simp

theorem grainReference_trace {D : PhysicalCouplingData ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ) 1 2 Unit Unit}
    {x w : ℝ} {z : Fin 2 → ℝ} {U : ℝ} (S : GrainReferenceData D x w z U)
    (hx : 0 ≤ x) (i t j l) : mindTrace (grainReference D hx w z i t) j l = 0 := by
  let y := grainProposal x w z i
  have hi : IntervalIntegrable (AccessibleOutcome.quietForcing (H := (⟨1, by norm_num⟩ : ℝ≥0)) D y)
      volume 0 (t : ℝ) :=
    (AccessibleOutcome.quietForcing_integrable (H := (⟨1, by norm_num⟩ : ℝ≥0))
      D y (grainProposal_physical hx w z i)).mono_set
      (by change uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 (1 : ℝ)
          rw [uIcc_of_le t.property.1,uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          exact Icc_subset_Icc_right t.property.2)
  have he := (ContinuousLinearMap.proj (.inr (.inr (.inr (j,l)))) :
    CoarseGrain →L[ℝ] ℝ).intervalIntegral_comp_comm hi
  have hz (s : ℝ) : AccessibleOutcome.quietForcing (H := (⟨1, by norm_num⟩ : ℝ≥0)) D y s
      (.inr (.inr (.inr (j,l)))) = 0 := by
    unfold AccessibleOutcome.quietForcing
    rw [S.data]
    change 1 * (2 * x - 2 * x) = 0
    ring
  change y t (.inr (.inr (.inr (j,l)))) - D.start.val (.inr (.inr (.inr (j,l)))) -
    (∫ s in (0 : ℝ)..(t : ℝ), AccessibleOutcome.quietForcing (H := (⟨1, by norm_num⟩ : ℝ≥0)) D y s)
      (.inr (.inr (.inr (j,l)))) = 0
  change (∫ s in (0 : ℝ)..(t : ℝ), AccessibleOutcome.quietForcing
      (H := (⟨1, by norm_num⟩ : ℝ≥0)) D y s (.inr (.inr (.inr (j,l))))) =
    (∫ s in (0 : ℝ)..(t : ℝ), AccessibleOutcome.quietForcing
      (H := (⟨1, by norm_num⟩ : ℝ≥0)) D y s) (.inr (.inr (.inr (j,l)))) at he
  rw [S.start,← he]
  simp only [hz,intervalIntegral.integral_zero]
  change 2 * x - 2 * x - 0 = 0
  ring

theorem grainReference_congr
    {D E : PhysicalCouplingData ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ) 1 2 Unit Unit}
    {x w : ℝ} {z : Fin 2 → ℝ} {U : ℝ}
    (S : GrainReferenceData D x w z U) (T : GrainReferenceData E x w z U)
    (hx : 0 ≤ x) (i) : grainReference D hx w z i = grainReference E hx w z i := by
  ext t c
  change (grainProposal x w z i t - D.start.val -
    ∫ s in (0 : ℝ)..(t : ℝ), AccessibleOutcome.quietForcing (H := (⟨1, by norm_num⟩ : ℝ≥0))
      D (grainProposal x w z i) s) c =
    (grainProposal x w z i t - E.start.val -
    ∫ s in (0 : ℝ)..(t : ℝ), AccessibleOutcome.quietForcing (H := (⟨1, by norm_num⟩ : ℝ≥0))
      E (grainProposal x w z i) s) c
  have hf : AccessibleOutcome.quietForcing (H := (⟨1, by norm_num⟩ : ℝ≥0))
      D (grainProposal x w z i) =
      AccessibleOutcome.quietForcing (H := (⟨1, by norm_num⟩ : ℝ≥0)) E (grainProposal x w z i) := by
    funext s
    simp only [AccessibleOutcome.quietForcing,S.data,T.data]
    exact congrArg (fun u : Fin 1 → ℝ ↦ assembledDrift coarseGrainData u 0
      ((grainProposal x w z i).IccExtend D.horizon_nonneg s))
      ((congrFun S.empty_input s).trans (congrFun T.empty_input s).symm)
  rw [S.start,T.start,hf]

theorem grain_reference_box
    {D E : PhysicalCouplingData ((⟨1, by norm_num⟩ : ℝ≥0) : ℝ) 1 2 Unit Unit}
    (h : D.data = E.data) (U B : ℝ) :
    fullBoxLipschitz D.data D.regular U B = fullBoxLipschitz E.data E.regular U B := by
  have aux : ∀ (d e : MindDriftData (Fin 1) 2 Unit Unit)
      (hd : PhysicalCoefficientRegularity d) (he : PhysicalCoefficientRegularity e),
      d = e → fullBoxLipschitz d hd U B = fullBoxLipschitz e he U B := by
    intro d e hd he h
    subst e
    rfl
  exact aux _ _ _ _ h

theorem grain_empty_score {H : ℝ} {F : PhysicalCouplingData H 2 2 Unit Unit}
    {C : PhysicalCouplingData H 1 2 Unit Unit} (P : GrainPair F C)
    (t : HorizonTime H) (i : Fin 2) :
    fineGrainReads.scores false (F.physicalPath (AccessibleOutcome.emptyClocks 2) t) i =
      grainLiftScore (C.response (AccessibleOutcome.emptyClocks 1) t) i := by
  change mindActivity (F.response (AccessibleOutcome.emptyClocks 2) t) i +
    (mindValue (F.response (AccessibleOutcome.emptyClocks 2) t) i 0 () -
      mindValue (F.response (AccessibleOutcome.emptyClocks 2) t) i 1 ()) / 2 = _
  rw [grain_empty_response P]
  fin_cases i <;> simp [grainPath,grainLiftScore,mindActivity,mindValue,
    grainSource,grainFactor] <;> ring

end
end MindFormal.CompanionNoisePilot
