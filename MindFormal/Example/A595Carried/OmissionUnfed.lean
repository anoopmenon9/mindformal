import MindFormal.Example.A595Carried.OmissionIntegral
import MindFormal.Tools.A595Carried.HomogeneousIntegral

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

namespace Unfed
variable {N : ℕ}

def selected (l : Fin N) : Coord N → Bool
  | .inl (i,j) => decide (i=l ∨ j=l)
  | .inr (.inl i) => decide (i=l)
  | .inr (.inr (.inl _)) => false
  | .inr (.inr (.inr (i,_))) => decide (i=l)

def part (l : Fin N) : State N →L[ℝ] State N := ContinuousLinearMap.pi fun c ↦
  if selected l c then ContinuousLinearMap.proj c else 0

theorem part_apply (l : Fin N) (s : State N) (c : Coord N) :
    part l s c = if selected l c then s c else 0 := by
  simp [part]
  split_ifs <;> rfl

theorem part_norm (l : Fin N) (s : State N) : ‖part l s‖ ≤ ‖s‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg s)).mpr
  intro c
  rw [Real.norm_eq_abs,part_apply]
  split_ifs
  · exact norm_le_pi_norm s c
  · simp

def erase (l : Fin N) (s : State N) : State N := s-part l s

theorem erase_apply (l : Fin N) (s : State N) (c : Coord N) :
    erase l s c = if selected l c then 0 else s c := by
  simp only [erase,Pi.sub_apply,part_apply]
  split_ifs <;> simp

theorem erase_norm (l : Fin N) (s : State N) : ‖erase l s‖ ≤ ‖s‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg s)).mpr
  intro c
  rw [Real.norm_eq_abs,erase_apply]
  split_ifs
  · simp
  · exact norm_le_pi_norm s c

theorem erase_trace (l : Fin N) (s : State N)
    (hs : ∀ i k, 0 ≤ mindTrace s i k) : ∀ i k, 0 ≤ mindTrace (erase l s) i k := by
  intro i k
  change 0 ≤ erase l s (.inr (.inr (.inr (i,k))))
  rw [erase_apply]
  split_ifs
  · rfl
  · exact hs i k

/-- An unfed content has an invariant zero row, column, activity and
trace. The rest of the pool and all value coordinates remain unrestricted. -/
theorem erased_field (P : Parameters) (l : Fin N) (s : State N) (u : Fin N → ℝ)
    (hu : u l = 0) : part l (assembledDrift (neutralData N P) u 0 (erase l s))=0 := by
  funext c
  rw [part_apply]
  rcases c with ⟨i,j⟩ | (i | (iba | ⟨i,k⟩))
  · by_cases hi : i=l
    · subst i
      simp [selected,neutral_relation,mindTrace,mindActivity,mindRelation,erase_apply,hu]
    · by_cases hj : j=l
      · subst j
        simp [selected,neutral_relation,mindTrace,mindActivity,mindRelation,erase_apply,hi]
      · simp [selected,hi,hj]
  · by_cases hi : i=l
    · subst i
      simp [selected,assembledDrift,neutralData,canonicalPresenceData,EquationInstance.drift,
        mind,activity,CoholdingExample.mind,RationalMind.toInstance,CoholdingExample.rationalData,
        normalizedTarget,assembledInputs,rawInput,positivePartTransform,oneContentDriftData,
        mindActivity,mindRelation,mindTrace,erase_apply,hu,max_eq_right (neg_nonpos.mpr (sq_nonneg P.m))]
    · simp [selected,hi]
  · simp [selected]
  · by_cases hi : i=l
    · subst i
      simp [selected,assembledDrift,neutralData,canonicalPresenceData,EquationInstance.drift,
        mind,CoholdingExample.mind,RationalMind.toInstance,CoholdingExample.rationalData,
        mindActivity,mindTrace,erase_apply,base]
    · simp [selected,hi]

theorem reference_zero (P : Parameters) (D : Display N) (H : ℝ≥0) (l : Fin N)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, D.input t l = 0)
    (hbox : ∀ t ∈ Icc (0 : ℝ) H, ‖(reference P D).state t‖ ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) H,part l ((reference P D).state t)=0 := by
  let G := reference P D
  let F : ℝ → State N := fun t ↦ assembledDrift (neutralData N P) (D.input t) 0 (G.state t)
  let L : ℝ := fullBoxLipschitz G.data G.regular 1 1
  have hF : IntervalIntegrable F volume 0 H := by
    have hi := physicalGlobal_drift_integrable G H H.coe_nonneg
    apply hi.congr
    intro t ht
    rw [uIoc_of_le H.coe_nonneg] at ht
    dsimp only [F,G]
    rw [reference_input P D ht.1.le,reference_pulse P D t ht.1.le]
    rfl
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
      part l (G.state t)=∫ s in (0 : ℝ)..t,part l (F s) := by
    have hi := hF.mono_set (by
      rw [uIcc_of_le ht.1,uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl ht.2)
    rw [(part l).intervalIntegral_comp_comm hi]
    exact congrArg (part l) (reference_integral P D ht.1)
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
      ‖part l (F t)‖ ≤ L*‖part l (G.state t)‖ := by
    have hinput : ‖D.input t‖ ≤ 1 := D.program.bounded (t,emptyHistory (Fin N))
    have hs := hbox t ht
    have her := (erase_norm l (G.state t)).trans hs
    have hh := physicalDrift_box_difference G.data G.regular
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
      (D.input t) 0 (D.input t) 0 (G.state t) (erase l (G.state t))
      hinput (by simp) hs hinput (by simp) her
      (fun i ↦ (D.bounds t i).1) (fun i ↦ (D.bounds t i).1)
      (by intro i; simp) (by intro i; simp)
      (G.realPath t).property.2 (erase_trace l (G.state t) (G.realPath t).property.2)
    have hp := part_norm l (F t-assembledDrift G.data (D.input t) 0 (erase l (G.state t)))
    have hd : G.data=neutralData N P := rfl
    rw [map_sub,hd,erased_field P l _ _ (hu t ht),sub_zero] at hp
    have hid : G.state t-erase l (G.state t)=part l (G.state t) := by simp [erase]
    rw [hid] at hh
    exact hp.trans (by simpa only [sub_self,norm_zero,zero_add,L,F,hd] using hh)
  apply homogeneous_integral_zero (c := L)
    ((part l).continuous.comp G.state.continuous) (show 0 ≤ L from NNReal.coe_nonneg _)
    ⟨(part l).integrable_comp hF.1,(part l).integrable_comp hF.2⟩ he hb

end Unfed
end
end MindFormal.A595Carried.Omission
