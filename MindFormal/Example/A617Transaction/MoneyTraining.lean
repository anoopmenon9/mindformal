import MindFormal.Example.ReceiptTiming.TrainingBlocks
import MindFormal.Example.ReceiptTiming.PathTube
import MindFormal.Tools.ReceiptTiming.ReferenceReflection
import MindFormal.Run.ReceiptTiming.Segments

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Transaction.Money
noncomputable section
open Set MeasureTheory ReceiptTiming Filter
open scoped NNReal Topology
attribute [local instance] Classical.decEq

/-- The acquired coefficient is the complete III training solution, from
zero. Its argument is the delivered reward, rather than a printed price. -/
theorem training_affine (η p t : ℝ) :
    trainingValue η p t=trainingValue η 1 t*p := by
  unfold trainingValue scalarSolution
  simp only [mul_one,zero_add]
  have he : (fun s ↦ Real.exp (-(∫ u in (0:ℝ)..s,trainingCoefficient η u))*
      (η*trainingC s*p))=(fun s ↦
      (Real.exp (-(∫ u in (0:ℝ)..s,trainingCoefficient η u))*(η*trainingC s))*p) := by
    funext s
    ring
  rw [he,intervalIntegral.integral_mul_const]
  ring

/-- A finite positive learned slope is obtained from a blank bank. -/
theorem finite_positive_slope : ∃ H : ℝ,0 < H ∧ 0 < trainingValue 1 1 H := by
  have hlim := trainingValue_limit (by norm_num : (0:ℝ)<1) 1
  have he : ∀ᶠ t in atTop,(1:ℝ)<trainingValue 1 1 t :=
    (tendsto_order.mp hlim).1 1 (by norm_num)
  obtain ⟨t,ht⟩ := (he.and (eventually_gt_atTop (0:ℝ))).exists
  exact ⟨t,ht.2,lt_trans (by norm_num) ht.1⟩

def delivery (p : ℝ) (d : Fin 2) : ℝ := if d=0 then p else 0

def trainingPath (H : ℝ) (p : ℝ) : C(HorizonTime H,MindState Content 2 Unit Unit) :=
  ⟨fun t ↦ trainingState b p t,
    (trainingState_continuous b (by decide) p).comp continuous_subtype_val⟩

@[simp] theorem trainingPath_zero {H : ℝ} (hH : 0 ≤ H) (p : ℝ) :
    trainingPath H p ⟨0,le_rfl,hH⟩=0 := trainingState_zero b p

theorem trainingPath_bank (H p : ℝ) (t : HorizonTime H) :
    mindValue (trainingPath H p t) b 0 ()=trainingValue 1 1 t*p := by
  simp only [trainingPath,ContinuousMap.coe_mk,trainingState,referenceState,mindValue]
  exact training_affine 1 p t

/-- A complete physical native segment, with arbitrary actual attention
history, remains close to the acquired affine bank. No mean identification
is used: all live II/III, gain, residue, pool and innovations are paid in
the full-state perturbation budget. -/
theorem acquired_training_tube {H δ p : ℝ} (hH : 0 ≤ H) (hδ : 0 < δ) :
    ∃ L : ℝ≥0,∀ ε bnd : ℝ,0 < ε → ε ≤ 1 → 0 ≤ bnd →
      ∀ (D : PhysicalCouplingData H 4 2 Unit Unit),
      D.data=(mind ε).drift → D.start.val=0 →
      (∀ t ∈ Icc 0 H,D.world.input (D.coupledHistory false).val t=factoredInput ε (delivery p) (singleCue b)) →
      ‖D.driver‖ ≤ bnd →
      2*(H*(L*(ε+2*ε^2))+bnd)*Real.exp (2*L*H) < δ →
      ∀ t : HorizonTime H,mindValue (D.coupledPath t).val b 0 () ∈
        Ioo (trainingValue 1 1 t*p-δ) (trainingValue 1 1 t*p+δ) := by
  let y := trainingPath H p
  let K := fun _ : ℝ ↦ delivery p
  let u := fun _ : ℝ ↦ singleCue b
  let M := ‖delivery p‖+‖singleCue b‖+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨L,hL⟩ := path_tube_constant hH hδ hM y K u
    (fun _ _ ↦ by dsimp [K,M]; linarith [norm_nonneg (singleCue b)])
    (fun _ _ ↦ by dsimp [u,M]; linarith [norm_nonneg (delivery p)])
  refine ⟨L,fun ε bnd hε hε1 hb D hd hz hu hw hbudget t ↦ ?_⟩
  have hx := physical_response_spec D D.coupledHistory
  rw [hd] at hx
  have hxf := physical_input_congr hH (mind ε).drift _ _ _ _ _ _ hx hu
  let q := historyPulse (D.pause true) (D.coupledHistory true).val
  have hq (s : ℝ) : ‖q s‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
    intro i
    have hh := historyPulse_binary (D.pause true) (D.coupledHistory true).val s i
    simp only [mem_insert_iff,mem_singleton_iff] at hh
    rcases hh with hh | hh <;> simp [q,hh]
  let f := fun s ↦ factoredDrift (0,delivery p,singleCue b,0,trainingState b p s)
  have hfc : Continuous f := factoredDrift_regular.continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.prodMk (continuous_const.prodMk (trainingState_continuous b (by decide) p)))))
  have hext (s : ℝ) (hs : s ∈ Icc 0 H) : y.IccExtend hH s=trainingState b p s :=
    Set.IccExtend_val hH y ⟨s,hs⟩
  have hg : IntervalIntegrable
      (fun s ↦ factoredDrift (0,K s,u s,0,y.IccExtend hH s)) volume 0 H := by
    apply (hfc.intervalIntegrable 0 H).congr
    intro s hs
    rw [uIoc_of_le hH] at hs
    change f s=factoredDrift (0,K s,u s,0,y.IccExtend hH s)
    rw [hext s ⟨hs.1.le,hs.2⟩]
  have href : reflectedForcing hH mindFloor _ hg 0 0=y := by
    apply integral_reference_reflected hH mindFloor _ hg 0 y
    · intro s
      simp only [zero_add]
      change trainingState b p s=_
      rw [trainingState_equation b (by decide) p s]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le s.property.1] at hv
      dsimp only
      rw [hext v ⟨hv.1,hv.2.trans s.property.2⟩]
      rfl
    · intro s c hc
      rcases c with ij | (i | (iba | il))
      · simp [mindFloor] at hc
      · change 0 ≤ (if i=b then trainingX s else 0)
        split_ifs
        · exact (trainingX_bounds s.property.1).1
        · exact le_rfl
      · simp [mindFloor] at hc
      · simp [mindFloor] at hc
  have hh := hL ε 0 bnd hε hε1 le_rfl hb K u q D.start.val D.driver
    (D.response D.coupledHistory) hxf
    (fun _ _ ↦ by dsimp [K,M]; linarith [norm_nonneg (singleCue b)])
    (fun _ _ ↦ by dsimp [u,M]; linarith [norm_nonneg (delivery p)])
    (fun s _ ↦ hq s) (Filter.Eventually.of_forall (fun _ _ ↦ by
      simp only [sub_self,norm_zero,zero_add,add_zero]
      positivity))
    0 hg href (trainingPath_zero hH p) (by rw [hz,sub_self,norm_zero]; exact hδ) hw
    (by simpa only [hz,sub_self,norm_zero,zero_add,add_zero] using hbudget) t
  have hi := (norm_le_pi_norm
    ((D.response D.coupledHistory) t-y t) (.inr (.inr (.inl (b,0,()))))).trans_lt hh
  have hbank := trainingPath_bank H p t
  change |mindValue (D.coupledPath t).val b 0 ()-mindValue (y t) b 0 ()| < δ at hi
  rw [hbank] at hi
  exact ⟨by linarith [(abs_lt.mp hi).1],by linarith [(abs_lt.mp hi).2]⟩

end
end MindFormal.A617Transaction.Money
