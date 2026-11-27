import MindFormal.Example.A595Carried.ActiveEquation
import MindFormal.Tools.RationalExpr

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Active
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable

set_option maxHeartbeats 1000000 in
-- Reducing the nested primitive-data updates requires a larger elaboration budget.
theorem regular : PhysicalCoefficientRegularity (mind 1 0).drift := by
  let A : InstanceAdmission (mind 1 0) := admitted (by norm_num) 0
  exact canonicalPresence_regular_of_primitives _ A.regular A.presence_derivative_lipschitz

/-- The full zero-innovation comparison is obtained from the physical
solver. Its links, vector values and traces are solved simultaneously. -/
def reference : LearningReference (mind 1 0).drift horizon :=
  fullReference _ regular (fun l ↦ by rw [rate_eq]; norm_num) horizon initial
    (fun _ ↦ before) (fun _ ↦ focus) measurable_const measurable_const
    (U:=2) (by norm_num)
    (fun _ _ ↦ by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)).mpr
      intro i
      fin_cases i <;> norm_num [before])
    (fun _ _ i ↦ by fin_cases i <;> norm_num [before])
    (fun _ _ i ↦ by fin_cases i <;> norm_num [focus])

def referencePath : ℝ → State := reference.path.IccExtend horizon.coe_nonneg

theorem reference_initial : referencePath 0=initial.val := by
  change reference.path.IccExtend horizon.coe_nonneg 0=initial.val
  rw [ContinuousMap.coe_IccExtend,IccExtend_of_mem horizon.coe_nonneg _
    (show (0:ℝ)∈Icc 0 (horizon:ℝ) from ⟨le_rfl,horizon.coe_nonneg⟩)]
  exact learningReference_initial reference

theorem initial_ball_box (s : State) (h : ‖s-initial.val‖≤1/100) : s∈box := by
  have hc (c : Coord) : |s c-initial.val c|≤1/100 :=
    (norm_le_pi_norm (s-initial.val) c).trans h
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have hi := abs_le.mp (hc (.inr (.inl i)))
    change 0 ≤ s (.inr (.inl i)) ∧ s (.inr (.inl i))≤1
    fin_cases i <;> norm_num [initial] at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2]
  · intro i
    have hi := abs_le.mp (hc (.inr (.inr (.inr (i,())))))
    change 0 ≤ s (.inr (.inr (.inr (i,())))) ∧ s (.inr (.inr (.inr (i,()))))≤1
    fin_cases i <;> norm_num [initial] at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2]
  · intro i j
    have hi := abs_le.mp (hc (.inl (i,j)))
    change |s (.inl (i,j))|≤5
    fin_cases i <;> fin_cases j <;> norm_num [initial] at hi ⊢ <;>
      apply abs_le.mpr <;> constructor <;> linarith [hi.1,hi.2]
  · intro i b
    have hi := abs_le.mp (hc (.inr (.inr (.inl (i,b,())))))
    change |s (.inr (.inr (.inl (i,b,()))))|≤1
    fin_cases b <;> norm_num [initial] at hi ⊢ <;>
      apply abs_le.mpr <;> constructor <;> linarith [hi.1,hi.2]

theorem field_norm (s : State) (hs : s∈box) : ‖field s‖≤121/5 := by
  obtain ⟨hx,hW,hv,hr⟩ := field_bounds s hs
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  rintro (⟨i,j⟩ | (i | (⟨i,b,τ⟩ | ⟨i,l⟩)))
  · exact hW i j
  · exact (hx i).trans (by norm_num)
  · cases τ; exact (hv i b).trans (by norm_num)
  · cases l; exact (hr i).trans (by norm_num)

theorem reference_derivative {t : ℝ} (ht : t∈Ico 0 (horizon:ℝ)) :
    HasDerivWithinAt referencePath (field (referencePath t)) (Ici t) t := by
  have hd := learningReference_hasDerivWithinAt regular reference
    (a:=0) (b:=horizon) le_rfl le_rfl ht
    continuous_const.continuousOn continuous_const.continuousOn
  have hp : PhysicalMindState (referencePath t) := reference.physical _
  change HasDerivWithinAt referencePath
    (assembledDrift (mind 1 0).drift before focus (referencePath t)) (Ici t) t at hd
  rwa [field_eq 1 0 _ hp] at hd

theorem reference_exp : Real.exp (410*(horizon:ℝ))≤1001/1000 := by
  have h := exp_le_expUpper (y:=41/100000) (by norm_num) (by norm_num)
  have hr : (expUpper (41/100000):ℝ)≤1001/1000 := by
    norm_num [expUpper,Finset.sum_range_succ]
  have h' : Real.exp (410*(horizon:ℝ))≤(expUpper (41/100000):ℝ) := by
    convert h using 1
    norm_num [horizon]
  exact h'.trans hr

theorem reference_gronwall {t : ℝ} (ht : t∈Icc 0 (horizon:ℝ)) :
    gronwallBound 0 410 (121/5) t≤121/2050000 := by
  have h := gronwallBound_le_upper (δ:=0) (ε:=121/5) (K:=410)
    (by norm_num) (by norm_num) (by norm_num) ht reference_exp
  norm_num at h ⊢
  exact h

/-- The box is an estimate proved for this reference, not a new boundary
in its dynamics. The first-exit argument uses the complete field. -/
theorem reference_enclosure {t : ℝ} (ht : t∈Icc 0 (horizon:ℝ)) :
    ‖referencePath t-initial.val‖≤121/2050000 := by
  have h := tube_enclosure (v:=fun _ ↦ field) (x:=referencePath)
    (y:=fun _ ↦ initial.val) (y':=fun _ ↦ 0) (P:=Set.univ)
    (a:=0) (b:=horizon) (δ:=0) (ε:=121/5) (r:=1/100) (K:=410)
    (reference.path.IccExtend horizon.coe_nonneg).continuous.continuousOn
    (fun _ hs ↦ reference_derivative hs) (fun _ _ ↦ Set.mem_univ _)
    continuous_const.continuousOn (fun t _ ↦ (hasDerivAt_const t _).hasDerivWithinAt)
    (fun _ _ ↦ Set.mem_univ _)
    (fun _ _ ↦ by simpa using field_norm initial.val initial_in_box)
    (fun _ _ ↦ by
      apply LipschitzOnWith.of_dist_le_mul
      intro s hs z hz
      simpa only [dist_eq_norm,NNReal.coe_ofNat] using
        field_lipschitz s (initial_ball_box s hs.1) z (initial_ball_box z hz.1))
    (by rw [reference_initial]; simp)
    (by have h := reference_gronwall (t:=horizon) ⟨horizon.coe_nonneg,le_rfl⟩
        norm_num at h ⊢; linarith)
  have hb : ‖referencePath t-initial.val‖≤gronwallBound 0 410 (121/5) t := by
    simpa only [sub_zero,NNReal.coe_ofNat] using h t ht
  exact hb.trans (reference_gronwall ht)

theorem reference_box {t : ℝ} (ht : t∈Icc 0 (horizon:ℝ)) : referencePath t∈box :=
  initial_ball_box _ ((reference_enclosure ht).trans (by norm_num))

end
end MindFormal.A595Carried.Active
