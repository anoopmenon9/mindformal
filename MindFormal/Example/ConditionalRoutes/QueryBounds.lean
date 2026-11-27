import MindFormal.Example.ConditionalRoutes.Acquired

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-! Simultaneous-display bounds. All eleven rectified numerators remain in
the pool; both value coordinates, the native pulse and D4 residue are paid. -/
namespace MindFormal.ConditionalRoutes.Acquired
noncomputable section
open Set PageFamily
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem acquisition_numbers :
    roleLinkError parameters 1 1 relationCap 8 noiseLevel noiseLevel ready ≤ acquisitionError ∧
    roleDoseBound parameters 1 1 ready+acquisitionError < relationCap ∧
    1-parameters.activity.g+2*noiseLevel < 1 ∧
    relationCap+roleQueryChange parameters 1 queryCap queryLength (2*noiseLevel) < queryCap ∧
    acquisitionError+roleQueryChange parameters 1 queryCap queryLength (2*noiseLevel) ≤ readError := by
  norm_num [roleLinkError,roleActivityError,roleTargetError,roleRawError,roleLoss,
    roleDoseBound,roleQueryChange,roleQueryRate,parameters,PageRole.parameters,
    relationCap,queryCap,noiseLevel,ready,queryLength,acquisitionError,readError]

theorem query_sum (task : Bool) : (∑ i, queryVector task i) ≤ 4 := by
  have hc : (queryMask task).card ≤ 4 := by cases task <;> decide
  calc
    _ = ((queryMask task).card : ℝ) := by simp [queryVector]
    _ ≤ 4 := by exact_mod_cast hc

variable (z : MindState Content 2 Unit Unit) (q : Content → ℝ)
  (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ 1)
  (hr : ∀ i, mindTrace z i () ≤ 1)
  (hW : ∀ i j, |mindRelation z i j| ≤ queryCap)
  (hq : ∀ i, q i ∈ ({0,1} : Set ℝ))

include hz hx hr hW hq in
theorem query_pool (task : Bool) :
    pool parameters.activity.σ
      (assembledInputs (canonicalPresenceData (mind parameters).drift) (queryVector task) q z) ≤ 6 := by
  let J := assembledInputs (canonicalPresenceData (mind parameters).drift) (queryVector task) q z
  have he (i : Content) : |J i-queryVector task i| ≤ roleRawError parameters 1 queryCap := by
    exact (input_perturbation parameters z (queryVector task) (queryVector task) q hz hx hr hW
      (fun j ↦ by unfold queryVector; split_ifs <;> norm_num)
      (fun j ↦ by unfold queryVector; split_ifs <;> norm_num)
      (fun j ↦ by simpa using parameters.a_pos.le) hq i).trans_eq
      (by unfold roleRawError; ring)
  have hs : (∑ i, J i) ≤ 4+11*roleRawError parameters 1 queryCap := by
    calc
      _ ≤ ∑ i, (queryVector task i+roleRawError parameters 1 queryCap) :=
        Finset.sum_le_sum fun i _ ↦ by linarith [(abs_le.mp (he i)).2]
      _ = (∑ i, queryVector task i)+11*roleRawError parameters 1 queryCap := by
        rw [Finset.sum_add_distrib]; simp
      _ ≤ _ := add_le_add (query_sum task) le_rfl
  change parameters.activity.σ+∑ i, J i ≤ _
  norm_num [parameters,PageRole.parameters,roleRawError,queryCap] at hs ⊢
  linarith

include hz hx hr hW hq in
theorem displayed_target (task : Bool) (cue : Content) (hc : cue ∈ queryMask task) :
    16/100 ≤ normalizedTarget parameters.activity.σ parameters.activity.g
      (assembledInputs (canonicalPresenceData (mind parameters).drift) (queryVector task) q z) cue := by
  let J := assembledInputs (canonicalPresenceData (mind parameters).drift) (queryVector task) q z
  have he := input_perturbation parameters z (queryVector task) (queryVector task) q hz hx hr hW
    (fun j ↦ by unfold queryVector; split_ifs <;> norm_num)
    (fun j ↦ by unfold queryVector; split_ifs <;> norm_num)
    (fun j ↦ by simpa using parameters.a_pos.le) hq cue
  have hj : 1-roleRawError parameters 1 queryCap ≤ J cue := by
    have hh := (abs_le.mp he).1
    change -(11*queryCap*1+parameters.a*1+3*parameters.a+parameters.a) ≤
      J cue-queryVector task cue at hh
    rw [queryVector,ite_eq_left hc] at hh
    dsimp [roleRawError]
    linarith
  have hh := normalizedTarget_lower (g := parameters.activity.g) J cue parameters.activity.σ_pos
    (fun _ ↦ le_max_right _ _) hj (query_pool z q hz hx hr hW hq task)
  apply le_trans _ hh
  norm_num [parameters,PageRole.parameters,roleRawError,queryCap]

include hz hx hr hW hq in
theorem learned_target (task : Bool) (cue : Content)
    (hlearn : learned-readError ≤ mindRelation z endorse cue)
    (hrow : ∀ j, j ≠ cue → -readError ≤ mindRelation z endorse j)
    (hcue : 1/10 ≤ mindActivity z cue) :
    17/1000000000000 ≤ normalizedTarget parameters.activity.σ parameters.activity.g
      (assembledInputs (canonicalPresenceData (mind parameters).drift) (queryVector task) q z) endorse := by
  let J := assembledInputs (canonicalPresenceData (mind parameters).drift) (queryVector task) q z
  have hp := role_row_lower (mindRelation z endorse) (mindActivity z) cue
    (show 0 ≤ learned-readError by norm_num [learned,readError])
    (by norm_num [readError]) hlearn hcue hrow (fun j ↦ ⟨hz.1 j,hx j⟩)
  have hd := (drive_bounds parameters.a_pos.le
    (show 0 ≤ queryVector task endorse by unfold queryVector; positivity)
    (hq endorse) (mindValue z endorse)).1
  have hres := mul_nonneg parameters.a_pos.le (hz.2 endorse ())
  have hj : (learned-readError)*(1/10)-(11-1)*readError ≤ J endorse := by
    apply le_trans _ (le_max_left _ _)
    change _ ≤ drive parameters.a (queryVector task endorse) (q endorse) (mindValue z endorse)+
      parameters.a*mindTrace z endorse ()+∑ j, mindRelation z endorse j*mindActivity z j
    have hu : 0 ≤ queryVector task endorse := by unfold queryVector; positivity
    norm_num only [Nat.cast_ofNat] at hp
    linarith
  have hh := normalizedTarget_lower (g := parameters.activity.g) J endorse parameters.activity.σ_pos
    (fun _ ↦ le_max_right _ _) hj (query_pool z q hz hx hr hW hq task)
  apply le_trans _ hh
  norm_num [parameters,PageRole.parameters,learned,readError]

include hz hx hr hW hq in
theorem absent_target (task : Bool) (i : Content) (hi : i ∉ queryMask task) :
    normalizedTarget parameters.activity.σ parameters.activity.g
      (assembledInputs (canonicalPresenceData (mind parameters).drift) (queryVector task) q z) i ≤
        roleLeftTarget parameters 1 queryCap := by
  have hc : queryCue ∈ queryMask task := by cases task <;> simp [queryMask]
  apply role_left_target_upper parameters z (queryVector task) q i queryCue
    (fun he ↦ hi (he ▸ hc)) hz hx (hr i) (hW i)
    (fun j ↦ by unfold queryVector; positivity) _ (hq i) (by norm_num [queryCap])
  have hn : i ≠ queryCue := fun he ↦ hi (he ▸ hc)
  simp [queryVector,hi,roleCueInput,hn,parameters.a_pos.le]

include hz hx hr hW hq in
theorem untaught_target (task : Bool) (role : Content) (hrole : role ∉ queryMask task)
    (hsmall : ∀ j ∈ queryMask task, |mindRelation z role j| ≤ readError)
    (hoff : ∀ j, j ∉ queryMask task → mindActivity z j ≤ 1/1000000) :
    normalizedTarget parameters.activity.σ parameters.activity.g
      (assembledInputs (canonicalPresenceData (mind parameters).drift) (queryVector task) q z) role = 0 := by
  let J := assembledInputs (canonicalPresenceData (mind parameters).drift) (queryVector task) q z
  have hs : (∑ j, mindRelation z role j*mindActivity z j) ≤
      11*(readError+queryCap*(1/1000000)) := by
    calc
      _ ≤ ∑ _j : Content, (readError+queryCap*(1/1000000)) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j ∈ queryMask task
        · have hp := mul_le_mul_of_nonneg_right (abs_le.mp (hsmall j hj)).2 (hz.1 j)
          have hδ := mul_le_mul_of_nonneg_left (hx j) (by norm_num [readError] : 0 ≤ readError)
          have hpos : 0 ≤ queryCap*(1/1000000) := by norm_num [queryCap]
          linarith
        · have hp := mul_le_mul_of_nonneg_right (abs_le.mp (hW role j)).2 (hz.1 j)
          have hh := mul_le_mul_of_nonneg_left (hoff j hj) (by norm_num [queryCap] : 0 ≤ queryCap)
          linarith [show (0 : ℝ) ≤ readError by norm_num [readError]]
      _ = _ := by simp; ring
  have hd := (drive_bounds parameters.a_pos.le
    (show 0 ≤ queryVector task role by unfold queryVector; positivity)
    (hq role) (mindValue z role)).2
  have hres := mul_le_mul_of_nonneg_left (hr role) parameters.a_pos.le
  have hraw : corridorRaw (canonicalPresenceData (mind parameters).drift) (queryVector task) q z role ≤
      5*parameters.a+11*(readError+queryCap*(1/1000000)) := by
    change drive parameters.a (queryVector task role) (q role) (mindValue z role)+
      parameters.a*mindTrace z role ()+∑ j, mindRelation z role j*mindActivity z j ≤ _
    simp only [queryVector,ite_eq_right hrole] at hd ⊢
    linarith [parameters.a_pos]
  have hj : J role ≤ parameters.activity.g := by
    apply max_le _ parameters.activity.g_pos.le
    exact hraw.trans (by norm_num [parameters,PageRole.parameters,readError,queryCap])
  have hpool : (1 : ℝ) ≤ pool parameters.activity.σ J := by
    change 1 ≤ 1+∑ j, J j
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ le_max_right _ _)
  have hdiv : J role / pool parameters.activity.σ J ≤ parameters.activity.g := by
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hpool)).mpr
    exact hj.trans (by nlinarith [parameters.activity.g_pos])
  exact max_eq_right (sub_nonpos.mpr hdiv)

end
end MindFormal.ConditionalRoutes.Acquired
