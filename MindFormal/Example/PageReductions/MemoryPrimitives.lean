import MindFormal.Example.PageRun
import MindFormal.Run.RestartedExcursion
set_option linter.style.header false

/-! 25.1 part 6: the single-content, equal-delivery, shared-value-noise
prepared memory. All modifications of PG1.6 are the source's named choices. -/
namespace MindFormal.PageReductions.Memory
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := PageFamily.Coord 1

/-- The same primary delivery reaches both value kinds. -/
def delivery : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi fun _ ↦ LinearMap.proj 0

/-- PG1.6's nonconstant gain and value-sensitive drive with the part 6 constants. -/
def parameters (s : ℝ) (hs : 0 < s) : PageFamily.Parameters 1 where
  activity := ⟨1, 1, 1/10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  a := 1/100
  m := 1/100
  s := s
  rate := 1
  β := 1/2
  awareness := 0
  attention := 0
  action := 0
  pause := fun _ ↦ 1
  outputs := fun _ ↦ true
  saturated := true
  κ := delivery
  a_pos := by norm_num
  m_pos := by norm_num
  s_pos := hs
  rate_pos := by norm_num
  β_pos := by norm_num
  β_lt_one := by norm_num
  awareness_nonneg := le_rfl
  attention_nonneg := le_rfl
  action_nonneg := le_rfl
  pause_pos := fun _ ↦ by norm_num
  κ_nonnegative := fun u hu _ ↦ hu 0

/-- Both value terms enter with the same sign; the bit is read from the
complete state, not from this deliberately bit-independent output score. -/
def score (z : ℝ × PageFamily.Values) : ℝ :=
  1 + z.1 + (1/100) * (Real.tanh (z.2 0 ()) + Real.tanh (z.2 1 ()))

/-- Global regularity of the source's symmetric score. -/
theorem score_lipschitz : LipschitzWith (102/100) score := by
  have hp (b : Fin 2) : LipschitzWith 1 (fun z : ℝ × PageFamily.Values ↦ z.2 b ()) := by
    have h₁ := (LipschitzWith.eval b).comp
      (LipschitzWith.prod_snd (α := ℝ) (β := PageFamily.Values))
    have h₂ := (LipschitzWith.eval ()).comp h₁
    simpa [Function.comp_def] using h₂
  have hv (b : Fin 2) : LipschitzWith 1 (fun z : ℝ × PageFamily.Values ↦
      Real.tanh (z.2 b ())) := by
    simpa [Function.comp_def] using Saturation.tanh_lipschitz.comp (hp b)
  have hm := (lipschitzWith_smul (β := ℝ) (1/100 : ℝ)).comp ((hv 0).add (hv 1))
  convert ((LipschitzWith.const (1 : ℝ)).add
    (LipschitzWith.prod_fst (β := PageFamily.Values))).add hm using 1
  · ext
    norm_num
  · rfl


/-- All physical states have strictly positive score, with the printed .98 margin. -/
theorem score_lower (z : NativeReadState 2 Unit) : 98/100 < score z.val := by
  have h0 := Real.abs_tanh_lt_one (z.val.2 0 ())
  have h1 := Real.abs_tanh_lt_one (z.val.2 1 ())
  have hx := z.property
  dsimp [score]
  nlinarith [neg_abs_le (Real.tanh (z.val.2 0 ())),
    neg_abs_le (Real.tanh (z.val.2 1 ()))]

/-- Both value elements are monotone increasing in this symmetric read. -/
theorem score_value_mono :
    ReadValueMonotone (fun z : NativeReadState 2 Unit ↦ score z.val) := by
  intro b t
  left
  intro x v r u hru
  have h := Saturation.tanh_strictMono.monotone hru
  cases t
  fin_cases b <;> simp [score] <;> linarith

/-- The two value rows use the same source; activity and relation keep
separate positive sources. The covariance is singular, as C2 permits. -/
def source (c : Coord) : Coord := match c with
  | .inr (.inr (.inl (i,_,t))) => .inr (.inr (.inl (i,0,t)))
  | c => c

def matrix (s : ℝ) (c j : Coord) : ℝ := match c with
  | .inr (.inr (.inr _)) => 0
  | _ => if j = source c then s else 0

/-- The prepared-memory instance has equal positive rates, equal delivery,
nonconstant gain, both value-sensitive drive terms, and the source's native reads. -/
def mind (s : ℝ) (hs : 0 < s) : EquationInstance 1 2 Unit Unit Coord :=
  { PageFamily.mind (parameters s hs) with
    η := fun _ ↦ 1
    reads := {
      attention := ⟨fun z ↦ score z.val, score_lipschitz.continuous.comp continuous_subtype_val⟩
      output := ⟨fun z ↦ score z.val, score_lipschitz.continuous.comp continuous_subtype_val⟩
      outputs := fun _ ↦ true
      awarenessBar := 0
      attentionBar := 0
      actionBar := 0 }
    amplitude := fun _ ↦ matrix s }

/-- Every primitive admission field is verified. In particular every required
scalar row has positive loading, despite exact cancellation in the value difference. -/
theorem admission (s : ℝ) (hs : 0 < s) : InstanceAdmission (mind s hs) := by
  have hreg : LocallyLipschitz (fun z : NativeReadState 2 Unit ↦ score z.val) :=
    score_lipschitz.locallyLipschitz.comp (LipschitzWith.subtype_val _).locallyLipschitz
  have hg : ∃ K : ℝ, 0 ≤ K ∧ ∀ z : NativeReadState 2 Unit,
      |score z.val| ≤ K * (1 + ‖z.val‖) := by
    refine ⟨2, by norm_num, fun z ↦ ?_⟩
    have h := score_lipschitz.norm_sub_le z.val 0
    have hz : score 0 = 1 := by norm_num [score]
    rw [hz] at h
    have hh := (abs_add_le (score z.val - 1) 1)
    rw [sub_add_cancel] at hh
    norm_num at h hh
    nlinarith [norm_nonneg z.val]
  refine { PageFamily.admission (parameters s hs) with
    learning_positive := fun _ ↦ by norm_num [mind]
    regular := { PageFamily.regular (parameters s hs) with }
    attention_bounded_lipschitz := fun _ _ ↦
      ⟨102/100, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦
        score_lipschitz.dist_le_mul x.val y.val⟩
    output_bounded_lipschitz := fun _ _ ↦
      ⟨102/100, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦
        score_lipschitz.dist_le_mul x.val y.val⟩
    attention_lipschitz := hreg
    output_lipschitz := hreg
    attention_growth := hg
    output_growth := hg
    attention_activity_monotone := ?_
    output_activity_monotone := ?_
    attention_value_monotone := score_value_mono
    output_value_monotone := score_value_mono
    amplitude_lipschitz := fun _ _ ↦ ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩
    amplitude_growth := primitiveGrowth_of_lipschitz (LipschitzWith.const _) _
    activity_amplitude_bounded := ?_
    activity_noise_present := ?_
    relation_noise_present := ?_
    value_noise_present := ?_
    trace_noise_zero := fun _ _ _ _ ↦ rfl }
  · intro v x y hxy
    change 1 + (x : ℝ) + _ ≤ 1 + (y : ℝ) + _
    linarith
  · intro v x y hxy
    change 1 + (x : ℝ) + _ ≤ 1 + (y : ℝ) + _
    linarith
  · refine ⟨s, fun z _ i ↦ (pi_norm_le_iff_of_nonneg hs.le).mpr fun j ↦ ?_⟩
    change ‖if j = Sum.inr (Sum.inl i) then s else 0‖ ≤ s
    split_ifs <;> simp [abs_of_pos hs, hs.le]
  · intro z _ i h
    have hh := congrFun h (.inr (.inl i))
    exact hs.ne' (by simpa [mind, matrix, source] using hh)
  · intro z _ i j h
    have hh := congrFun h (.inl (i,j))
    exact hs.ne' (by simpa [mind, matrix, source] using hh)
  · intro z _ i t h
    have hh := congrFun (congrFun h 0) (.inr (.inr (.inl (i,0,t))))
    exact hs.ne' (by simpa [mind, matrix, source] using hh)

/-- Every nontrace row has the same strictly positive scalar amplitude;
its source can coincide with another row's source. -/
theorem row_positive (s : ℝ) (hs : 0 < s) :
    (∀ i, 0 < (mind s hs).amplitude 0 (.inr (.inl i)) (.inr (.inl i))) ∧
    (∀ i j, 0 < (mind s hs).amplitude 0 (.inl (i,j)) (.inl (i,j))) ∧
    (∀ i b t, 0 < (mind s hs).amplitude 0 (.inr (.inr (.inl (i,b,t))))
      (.inr (.inr (.inl (i,0,t))))) := by
  simp only [mind, matrix, source, ↓reduceIte]
  exact ⟨fun _ ↦ hs, fun _ _ ↦ hs, fun _ _ _ ↦ hs⟩

def constantNoise (s : ℝ) (hs : 0 < s) : ConstantInstanceNoise (mind s hs) :=
  ⟨matrix s, fun _ ↦ rfl⟩

end
end MindFormal.PageReductions.Memory
