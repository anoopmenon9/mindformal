import MindFormal.Example.ChanceControls.Experiment
import MindFormal.Equations.TargetLipschitz
set_option linter.style.header false

/-! PC1.8's full raw-input and pool error. The reference keeps the
moving contrast activities in both position columns. Every other learned
entry, native pulse, residue and causal return is charged explicitly. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set MeasureTheory Protocol
open scoped NNReal BigOperators

def idealInputs (z : Preparation) (u : Content → ℝ)
    (s : MindState Content 2 Unit Unit) (i : Content) : ℝ :=
  u i + if i=0 then chi z*mindActivity s 2 else if i=1 then chi z*mindActivity s 3 else 0

theorem ideal_nonnegative (z : Preparation) (u : Content → ℝ)
    (s : MindState Content 2 Unit Unit) (hu : 0 ≤ u) (hs : PhysicalMindState s)
    (i : Content) : 0 ≤ idealInputs z u s i := by
  unfold idealInputs
  split_ifs
  · exact add_nonneg (hu i) (mul_nonneg (chi_bounds z).1 (hs.1 2))
  · exact add_nonneg (hu i) (mul_nonneg (chi_bounds z).1 (hs.1 3))
  · simpa only [add_zero, Pi.zero_apply] using hu i

theorem prediction_start (z : Preparation) (s : MindState Content 2 Unit Unit)
    (i : Content) : (∑ j, mindRelation (start z).val i j*mindActivity s j) =
      if i=0 then chi z*mindActivity s 2 else if i=1 then chi z*mindActivity s 3 else 0 := by
  simp only [(start_arrays z).2.1]
  fin_cases i <;> norm_num [Fin.sum_univ_succ, Content]

theorem inputs_eq (s : MindState Content 2 Unit Unit) (u q : Content → ℝ) (i : Content) :
    assembledInputs mind.drift u q s i = max
      (u i+small*q i+small*mindTrace s i ()+∑ j, mindRelation s i j*mindActivity s j) 0 := by
  norm_num [assembledInputs, rawInput, mind, data, RationalMind.toInstance,
    EquationInstance.drift, positivePartTransform, oneContentDriftData, small]

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (z : Preparation) (p : Plan) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG z p) ω

theorem run_input_error (hω : GoodRun G hG z p ω) {t : ℝ} (ht : 0 ≤ t) (i : Content) :
    |(R).input t i-displayed p t i| ≤ 53*small := by
  have he := constructed_input_formula (experiment G hG z p).own.data.toPhysicalNoiseData
    t.toNNReal ω
  rw [ite_eq_left hω.1] at he
  have hb := input_error z p ((t.toNNReal : ℝ),
    actionPast t.toNNReal (((R).toFinite t.toNNReal).coupledHistory false).val) i
  change (R).input t.toNNReal = inputRead z p ((t.toNNReal : ℝ),
    actionPast t.toNNReal (((R).toFinite t.toNNReal).coupledHistory false).val) at he
  rw [← he] at hb
  simpa only [Real.coe_toNNReal t ht] using hb

theorem raw_error (hω : GoodRun G hG z p ω) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) horizon) (i : Content) :
    |(R).J t i-idealInputs z (displayed p t) ((R).state t) i| ≤ 1/10^14 := by
  have hs := (hω.2 t ht).1
  obtain ⟨hphys, hx, hr, _, _⟩ := box_arrays hs
  have hp : |(∑ j, mindRelation ((R).state t) i j*mindActivity ((R).state t) j)-
      ∑ j, mindRelation (start z).val i j*mindActivity ((R).state t) j| ≤ 8*radiusW := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, |mindRelation ((R).state t) i j*mindActivity ((R).state t) j-
          mindRelation (start z).val i j*mindActivity ((R).state t) j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Content, radiusW*1 := Finset.sum_le_sum fun j _ ↦ by
        rw [← sub_mul, abs_mul]
        exact mul_le_mul (hs.2.2.1 i j) (hx j) (abs_nonneg _) (by norm_num [radiusW])
      _ = 8*radiusW := by norm_num [Content]
  have hq : |(R).pulse t i| ≤ 1 := by
    rcases (R).pulse_mem t i with h | h <;> simp_all
  have hraw : |((R).input t i-displayed p t i)+small*(R).pulse t i+
      small*mindTrace ((R).state t) i ()+
      ((∑ j, mindRelation ((R).state t) i j*mindActivity ((R).state t) j)-
        ∑ j, mindRelation (start z).val i j*mindActivity ((R).state t) j)| ≤ 1/10^14 := by
    calc
      _ ≤ (|(R).input t i-displayed p t i|+|small*(R).pulse t i|)+
          |small*mindTrace ((R).state t) i ()|+
          |(∑ j, mindRelation ((R).state t) i j*mindActivity ((R).state t) j)-
            ∑ j, mindRelation (start z).val i j*mindActivity ((R).state t) j| := by
        exact (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ (53*small+small*1)+small*1+8*radiusW := by
        simp only [abs_mul, abs_of_nonneg small_pos.le]
        exact add_le_add (add_le_add (add_le_add (run_input_error G hG z p ω hω ht.1 i)
          (mul_le_mul_of_nonneg_left hq small_pos.le))
          (mul_le_mul_of_nonneg_left (hr i) small_pos.le)) hp
      _ ≤ _ := by norm_num [radiusW, small, smallQ]
  change |assembledInputs mind.drift ((R).input t) ((R).pulse t) ((R).state t) i-
    idealInputs z (displayed p t) ((R).state t) i| ≤ _
  rw [inputs_eq, ← max_eq_left (ideal_nonnegative z (displayed p t) ((R).state t)
    (fun j ↦ (displayed_bounds p t j).1) hphys i)]
  apply (abs_max_sub_max_le_abs _ _ 0).trans
  convert hraw using 1
  congr 1
  rw [prediction_start]
  dsimp only [idealInputs]
  ring

theorem target_error (hω : GoodRun G hG z p ω) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) horizon) (i : Content) :
    |(R).target i t-normalizedTarget (3/5) (1/10)
      (idealInputs z (displayed p t) ((R).state t)) i| ≤ 1/10^12 := by
  have h := normalizedTarget_lipschitz (g := 1/10) (by norm_num : (0 : ℝ) < 3/5)
    ((R).J t) (idealInputs z (displayed p t) ((R).state t))
    (fun _ ↦ (R).data.transform.nonneg _)
    (ideal_nonnegative z (displayed p t) ((R).state t)
      (fun j ↦ (displayed_bounds p t j).1) ((R).realPath t).property) i
  have hs : (∑ j, |(R).J t j-idealInputs z (displayed p t) ((R).state t) j|) ≤
      8/(10^14 : ℝ) := by
    calc
      _ ≤ ∑ _ : Content, (1/(10^14 : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ raw_error G hG z p ω hω ht j
      _ = _ := by norm_num [Content]
  have hσ : (R).data.activity.σ = 3/5 := by
    change mind.activity.σ = 3/5
    norm_num [mind, data, RationalMind.toInstance]
  have hg : (R).data.activity.g = 1/10 := by
    change mind.activity.g = 1/10
    norm_num [mind, data, RationalMind.toInstance]
  change |normalizedTarget (R).data.activity.σ (R).data.activity.g ((R).J t) i -
    normalizedTarget (3/5) (1/10) (idealInputs z (displayed p t) ((R).state t)) i| ≤ _
  rw [hσ, hg]
  exact h.trans ((mul_le_mul_of_nonneg_left hs (by norm_num)).trans (by norm_num))

end
end MindFormal.ChanceControls.Native
