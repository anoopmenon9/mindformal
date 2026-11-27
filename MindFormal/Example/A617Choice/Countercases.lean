import MindFormal.Example.A617Choice.Native

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.DescriptionFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def entered {N : ℕ} (x r : Fin N → ℝ) (v : Fin N → Values)
    (hx : 0 ≤ x) (hr : 0 ≤ r) : PhysicalState N 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl _ => 0
    | .inr (.inl i) => x i
    | .inr (.inr (.inl (i, b, _))) => v i b ()
    | .inr (.inr (.inr (i, _))) => r i,
    ⟨fun i ↦ hx i, fun i _ ↦ hr i⟩⟩

def weight (convex : Bool) (χ p : ℝ) : ℝ :=
  presence convex (fun _ ↦ χ * p) / presence convex (fun _ ↦ χ)

theorem opposite_distortions {χ p : ℝ} (hχ : 0 < χ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    weight false χ p = p * (1 + χ) / (1 + χ * p) ∧
    weight true χ p = p ^ 2 * (1 + χ) / (1 + χ * p) ∧
    p < weight false χ p ∧ weight true χ p < p := by
  have hp0 : 0 < p := hp.1
  have hd : 0 < 1 + χ * p := by positivity
  have hd' : 0 < 1 + χ := by positivity
  have h1 : weight false χ p = p * (1 + χ) / (1 + χ * p) := by
    dsimp [weight, presence, Saturation.ratio]
    field_simp [hχ.ne', hd.ne', hd'.ne']
  have h2 : weight true χ p = p ^ 2 * (1 + χ) / (1 + χ * p) := by
    dsimp [weight]
    rw [(presence_formula _ (fun _ ↦ (mul_pos hχ hp.1).le)).2,
      (presence_formula _ (fun _ ↦ hχ.le)).2]
    field_simp [hχ.ne', hd.ne', hd'.ne']
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1, lt_div_iff₀ hd]
    nlinarith [mul_pos (mul_pos hχ hp.1) (sub_pos.mpr hp.2)]
  · rw [h2, div_lt_iff₀ hd]
    nlinarith [mul_pos hp.1 (sub_pos.mpr hp.2)]

def calibrated {χ p : ℝ} (hχ : 0 < χ) (hp : 0 < p) : PhysicalState 3 2 Unit Unit :=
  entered ![χ + 2, 1, χ * p] ![1, 1, χ * p] (fun i _ _ ↦ if i = 2 then 1 else 0)
    (by intro i; fin_cases i <;> dsimp <;> positivity)
    (by intro i; fin_cases i <;> dsimp <;> positivity)

theorem calibrated_winner (e s : ℝ) (he : 0 < e) (hs : 0 < s)
    {χ p : ℝ} (hχ : 0 < χ) (hp : p ∈ Ioo (0 : ℝ) 1) (convex c : Bool) :
    NativeWinner ((mind (parameters 3 (by omega) he hs) convex false).reads.guards c
      (calibrated hχ hp.1))
      ((mind (parameters 3 (by omega) he hs) convex false).reads.scores c
        (calibrated hχ hp.1)) 0 := by
  have hp1 : p < 1 := hp.2
  have hg : χ * p < χ + 2 := by nlinarith
  refine ⟨?_, ?_, fun j _ _ ↦ Fin.zero_le j⟩
  · cases c <;> norm_num [PhysicalNativeReads.guards, physicalReadState, mind,
      parameters, calibrated, entered, score, mindActivity, mindValue] <;> linarith
  · intro j _
    cases c <;> fin_cases j <;>
      norm_num [PhysicalNativeReads.scores, physicalReadState, mind, parameters,
        calibrated, entered, score, mindActivity, mindValue] <;> linarith

def activityCounter : PhysicalState 3 2 Unit Unit :=
  entered ![3, 1, 1] (fun _ ↦ 1) (fun i b _ ↦ if i = 1 ∧ b = 0 then 2 else 0)
    (by intro i; fin_cases i <;> norm_num) (fun _ ↦ by norm_num)

theorem activity_counter_winner (e s : ℝ) (he : 0 < e) (hs : 0 < s)
    (convex c : Bool) :
    NativeWinner ((mind (parameters 3 (by omega) he hs) convex true).reads.guards c
      activityCounter)
      ((mind (parameters 3 (by omega) he hs) convex true).reads.scores c activityCounter) 0 := by
  refine ⟨?_, ?_, fun j _ _ ↦ Fin.zero_le j⟩
  · cases c <;> norm_num [PhysicalNativeReads.guards, physicalReadState, mind,
      parameters, activityCounter, entered, score, mindActivity, mindValue]
  · intro j _
    cases c <;> fin_cases j <;>
      norm_num [PhysicalNativeReads.scores, physicalReadState, mind, parameters,
        activityCounter, entered, score, mindActivity, mindValue]

/-- The two disjoint option blocks are actual contributions to III's
global appetitive forecast. The higher contribution belongs to label one,
whereas the actual native action from this state is label zero. -/
theorem activity_counter_forecast (convex : Bool) :
    presence convex (mindTrace activityCounter.val 0) * mindValue activityCounter.val 0 0 () <
    presence convex (mindTrace activityCounter.val 1) * mindValue activityCounter.val 1 0 () := by
  cases convex <;> norm_num [activityCounter, entered, mindTrace, mindValue,
    presence, Saturation.ratio]

theorem calibrated_likelihood {χ p : ℝ} (hχ : 0 < χ) (hp : 0 < p) :
    mindActivity (calibrated hχ hp).val 2 / χ = p ∧
      mindTrace (calibrated hχ hp).val 2 = fun _ ↦ χ * p := by
  constructor
  · simp [calibrated, entered, mindActivity, mul_div_cancel_left₀ _ hχ.ne']
  · rfl

/-- Actual continuous paths retain a positive entering alternative for a
positive interval, even in the continuing noisy certainty presentation. -/
theorem positive_alternative_continues {Ω : Type*} [MeasurableSpace Ω]
    (P : Parameters 3) (convex activityOnly : Bool) (u : Fin 3 → ℝ) (hu : 0 ≤ u)
    (G : EquationGround Ω (Coord 3)) (hG : CompletedEquationGround G) (ω : Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      0 < mindActivity
        (((experiment P convex activityOnly activityCounter u hu G hG).supportHistory ω).state
          t) 2 := by
  let R := (experiment P convex activityOnly activityCounter u hu G hG).supportHistory ω
  have hc : Continuous (fun t : ℝ ↦ mindActivity (R.state t) 2) :=
    (continuous_apply _).comp R.state.continuous
  have hi : mindActivity (R.state 0) 2 = 1 := by
    rw [own_start]
    norm_num [activityCounter, entered, mindActivity]
  have hpos : 0 < mindActivity (R.state 0) 2 := by rw [hi]; norm_num
  have he : ∀ᶠ t in nhds (0 : ℝ), 0 < mindActivity (R.state t) 2 :=
    hc.continuousAt.eventually (lt_mem_nhds hpos)
  obtain ⟨δ, hd, hb⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨δ, hd, fun t ht ↦ hb (by simpa only [Real.dist_eq, sub_zero] using ht)⟩

end
end MindFormal.A617Choice.DescriptionFamily
