import MindFormal.Chapters.Ch13.A737AllaisWitness.Writers
import MindFormal.Run.A630TwoRaces.FiniteMotion
import MindFormal.Run.CountableContinuationRepair.Rows

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The centered box through the whole questionnaire, its original-noise
caps and the event: with probability at least one minus the summed
Gaussian prices, the run never leaves the box and every innovation stays
within its allowance. -/
namespace MindFormal.A737AllaisWitness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A617Choice A630TwoRaces
  CountableContinuationRepair CountableScopeRepair
open scoped NNReal ENNReal

variable {c : Cal} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : PageFamily.Coord 16 → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

/-- The whole questionnaire's horizon, `4d + 12`. -/
def Hall : ℝ≥0 := ⟨4 * dd + 12, by have := dd_pos; positivity⟩

theorem Hall_coe : (Hall : ℝ) = 4 * dd + 12 := rfl

theorem KW_nonneg : 0 ≤ KW c := by
  unfold KW Wtot; have : 0 ≤ ∑ i, ∑ l, |Wbar c i l| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith
theorem Kv_nonneg : 0 ≤ Kv c := by unfold Kv; positivity

/-- The admissible allowance and rates: everything closes inside the box. -/
structure Small (c : Cal) (ε b : ℝ) : Prop where
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 2
  b_nonneg : 0 ≤ b
  relation : (4 * dd + 12) * (ε * KW c) + b < 1
  value : (4 * dd + 12) * (ε * Kv c) + b < 1
  activity : 2 * b < c.g

def entering (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς) : Set Ω :=
  {ω | (experiment hB hnull F he hs).observed.path () 0 ω = startState c}

theorem entering_measurable (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς) :
    MeasurableSet (entering hB hnull F he hs) :=
  (((experiment hB hnull F he hs).observed.adapted () 0).mono
    (ℱ.le 0)).measurableSet_eq_fun stronglyMeasurable_const

theorem entering_mass (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς) :
    μ.real (entering hB hnull F he hs) = 1 := by
  have he' : entering hB hnull F he hs =ᵐ[μ] (univ : Set Ω) := by
    filter_upwards [experiment_initial hB hnull F he hs] with ω hω
    exact propext (iff_true_intro hω)
  rw [Measure.real, measure_congr he', measure_univ, ENNReal.toReal_one]

/-- The centered box through the questionnaire, every writer bounded on it. -/
def boxParams (F : Facts c) {ε ς b : ℝ} (hs : 0 < ς) (S : Small c ε b) :
    Prefix.Parameters (experiment hB hnull F S.ε_pos hs) () Hall where
  endTime _ := ⊤
  endTime_stopping t := by simp
  floor := experiment_floor hB hnull F S.ε_pos hs
  center := startState c
  X := 1
  Xr := 1
  W := 1
  v := 1
  X_pos := one_pos
  W_pos := one_pos
  v_pos := one_pos
  trace_cap := le_rfl
  FW _ _ := ε * KW c
  Fv _ _ _ := ε * Kv c
  FW_nonneg _ _ := mul_nonneg S.ε_pos.le KW_nonneg
  Fv_nonneg _ _ _ := mul_nonneg S.ε_pos.le Kv_nonneg
  allowance _ := b
  allowance_nonneg _ := S.b_nonneg
  stream := entering hB hnull F S.ε_pos hs
  measurable := entering_measurable hB hnull F S.ε_pos hs
  failure := 0
  mass := by rw [entering_mass]; norm_num
  inputs := {u | ∀ i, u i ≤ 6}
  input ω _ t _ _ := by
    obtain ⟨h, heq⟩ := experiment_input hB hnull F S.ε_pos hs t ω
    intro i
    rw [heq]
    have := (emitInput_bounds F S.ε_pos.le t.coe_nonneg h i).2.1
    linarith [S.ε_le]
  trace_start := by
    intro ω hω i l
    rw [show (experiment hB hnull F S.ε_pos hs).observed.path () 0 ω = startState c from hω]
    change (0 : ℝ) ≤ 1; norm_num
  relation := by
    intro s hs' u q hu0 hu hq i j
    exact relation_writer F S.ε_pos S.ε_le hs s hs' u q hu0 hu hq i j
  value := by
    intro s hs' u q hu0 hu _ i b' t
    exact value_writer F S.ε_pos hs s hs' u q hu0 hu i b' t
  activity_close := by
    intro ω hω i
    rw [show (experiment hB hnull F S.ε_pos hs).observed.path () 0 ω = startState c from hω]
    change max (startAct c i) (1 - c.g) + 2 * b < 1
    have : startAct c i ≤ 1 - c.g := by
      simp only [startAct, Cal.χ]; split_ifs <;> linarith [F.g_high]
    rw [max_eq_right this]; linarith [S.activity]
  relation_close := by
    intro ω hω i j
    rw [show (experiment hB hnull F S.ε_pos hs).observed.path () 0 ω = startState c from hω]
    simp only [sub_self, abs_zero, zero_add]
    exact S.relation
  value_close := by
    intro ω hω i b' t
    rw [show (experiment hB hnull F S.ε_pos hs).observed.path () 0 ω = startState c from hω]
    simp only [sub_self, abs_zero, zero_add]
    exact S.value

theorem mind_row (F : Facts c) {ε ς : ℝ} (he : 0 < ε) (hs : 0 < ς)
    (z : InstanceArguments 16 2 Unit Unit) (co : PageFamily.Coord 16) :
    (∑' j, ‖(mindOf F he hs).amplitude z co j‖ₑ ^ 2) ≤ ENNReal.ofReal (ς ^ 2) := by
  change (∑' j, ‖PageFamily.matrix ς co j‖ₑ ^ 2) ≤ _
  rw [tsum_fintype]
  have hr : (∑ j, (PageFamily.matrix ς co j) ^ 2) ≤ ς ^ 2 := by
    rcases co with co | (co | (co | co)) <;> simp [PageFamily.matrix, ite_pow, sq_nonneg]
  calc
    _ = ENNReal.ofReal (∑ j, (PageFamily.matrix ς co j) ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hr

/-- The original noise caps: each innovation's stopped bracket is at most
`ς² H`. -/
def boxNoise (F : Facts c) {ε ς b : ℝ} (hs : 0 < ς) (S : Small c ε b) :
    Prefix.Noise (boxParams hB hnull F hs S) where
  cap _ := ς ^ 2 * (Hall : ℝ)
  cap_nonneg _ := by positivity
  bounded := by
    intro ω _ co
    apply bracket_before
    intro _ _ _
    exact mind_row F S.ε_pos hs _ co

/-- The full Gaussian price of the box on the 304 original innovations. -/
def price (ς b : ℝ) : ℝ := min 1 (608 * Real.exp (-b ^ 2 / (2 * (ς ^ 2 * (4 * dd + 12)))))

theorem boxNoise_failure (F : Facts c) {ε ς b : ℝ} (hs : 0 < ς) (S : Small c ε b) :
    (boxNoise hB hnull F hs S).failure = price ς b := by
  change min 1 (0 + ∑ _k : A595Finite.Innovation 16 2 Unit,
    rowPrice b (ς ^ 2 * (Hall : ℝ))) = _
  have hcap : ς ^ 2 * (Hall : ℝ) ≠ 0 := by
    have : (0 : ℝ) < Hall := by rw [Hall_coe]; have := dd_pos; positivity
    positivity
  simp only [Finset.sum_const, Finset.card_univ, zero_add, rowPrice, hcap, ite_false]
  norm_num [A595Finite.Innovation, nsmul_eq_mul, price, Hall_coe]
  congr 1
  ring_nf

/-- The certified run of the questionnaire. -/
abbrev Run (F : Facts c) {ε ς b : ℝ} (hs : 0 < ς) (S : Small c ε b) (ω : Ω) :=
  CertifiedPath (boxParams hB hnull F hs S) ω

theorem box_event (F : Facts c) {ε ς b : ℝ} (hs : 0 < ς) (S : Small c ε b) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - price ς b ≤ μ.real good ∧
      ∀ ω ∈ good, Nonempty (Run hB hnull F hs S ω) := by
  obtain ⟨good, hm, hsub, hp, hg⟩ := (boxNoise hB hnull F hs S).event
  refine ⟨good, hm, ?_, ?_⟩
  · simpa only [boxNoise_failure] using hp
  · intro ω hω
    obtain ⟨R, _, hb, hn'⟩ := hg ω hω
    exact ⟨⟨R, hsub hω, hb, hn'⟩⟩

end
end MindFormal.A737AllaisWitness
