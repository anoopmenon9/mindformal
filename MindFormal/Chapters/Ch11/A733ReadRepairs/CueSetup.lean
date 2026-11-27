import MindFormal.Chapters.Ch11.A728ReadRepairs.PageSetup
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! 25.6.3's interview: the TR1.19 interview mind of `A728ReadRepairs.PageSetup`
with the asked conclusion heard throughout the reply window as unit input to
reply 0, and the same entering preparations. -/
namespace MindFormal.A733ReadRepairs
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
  CountableScopeRepair A630TwoRaces A728ReadRepairs
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The asked conclusion, heard as unit input to reply 0 in the window. -/
def cueU : Fin 3 → ℝ := ![1, 0, 0]

/-- The prepared interview: the admitted mind, its constant original
noises of size `noise`, the entering preparation and a silent world. -/
def cuePrepared {noise : ℝ} (hn : 0 < noise) (w₀ w₁ : ℝ) :
    Prepared (raceMind noise pageF pageBar) where
  admission := raceMind_admitted hn (by norm_num)
  noise := raceMind_noise noise pageF pageBar
  start := pageStart w₀ w₁
  input := fun _ ↦ cueU
  measurable := measurable_const
  bound := 1
  bounded := fun _ ↦ by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
    fin_cases i <;> simp [cueU]
  nonnegative := fun _ i ↦ by fin_cases i <;> simp [cueU]
  off_sensed := fun _ i hi ↦ False.elim (hi (Finset.mem_univ i))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  {noise : ℝ} (hn : 0 < noise) (w₀ w₁ : ℝ)

/-- The complete native experiment of one preparation on the common ground. -/
abbrev cueExperiment := (cuePrepared hn w₀ w₁).experiment hB hnull

theorem cueExperiment_member :
    (cueExperiment hB hnull hn w₀ w₁).observed.member () = raceMind noise pageF pageBar := rfl

theorem cueExperiment_input (t : ℝ≥0) (ω : Ω) :
    (cueExperiment hB hnull hn w₀ w₁).observed.input t ω () = cueU := rfl

theorem cueExperiment_bracket (H : ℝ≥0) (stop : Ω → WithTop ℝ≥0)
    (ω : Ω) (c : RaceCoord) :
    CompleteProjection.stoppedBracket (cueExperiment hB hnull hn w₀ w₁)
      () (coordinateWeight c) H stop ω ≤ ENNReal.ofReal (noise ^ 2 * (H : ℝ)) := by
  apply bracket_before
  intro t ht hstop
  exact raceMind_row noise pageF pageBar _ c

/-- II's complete writer budget on the box, for life links of size at most 16. -/
def cueWriterBudget : ℝ := ((1 + pageF) * (1 + 2 * (raceSmall : ℝ)) + 4 * (16 + 1) + 1) *
  (raceSmall : ℝ)

theorem cueWriterBudget_nonneg : 0 ≤ cueWriterBudget := by
  norm_num [cueWriterBudget, raceSmall]

theorem cueWriterBudget_small : cueWriterBudget < 1 / 1000000 := by
  norm_num [cueWriterBudget, raceSmall]

def cueEntering : Set Ω :=
  {ω | (cueExperiment hB hnull hn w₀ w₁).observed.path () 0 ω = (pageStart w₀ w₁).val}

theorem cueEntering_measurable : MeasurableSet (cueEntering hB hnull hn w₀ w₁) :=
  (((cueExperiment hB hnull hn w₀ w₁).observed.adapted () 0).mono
    (ℱ.le 0)).measurableSet_eq_fun stronglyMeasurable_const

theorem cueEntering_mass : μ.real (cueEntering hB hnull hn w₀ w₁) = 1 := by
  have he : cueEntering hB hnull hn w₀ w₁ =ᵐ[μ] (univ : Set Ω) := by
    filter_upwards [(cuePrepared hn w₀ w₁).initial hB hnull] with ω hω
    exact propext (iff_true_intro hω)
  rw [Measure.real, measure_congr he, measure_univ, ENNReal.toReal_one]

/-- The centered box through the reply window, with every II and III
writer bounded on it and the entering bank strictly inside. -/
def cueParameters {w₀ w₁ : ℝ} (h₀ : |w₀| ≤ 16) (h₁ : |w₁| ≤ 16) (H : ℝ≥0)
    (hH : (H : ℝ) ≤ 1) :
    Prefix.Parameters (cueExperiment hB hnull hn w₀ w₁) () H where
  endTime _ := ⊤
  endTime_stopping t := by simp
  floor := (cuePrepared hn w₀ w₁).floor hB hnull
  center := (pageStart w₀ w₁).val
  X := 1
  Xr := 1
  W := 1
  v := 1
  X_pos := by norm_num
  W_pos := by norm_num
  v_pos := by norm_num
  trace_cap := le_rfl
  FW _ _ := cueWriterBudget
  Fv _ _ _ := 38 * (raceSmall : ℝ)
  FW_nonneg _ _ := cueWriterBudget_nonneg
  Fv_nonneg _ _ _ := by norm_num [raceSmall]
  allowance _ := 1 / 1000000
  allowance_nonneg _ := by norm_num
  stream := cueEntering hB hnull hn w₀ w₁
  measurable := cueEntering_measurable hB hnull hn w₀ w₁
  failure := 0
  mass := by rw [cueEntering_mass]; norm_num
  inputs := {cueU}
  input ω _ t _ _ := cueExperiment_input hB hnull hn w₀ w₁ t ω
  trace_start := by
    intro ω hω i l
    rw [show (cueExperiment hB hnull hn w₀ w₁).observed.path () 0 ω =
      (pageStart w₀ w₁).val from hω, pageStart_trace]
    split_ifs <;> norm_num
  relation := by
    intro s hs u q _ hu hq i j
    rw [cueExperiment_member]
    have hu0 : u = cueU := hu
    have hu1 (k) : 0 ≤ u k ∧ u k ≤ 1 := by rw [hu0]; fin_cases k <;> simp [cueU]
    have he (k) : |raceDrive raceSmall pageF (u k) (q k) (mindValue s k)| ≤
        (1 + pageF) * (1 + 2 * (raceSmall : ℝ)) := by
      have h := raceDrive_bounds (e := (raceSmall : ℝ)) (f := pageF)
        (by norm_num [raceSmall]) (by norm_num) (hu1 k).1 (hq k)
        (mindValue s k)
      rw [abs_of_nonneg h.1]
      exact h.2.trans (mul_le_mul_of_nonneg_right (by linarith [(hu1 k).2])
        (by norm_num [raceSmall]))
    exact (race_relation_bound noise pageF pageBar (K := 16) (by norm_num)
      (by norm_num [raceSmall]) (pageStart_links h₀ h₁) hs u q he i j).trans_eq
        (by unfold cueWriterBudget; ring)
  value := by
    intro s hs u q _ hu _ i b t
    have hu0 : u = cueU := hu
    exact race_value_bound noise pageF pageBar (fun i b t ↦ by
      rw [pageStart_value]; norm_num) hs u q (by rw [hu0]; norm_num [cueU]) i b t
  activity_close := by
    intro ω hω i
    rw [show (cueExperiment hB hnull hn w₀ w₁).observed.path () 0 ω =
      (pageStart w₀ w₁).val from hω, cueExperiment_member, pageStart_activity]
    have hg : (raceMind noise pageF pageBar).activity.g = 1 / 10 :=
      (race_activity noise pageF pageBar).2.2
    rw [hg]
    split_ifs <;> norm_num
  relation_close := by
    intro ω hω i j
    rw [show (cueExperiment hB hnull hn w₀ w₁).observed.path () 0 ω =
      (pageStart w₀ w₁).val from hω]
    simp only [sub_self, abs_zero, zero_add]
    have hs := cueWriterBudget_small
    have hm := mul_le_mul_of_nonneg_right hH cueWriterBudget_nonneg
    nlinarith
  value_close := by
    intro ω hω i b t
    rw [show (cueExperiment hB hnull hn w₀ w₁).observed.path () 0 ω =
      (pageStart w₀ w₁).val from hω]
    simp only [sub_self, abs_zero, zero_add]
    norm_num [raceSmall] at ⊢
    linarith

def cueNoise {w₀ w₁ : ℝ} (h₀ : |w₀| ≤ 16) (h₁ : |w₁| ≤ 16) (H : ℝ≥0) (hH : (H : ℝ) ≤ 1) :
    Prefix.Noise (cueParameters hB hnull hn h₀ h₁ H hH) where
  cap _ := noise ^ 2
  cap_nonneg _ := sq_nonneg _
  bounded := by
    intro ω _ c
    exact (cueExperiment_bracket hB hnull hn w₀ w₁ H _ ω c).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg noise]))

theorem cueNoise_failure {w₀ w₁ : ℝ} (h₀ : |w₀| ≤ 16) (h₁ : |w₁| ≤ 16) (H : ℝ≥0)
    (hH : (H : ℝ) ≤ 1) :
    (cueNoise hB hnull hn h₀ h₁ H hH).failure = pagePrice noise := by
  change min 1 (0 + ∑ _k : A595Finite.Innovation 3 2 Unit,
    rowPrice (1 / 1000000) (noise ^ 2)) = _
  simp only [Finset.sum_const, Finset.card_univ, zero_add, rowPrice,
    ne_of_gt (sq_pos_of_pos hn), ite_false]
  norm_num [A595Finite.Innovation, nsmul_eq_mul, pagePrice]
  congr 1
  ring

/-- The certified reply-window paths of one preparation. -/
abbrev CuePath {w₀ w₁ : ℝ} (h₀ : |w₀| ≤ 16) (h₁ : |w₁| ≤ 16) (ω : Ω) :=
  CertifiedPath (cueParameters hB hnull hn h₀ h₁ 1 (by norm_num)) ω

theorem cue_event {w₀ w₁ : ℝ} (h₀ : |w₀| ≤ 16) (h₁ : |w₁| ≤ 16) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - pagePrice noise ≤ μ.real good ∧
      ∀ ω ∈ good, Nonempty (CuePath hB hnull hn h₀ h₁ ω) := by
  obtain ⟨good, hm, hs, hp, hg⟩ := (cueNoise hB hnull hn h₀ h₁ 1 (by norm_num)).event
  refine ⟨good, hm, ?_, ?_⟩
  · simpa only [cueNoise_failure] using hp
  · intro ω hω
    obtain ⟨R, _, hb, hn'⟩ := hg ω hω
    exact ⟨⟨R, hs hω, hb, hn'⟩⟩

end
end MindFormal.A733ReadRepairs
