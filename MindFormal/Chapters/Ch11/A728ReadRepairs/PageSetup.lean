import MindFormal.Example.A630TwoRaces.NativeEstimates
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The page's interview mind for 25.6: the admitted three-content mind of
TR1.19 (two reply thoughts 0 and 1 that V can say, and the told item's
content 2, sensed and primary), all writers and positive noises live. A
preparation is the entering state only: the item has just been heard
(content 2 at activity and trace one half) and life links `w₀`, `w₁` run
from it to the two replies. No input arrives during the reply window. -/

namespace MindFormal.A728ReadRepairs
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
  CountableScopeRepair A630TwoRaces
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The focus drive and attention bar of the interview mind. -/
abbrev pageF : ℝ := 1
abbrev pageBar : ℝ := 3

/-- The entering preparation with life links `w₀` (item to reply 0) and
`w₁` (item to reply 1). Every other link, value and activity is zero. -/
def pageStart (w₀ w₁ : ℝ) : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl ij => if ij = (0, 2) then w₀ else if ij = (1, 2) then w₁ else 0
    | .inr (.inl i) => if i = 2 then 1 / 2 else 0
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr il)) => if il.1 = 2 then 1 / 2 else 0,
    by
      constructor
      · intro i
        simp only [mindActivity]
        split_ifs <;> norm_num
      · intro i l
        simp only [mindTrace]
        split_ifs <;> norm_num⟩

theorem pageStart_activity (w₀ w₁ : ℝ) (i : Fin 3) :
    mindActivity (pageStart w₀ w₁).val i = if i = 2 then 1 / 2 else 0 := rfl

theorem pageStart_trace (w₀ w₁ : ℝ) (i : Fin 3) (l : Unit) :
    mindTrace (pageStart w₀ w₁).val i l = if i = 2 then 1 / 2 else 0 := rfl

theorem pageStart_value (w₀ w₁ : ℝ) (i : Fin 3) (b : Fin 2) (t : Unit) :
    mindValue (pageStart w₀ w₁).val i b t = 0 := rfl

theorem pageStart_relation (w₀ w₁ : ℝ) (i j : Fin 3) :
    mindRelation (pageStart w₀ w₁).val i j =
      if (i, j) = (0, 2) then w₀ else if (i, j) = (1, 2) then w₁ else 0 := rfl

/-- The prepared interview: the admitted mind, its constant original
noises of size `noise`, the entering preparation and a silent world. -/
def pagePrepared {noise : ℝ} (hn : 0 < noise) (w₀ w₁ : ℝ) :
    Prepared (raceMind noise pageF pageBar) where
  admission := raceMind_admitted hn (by norm_num)
  noise := raceMind_noise noise pageF pageBar
  start := pageStart w₀ w₁
  input := fun _ ↦ 0
  measurable := measurable_const
  bound := 0
  bounded := fun _ ↦ by simp
  nonnegative := fun _ ↦ le_rfl
  off_sensed := fun _ _ _ ↦ rfl

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  {noise : ℝ} (hn : 0 < noise) (w₀ w₁ : ℝ)

/-- The complete native experiment of one preparation on the common ground. -/
abbrev pageExperiment := (pagePrepared hn w₀ w₁).experiment hB hnull

theorem pageExperiment_member :
    (pageExperiment hB hnull hn w₀ w₁).observed.member () = raceMind noise pageF pageBar := rfl

theorem pageExperiment_input (t : ℝ≥0) (ω : Ω) :
    (pageExperiment hB hnull hn w₀ w₁).observed.input t ω () = 0 := rfl

theorem pageExperiment_bracket (H : ℝ≥0) (stop : Ω → WithTop ℝ≥0)
    (ω : Ω) (c : RaceCoord) :
    CompleteProjection.stoppedBracket (pageExperiment hB hnull hn w₀ w₁)
      () (coordinateWeight c) H stop ω ≤ ENNReal.ofReal (noise ^ 2 * (H : ℝ)) := by
  apply bracket_before
  intro t ht hstop
  exact raceMind_row noise pageF pageBar _ c

/-- II's complete writer budget on the box, for life links of size at most 16. -/
def pageWriterBudget : ℝ := (pageF * (1 + 2 * (raceSmall : ℝ)) + 4 * (16 + 1) + 1) *
  (raceSmall : ℝ)

theorem pageWriterBudget_nonneg : 0 ≤ pageWriterBudget := by
  norm_num [pageWriterBudget, raceSmall]

theorem pageWriterBudget_small : pageWriterBudget < 1 / 1000000 := by
  norm_num [pageWriterBudget, raceSmall]

def pageEntering : Set Ω :=
  {ω | (pageExperiment hB hnull hn w₀ w₁).observed.path () 0 ω = (pageStart w₀ w₁).val}

theorem pageEntering_measurable : MeasurableSet (pageEntering hB hnull hn w₀ w₁) :=
  (((pageExperiment hB hnull hn w₀ w₁).observed.adapted () 0).mono
    (ℱ.le 0)).measurableSet_eq_fun stronglyMeasurable_const

theorem pageEntering_mass : μ.real (pageEntering hB hnull hn w₀ w₁) = 1 := by
  have he : pageEntering hB hnull hn w₀ w₁ =ᵐ[μ] (univ : Set Ω) := by
    filter_upwards [(pagePrepared hn w₀ w₁).initial hB hnull] with ω hω
    exact propext (iff_true_intro hω)
  rw [Measure.real, measure_congr he, measure_univ, ENNReal.toReal_one]

theorem pageStart_links {w₀ w₁ : ℝ} (h₀ : |w₀| ≤ 16) (h₁ : |w₁| ≤ 16) (i j : Fin 3) :
    |mindRelation (pageStart w₀ w₁).val i j| ≤ 16 := by
  rw [pageStart_relation]
  split_ifs
  · exact h₀
  · exact h₁
  · norm_num

/-- The centered box through the reply window, with every II and III
writer bounded on it and the entering bank strictly inside. -/
def pageParameters {w₀ w₁ : ℝ} (h₀ : |w₀| ≤ 16) (h₁ : |w₁| ≤ 16) (H : ℝ≥0)
    (hH : (H : ℝ) ≤ 1) :
    Prefix.Parameters (pageExperiment hB hnull hn w₀ w₁) () H where
  endTime _ := ⊤
  endTime_stopping t := by simp
  floor := (pagePrepared hn w₀ w₁).floor hB hnull
  center := (pageStart w₀ w₁).val
  X := 1
  Xr := 1
  W := 1
  v := 1
  X_pos := by norm_num
  W_pos := by norm_num
  v_pos := by norm_num
  trace_cap := le_rfl
  FW _ _ := pageWriterBudget
  Fv _ _ _ := 38 * (raceSmall : ℝ)
  FW_nonneg _ _ := pageWriterBudget_nonneg
  Fv_nonneg _ _ _ := by norm_num [raceSmall]
  allowance _ := 1 / 1000000
  allowance_nonneg _ := by norm_num
  stream := pageEntering hB hnull hn w₀ w₁
  measurable := pageEntering_measurable hB hnull hn w₀ w₁
  failure := 0
  mass := by rw [pageEntering_mass]; norm_num
  inputs := {0}
  input ω _ t _ _ := pageExperiment_input hB hnull hn w₀ w₁ t ω
  trace_start := by
    intro ω hω i l
    rw [show (pageExperiment hB hnull hn w₀ w₁).observed.path () 0 ω =
      (pageStart w₀ w₁).val from hω, pageStart_trace]
    split_ifs <;> norm_num
  relation := by
    intro s hs u q _ hu hq i j
    rw [pageExperiment_member]
    have hu0 : u = 0 := hu
    have he (k) : |raceDrive raceSmall pageF (u k) (q k) (mindValue s k)| ≤
        (0 + pageF) * (1 + 2 * (raceSmall : ℝ)) := by
      have h := raceDrive_bounds (e := (raceSmall : ℝ)) (f := pageF)
        (by norm_num [raceSmall]) (by norm_num) (show 0 ≤ u k by rw [hu0]; rfl) (hq k)
        (mindValue s k)
      rw [abs_of_nonneg h.1]
      rw [hu0] at h ⊢
      simpa using h.2
    exact (race_relation_bound noise pageF pageBar (K := 16) (by norm_num)
      (by norm_num [raceSmall]) (pageStart_links h₀ h₁) hs u q he i j).trans_eq
        (by unfold pageWriterBudget; ring)
  value := by
    intro s hs u q _ hu _ i b t
    have hu0 : u = 0 := hu
    exact race_value_bound noise pageF pageBar (fun i b t ↦ by
      rw [pageStart_value]; norm_num) hs u q (by rw [hu0]; norm_num) i b t
  activity_close := by
    intro ω hω i
    rw [show (pageExperiment hB hnull hn w₀ w₁).observed.path () 0 ω =
      (pageStart w₀ w₁).val from hω, pageExperiment_member, pageStart_activity]
    have hg : (raceMind noise pageF pageBar).activity.g = 1 / 10 :=
      (race_activity noise pageF pageBar).2.2
    rw [hg]
    split_ifs <;> norm_num
  relation_close := by
    intro ω hω i j
    rw [show (pageExperiment hB hnull hn w₀ w₁).observed.path () 0 ω =
      (pageStart w₀ w₁).val from hω]
    simp only [sub_self, abs_zero, zero_add]
    have hs := pageWriterBudget_small
    have hm := mul_le_mul_of_nonneg_right hH pageWriterBudget_nonneg
    nlinarith
  value_close := by
    intro ω hω i b t
    rw [show (pageExperiment hB hnull hn w₀ w₁).observed.path () 0 ω =
      (pageStart w₀ w₁).val from hω]
    simp only [sub_self, abs_zero, zero_add]
    norm_num [raceSmall] at ⊢
    linarith

def pageNoise {w₀ w₁ : ℝ} (h₀ : |w₀| ≤ 16) (h₁ : |w₁| ≤ 16) (H : ℝ≥0) (hH : (H : ℝ) ≤ 1) :
    Prefix.Noise (pageParameters hB hnull hn h₀ h₁ H hH) where
  cap _ := noise ^ 2
  cap_nonneg _ := sq_nonneg _
  bounded := by
    intro ω _ c
    exact (pageExperiment_bracket hB hnull hn w₀ w₁ H _ ω c).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg noise]))

/-- The full price of the box on the original eighteen innovation rows. -/
def pagePrice (noise : ℝ) : ℝ :=
  min 1 (36 * Real.exp (-(1 / 1000000 : ℝ) ^ 2 / (2 * noise ^ 2)))

theorem pageNoise_failure {w₀ w₁ : ℝ} (h₀ : |w₀| ≤ 16) (h₁ : |w₁| ≤ 16) (H : ℝ≥0)
    (hH : (H : ℝ) ≤ 1) :
    (pageNoise hB hnull hn h₀ h₁ H hH).failure = pagePrice noise := by
  change min 1 (0 + ∑ _k : A595Finite.Innovation 3 2 Unit,
    rowPrice (1 / 1000000) (noise ^ 2)) = _
  simp only [Finset.sum_const, Finset.card_univ, zero_add, rowPrice,
    ne_of_gt (sq_pos_of_pos hn), ite_false]
  norm_num [A595Finite.Innovation, nsmul_eq_mul, pagePrice]
  congr 1
  ring

/-- The certified reply-window paths of one preparation. -/
abbrev PagePath {w₀ w₁ : ℝ} (h₀ : |w₀| ≤ 16) (h₁ : |w₁| ≤ 16) (ω : Ω) :=
  CertifiedPath (pageParameters hB hnull hn h₀ h₁ 1 (by norm_num)) ω

theorem page_event {w₀ w₁ : ℝ} (h₀ : |w₀| ≤ 16) (h₁ : |w₁| ≤ 16) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - pagePrice noise ≤ μ.real good ∧
      ∀ ω ∈ good, Nonempty (PagePath hB hnull hn h₀ h₁ ω) := by
  obtain ⟨good, hm, hs, hp, hg⟩ := (pageNoise hB hnull hn h₀ h₁ 1 (by norm_num)).event
  refine ⟨good, hm, ?_, ?_⟩
  · simpa only [pageNoise_failure] using hp
  · intro ω hω
    obtain ⟨R, _, hb, hn'⟩ := hg ω hω
    exact ⟨⟨R, hs hω, hb, hn'⟩⟩

end
end MindFormal.A728ReadRepairs
