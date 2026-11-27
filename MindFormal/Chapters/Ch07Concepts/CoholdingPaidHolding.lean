import MindFormal.Chapters.Ch07Concepts.CoholdingEntryHolding
import MindFormal.Tools.DeterministicBrownianShift.PastTube
set_option linter.style.header false

/-! A paid, past-measurable helping seed and actual joint holding
after it. The event includes the entire original preparation and does
not select a future winner. This does not prove acquired return reads. -/
namespace MindFormal.ConceptPreparation
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
open CoholdingExample AccessibleOutcome CoholdingCertificate
open DeterministicBrownianShift.Joint

variable {N : ℕ}

theorem activityControl_continuous (P : Parameters) (t₀ : ℝ)
    (a U : Fin N → ℝ) (i : Fin N) : Continuous (activityControl P t₀ a U i) := by
  have hF := (continuous_apply (.inr (.inl i))).comp (rampForcing_continuous P t₀ a U)
  have hi : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t,
      rampForcing P t₀ a U s (.inr (.inl i))) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hF.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
  exact ((ramp_continuous t₀).const_mul (a i)).sub hi

theorem rawControl_continuous (P : Parameters) (t₀ : ℝ)
    (a U : Fin N → ℝ) (j : Sources N) : Continuous (rawControl P t₀ a U j) := by
  rcases j with ij | (i | iba)
  · exact continuous_const
  · exact activityControl_continuous P t₀ a U i
  · exact continuous_const

variable {Ω : Type*} [MeasurableSpace Ω]

def helpPreparationGrid (G : EquationGround Ω (Sources 3)) (e b : ℝ) : Set Ω :=
  pastShiftedGrid G.brownian helpHorizon (fun _ ↦ e)
    (rawControl helpParameters (1 / 1000) helpActivity 0) (b / 2)

theorem helpPreparationGrid_measurable (G : EquationGround Ω (Sources 3)) (e b : ℝ) :
    MeasurableSet[G.filtration helpHorizon] (helpPreparationGrid G e b) :=
  pastShiftedGrid_measurable (groundFiltration G) _ _ _ _

/-- The entering event has an explicit positive C6 price at radius
b/2. Its larger radius b is reserved for strict native exit clearance. -/
theorem helpPreparationGrid_price (G : EquationGround Ω (Sources 3))
    {e b : ℝ} (he : 0 < e) (hb : 0 < b) :
    0 < rampPrice helpHorizon helpParameters (1 / 1000) e helpActivity 0 (b / 2) ∧
      rampPrice helpHorizon helpParameters (1 / 1000) e helpActivity 0 (b / 2) ≤
        G.μ.real (helpPreparationGrid G e b) := by
  let := G.probability
  have hp := ct1_scaled_tube_price (groundFiltration G) (H := helpHorizon)
    (by exact_mod_cast helpDose_pos)
    (fun _ ↦ e) (fun _ ↦ he) (rawControl helpParameters (1 / 1000) helpActivity 0)
    (rawControl_ac _ _ _ _ _) (rawControl_zero _ _ _ _)
    (rawControl_memLp _ _ _ _ _) (activityCoordinates 3)
    (rawControl_nonactivity _ _ _ _) (div_pos hb (by norm_num : (0 : ℝ) < 2))
  rw [rawControl_activity_energy] at hp
  have hp' : 0 < rampPrice helpHorizon helpParameters (1 / 1000) e helpActivity 0 (b / 2) ∧
      rampPrice helpHorizon helpParameters (1 / 1000) e helpActivity 0 (b / 2) ≤
        G.μ.real {ω | ∀ j, ∀ t ≤ helpHorizon,
          |e * G.brownian j t ω -
            rawControl helpParameters (1 / 1000) helpActivity 0 j (t : ℝ)| < b / 2} := by
    simpa only [rampPrice, Sources, Finset.prod_const, Finset.card_univ,
      Fintype.card_eq_nat_card] using hp
  exact ⟨hp'.1, hp'.2.trans (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (strictTube_pastShiftedGrid _ _ _ _)))⟩

/-- The past event encloses the original actual run, its full helping
bank and terminal activities. Original-source continuity turns its closed
grid into a complete strict raw tube at the reserved larger radius. -/
theorem helpPreparationGrid_native {e δ b : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources 3)) (hG : CompletedEquationGround G)
    (hδ : 0 < δ) (hδmax : 1 / 5 + δ < 2) (hb : 0 < b)
    (hclose : sourceRampError helpHorizon helpParameters (1 / 1000) (1 / 5) δ b
      helpActivity 0 < δ) :
    helpPreparationGrid G e b ≤ᵐ[G.μ]
      nativeCorridor (setting helpHorizon 3 helpParameters he G hG 0 (fun _ ↦ le_rfl))
        (rampPath helpHorizon helpParameters (1 / 1000) helpActivity 0) δ := by
  have hgrid := pastShiftedGrid_allTime_ae (groundFiltration G) helpHorizon (fun _ ↦ e)
    (rawControl helpParameters (1 / 1000) helpActivity 0)
    (rawControl_continuous _ _ _ _) (b / 2)
  have hinc := source_rawTube_native helpHorizon helpParameters he G hG 0 (fun _ ↦ le_rfl)
    (rawControl helpParameters (1 / 1000) helpActivity 0)
    (rampPath helpHorizon helpParameters (1 / 1000) helpActivity 0)
    (by positivity) (by positivity) hδmax hδ hb (by intro i; norm_num)
    (ramp_interior helpHorizon helpParameters (by norm_num) helpActivity 0
      (by intro i; norm_num [helpActivity]) (by intro i; norm_num [helpActivity]))
    (rampState_zero _ _ _ _)
    (rampPath_innovation helpHorizon helpParameters (by norm_num) he G hG helpActivity 0
      (by intro i; norm_num [helpActivity]) (fun _ ↦ le_rfl)) hclose
  filter_upwards [hgrid, hinc] with ω hgridω hincω hω
  apply hincω
  intro j t ht
  exact (hgridω hω j t ht).trans_lt (by linarith)

/-- A fully constructed positive-price helping seed, with all nine
bank entries and native clocks, is followed by simultaneous infimum
holding of all three unfed activities for 0.1 time with conditional chance
at least 1-epsilon. Forward/return acquisition is a separate missing U. -/
theorem native_help_seed_joint_holding (G : EquationGround Ω (Sources 3))
    (hG : CompletedEquationGround G) {ε : ℝ} (hε : 0 < ε) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, ∀ he : 0 < e, e ≤ e₀ →
      ∃ b : ℝ, 0 < b ∧
        0 < rampPrice helpHorizon helpParameters (1 / 1000) e helpActivity 0 (b / 2) ∧
        rampPrice helpHorizon helpParameters (1 / 1000) e helpActivity 0 (b / 2) ≤
          G.μ.real (helpPreparationGrid G e b) ∧
        (∀ᵐ ω ∂G.μ, ω ∈ helpPreparationGrid G e b →
          ω ∈ nativeHelpBank
            (setting helpHorizon 3 helpParameters he G hG 0 (fun _ ↦ le_rfl))
            (1 / 1000000)) ∧
        (1 - ε) * G.μ.real (helpPreparationGrid G e b) ≤
          G.μ.real (helpPreparationGrid G e b ∩ {ω | ∀ i : Fin 3,
            (1 / 50 : ℝ) ≤ ⨅ t : Icc (helpHorizon : ℝ) ((helpHorizon : ℝ) + 1 / 10),
              mindActivity (((setting helpHorizon 3 helpParameters he G hG 0
                (fun _ ↦ le_rfl)).actual ω).state t) i}) := by
  have hbudget : (1 / 50 : ℝ) + 2 * (1 / 100) ≤
      (1 / 5 - 1 / 1000000) * Real.exp (-(helpParameters.ν : ℝ) * (1 / 10)) := by
    simpa only [helpParameters, Rat.cast_one, neg_one_mul] using help_short_hold_budget
  obtain ⟨e₀, he₀, hprob⟩ := native_joint_entry_probability helpParameters G hG 0
    (fun _ ↦ le_rfl) Finset.univ (1 / 10) (by norm_num) hε
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num) hbudget
  refine ⟨e₀, he₀, ?_⟩
  intro e he hemax
  obtain ⟨b, hb, hclose⟩ := sourceRampError_small_radius helpHorizon helpParameters
    (1 / 1000) (1 / 5) (by norm_num : (0 : ℝ) < 1 / 1000000) helpActivity 0
  have hprep := helpPreparationGrid_native he G hG (by norm_num) (by norm_num) hb hclose
  have hentry : ∀ᵐ ω ∂G.μ, ω ∈ helpPreparationGrid G e b → ∀ i ∈ Finset.univ,
      1 / 5 - 1 / 1000000 ≤ mindActivity
        (((setting (helpHorizon + 1 / 10) 3 helpParameters he G hG 0
          (fun _ ↦ le_rfl)).actual ω).state helpHorizon) i := by
    filter_upwards [hprep] with ω hprepω hω i _
    exact (help_corridor_entry _ (hprepω hω) i).le
  have hhold := hprob e he hemax helpHorizon (helpPreparationGrid G e b)
    (helpPreparationGrid_measurable G e b) hentry
  have hbank : ∀ᵐ ω ∂G.μ, ω ∈ helpPreparationGrid G e b →
      ω ∈ nativeHelpBank
        (setting helpHorizon 3 helpParameters he G hG 0 (fun _ ↦ le_rfl))
        (1 / 1000000) := by
    filter_upwards [hprep] with ω hprepω hω
    exact help_corridor_bank _ _ (hprepω hω)
  refine ⟨b, hb, (helpPreparationGrid_price G he hb).1,
    (helpPreparationGrid_price G he hb).2, hbank, ?_⟩
  have hsame : (setting (helpHorizon + 1 / 10) 3 helpParameters he G hG 0
      (fun _ ↦ le_rfl)).actual =
      (setting helpHorizon 3 helpParameters he G hG 0 (fun _ ↦ le_rfl)).actual := rfl
  rw [hsame] at hhold
  norm_num at hhold ⊢
  exact hhold

end
end MindFormal.ConceptPreparation
