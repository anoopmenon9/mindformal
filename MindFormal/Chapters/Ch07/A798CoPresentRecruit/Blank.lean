import MindFormal.Run.CoholdingCertificate.Native
import MindFormal.Example.A595Carried.CT1World
import MindFormal.Chapters.Ch07.A595Carried.CT1PreparationPrice
import MindFormal.Chapters.Ch07Concepts.CoholdingBoxBounds

set_option linter.style.header false

/-! 10.16's small-innovation obstruction. A member is presented without
interruption at its exact noise-free balance (activity 1/20, input 93/182000,
self-link 453/9100) beside an unfed blank. The comparison is the full noise-free
equation itself, so the actual mind follows it whenever its own innovations
are small, and the blank is never recruited, however long the presentation. -/

namespace MindFormal.A798CoPresentRecruit
noncomputable section
open Set MeasureTheory CoholdingExample AccessibleOutcome CoholdingCertificate
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The member-only presentation: content 0 is fed, the blank 1 is not. -/
def blankInput : Fin 2 → ℝ := ![93 / 182000, 0]

/-- The entering state: the member at its balance, the blank at zero with zero
trace, row and column, and every value zero. -/
def blankEntry : CoholdingExample.State 2
  | .inl ij => if ij.1 = 0 ∧ ij.2 = 0 then 453 / 9100 else 0
  | .inr (.inl i) => if i = 0 then 1 / 20 else 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr il)) => if il.1 = 0 then 1 / 20 else 0

theorem blank_sigma (P : Parameters) (e : ℝ) :
    (coefficients 2 P e).activity.σ = 17 / 1000 := by
  norm_num [coefficients, canonicalPresenceData, mind, RationalMind.toInstance,
    EquationInstance.drift, rationalData]

theorem blank_g (P : Parameters) (e : ℝ) :
    (coefficients 2 P e).activity.g = 1 / 10 := by
  norm_num [coefficients, canonicalPresenceData, mind, RationalMind.toInstance,
    EquationInstance.drift, rationalData]

/-- Every coordinate of the complete drift (I with its full pool, both II
writers, III and D4) vanishes at the entering state under the presentation. -/
theorem blank_drift_zero (P : Parameters) (e : ℝ) :
    assembledDrift (coefficients 2 P e) blankInput 0 blankEntry = 0 := by
  have hin : assembledInputs (coefficients 2 P e) blankInput 0 blankEntry =
      ![3 / 1000, 0] := by
    funext i
    rw [ConceptPreparation.formation_inputs]
    fin_cases i <;>
      norm_num [blankInput, blankEntry, mindRelation, mindActivity, Fin.sum_univ_two]
  funext c
  rcases c with ⟨i, j⟩ | (i | (⟨i, b, a⟩ | ⟨i, l⟩))
  · fin_cases i <;> fin_cases j <;>
      norm_num [assembledDrift, coefficients_presence, coefficients_drive, coefficients_beta,
        coefficients_gain, blankInput, blankEntry, mindRelation, mindActivity, mindTrace,
        mindValue, Fin.sum_univ_two]
  · simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, hin, Pi.zero_apply]
    rw [blank_sigma, blank_g]
    fin_cases i <;>
      norm_num [normalizedTarget, pool, blankEntry, mindActivity, Fin.sum_univ_two]
  · simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply,
      coefficients_response, assembledResidual, coefficients_reward]
    simp [blankEntry, mindValue]
  · simp only [assembledDrift, Sum.elim_inr, Pi.zero_apply]
    fin_cases i <;> simp [blankEntry, mindActivity, mindTrace]

theorem blankInput_nonneg : 0 ≤ blankInput := by
  intro i; fin_cases i <;> norm_num [blankInput]

theorem blankEntry_physical : PhysicalMindState blankEntry := by
  refine ⟨fun i ↦ ?_, fun i l ↦ ?_⟩
  · fin_cases i <;> norm_num [blankEntry, mindActivity]
  · fin_cases i <;> norm_num [blankEntry, mindTrace]

def blankStart : PhysicalState 2 1 Unit Unit := ⟨blankEntry, blankEntry_physical⟩

/-- The admitted CT1 mind on two contents with its original independent
constant innovations, the presentation as its world and the entering state. -/
def blankSetting (H : ℝ≥0) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources 2)) (hG : CompletedEquationGround G) :
    ConstantSetting H Ω 2 1 Unit Unit :=
  A595Carried.CT1.inputSetting H P he G hG (fun _ ↦ blankInput) measurable_const
    ‖blankInput‖ (norm_nonneg _) (fun _ ↦ le_rfl) (fun _ ↦ blankInput_nonneg) blankStart

def blankPath (H : ℝ≥0) : C(HorizonTime H, CoholdingExample.State 2) :=
  ContinuousMap.const _ blankEntry

theorem blankRegular (P : Parameters) : PhysicalCoefficientRegularity (coefficients 2 P 1) :=
  canonicalPresence_regular_of_primitives (mind 2 P 1).drift (admission 2 P one_pos).regular
    (admission 2 P one_pos).presence_derivative_lipschitz

/-- The box constant of the complete drift; the drift does not depend on the
innovation amplitude. -/
def blankL (P : Parameters) (δ : ℝ) : ℝ :=
  fullBoxLipschitz (coefficients 2 P 1) (blankRegular P) ‖blankInput‖ (‖blankEntry‖ + δ)

/-- The blank's unrecruited event: no native record, and on the whole horizon
its activity and both of its link families stay within κ. -/
def blankQuiet (C : ConstantSetting H Ω 2 1 Unit Unit) (κ : ℝ) : Set Ω :=
  {ω | (∀ c k, (((C.actual ω).native H c).search k).event = none) ∧
    ∀ t ∈ Icc 0 (H : ℝ), mindActivity ((C.actual ω).state t) 1 < κ ∧
      (∀ j, |mindRelation ((C.actual ω).state t) 1 j| < κ) ∧
      ∀ j, |mindRelation ((C.actual ω).state t) j 1| < κ}

/-- The blank is recruited by time H if it enters the aware set (bar 1/50) or one
of its links reaches l. -/
def blankRecruited (C : ConstantSetting H Ω 2 1 Unit Unit) (l : ℝ) : Set Ω :=
  {ω | ∃ t ∈ Icc 0 (H : ℝ), 1 / 50 ≤ mindActivity ((C.actual ω).state t) 1 ∨
    (∃ j, l ≤ |mindRelation ((C.actual ω).state t) 1 j|) ∨
      ∃ j, l ≤ |mindRelation ((C.actual ω).state t) j 1|}

theorem blank_corridor (H : ℝ≥0) (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources 2)) (hG : CompletedEquationGround G)
    {δ b : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 100) (hb : 0 < b)
    (hclose : 2 * b * Real.exp (2 * blankL P δ * H) < δ) :
    rawTube (blankSetting H P he G hG) (fun _ ↦ e) 0 b ≤ᵐ[G.μ]
      nativeCorridor (blankSetting H P he G hG) (blankPath H) δ := by
  let C := blankSetting H P he G hG
  have hy : ∀ t, PhysicalMindState (blankPath H t) := fun _ ↦ blankEntry_physical
  have href : ∀ t : HorizonTime H, referenceInnovation C.deterministic (blankPath H) hy t =
      noisyInclusion (fun j ↦ (0 : Noisy 2 1 Unit → ℝ → ℝ) j t) := by
    intro t
    have hq : ∀ s, quietForcing C.deterministic (blankPath H) s = 0 :=
      fun _ ↦ blank_drift_zero P e
    have h0 : (fun j ↦ (0 : Noisy 2 1 Unit → ℝ → ℝ) j t) = 0 := rfl
    rw [h0, map_zero]
    change blankEntry - blankEntry -
      (∫ s in (0 : ℝ)..(t : ℝ), quietForcing C.deterministic (blankPath H) s) = 0
    simp only [hq, intervalIntegral.integral_zero, sub_self]
  have hguard : ∀ t : HorizonTime H, ∀ z : PhysicalState 2 1 Unit Unit,
      ‖z.val - blankPath H t‖ < δ → ∀ c j, C.deterministic.guard c z j < 0 := by
    intro t z hz c j
    have hj : |mindActivity z.val j - mindActivity blankEntry j| < δ :=
      (norm_le_pi_norm (z.val - blankEntry) (.inr (.inl j))).trans_lt hz
    have hb₀ : mindActivity blankEntry j ≤ 1 / 20 := by
      fin_cases j <;> norm_num [blankEntry, mindActivity]
    have hx : mindActivity z.val j < 2 := by
      have := (abs_lt.mp hj).2; linarith
    change (mind 2 P e).reads.guards c z j < 0
    cases c
    · rw [action_guard]; linarith
    · rw [focus_guard]
      exact (min_le_right _ _).trans_lt (sub_neg.mpr hx)
  exact rawTube_native C (fun _ ↦ e) (fun v j ↦ scalarLoading_apply 2 he v j) 0 (blankPath H)
    hy rfl href (norm_nonneg blankEntry) hδ hb (fun _ ↦ le_rfl) hclose hguard

/-- Small positive innovations leave the blank unrecruited, whatever the
horizon of the member-only presentation. -/
theorem blank_small_noise (H : ℝ≥0) (P : Parameters)
    (G : EquationGround Ω (Sources 2)) (hG : CompletedEquationGround G)
    {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, ∀ he : 0 < e, e ≤ e₀ →
      ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ blankQuiet (blankSetting H P he G hG) κ ∧
        1 - η ≤ G.μ.real good := by
  let := G.probability
  let δ := min κ (1 / 100)
  have hδ : 0 < δ := lt_min hκ (by norm_num)
  have hδκ : δ ≤ κ := min_le_left _ _
  have hδ₁ : δ ≤ 1 / 100 := min_le_right _ _
  let b := δ / (4 * Real.exp (2 * blankL P δ * H))
  have hb : 0 < b := div_pos hδ (mul_pos (by norm_num) (Real.exp_pos _))
  have hclose : 2 * b * Real.exp (2 * blankL P δ * H) < δ := by
    have h4 : 2 * b * Real.exp (2 * blankL P δ * H) = δ / 2 := by
      dsimp only [b]; field_simp; ring
    rw [h4]; linarith
  obtain ⟨e₀, he₀, hall⟩ := A595Carried.CT1.conditional_tube_inner G H hη (half_pos hb)
  refine ⟨e₀, he₀, fun e he hemax ↦ ?_⟩
  let C := blankSetting H P he G hG
  have hinc : univ ∩ {ω | ∀ j, ∀ t ≤ H,
      |e * (G.brownian j (0 + t) ω - G.brownian j 0 ω)| ≤ b / 2} ≤ᵐ[G.μ]
      blankQuiet C κ := by
    filter_upwards [blank_corridor H P he G hG hδ hδ₁ hb hclose,
      ae_all_iff.mpr fun j ↦ (G.isBrownian j).eval_zero_ae_eq_zero] with ω hcor hzero hω
    have htube : ω ∈ rawTube C (fun _ ↦ e) 0 b := by
      intro j t ht
      have h := hω.2 j t ht
      rw [zero_add, hzero j, sub_zero] at h
      change |e * G.brownian j t ω - 0| < b
      rw [sub_zero]
      linarith
    obtain ⟨hnone, hnear⟩ := hcor htube
    refine ⟨hnone, fun t ht ↦ ?_⟩
    have hn := hnear t ht
    have hc (c : CoordinateIndex (Fin 2) 1 Unit Unit) :
        |(C.actual ω).state t c - blankEntry c| < δ :=
      (norm_le_pi_norm ((C.actual ω).state t - blankEntry) c).trans_lt hn
    refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · have h := hc (.inr (.inl 1))
      simp only [blankEntry] at h
      change mindActivity ((C.actual ω).state t) 1 < κ
      have := (abs_lt.mp h).2
      simp only [mindActivity]; norm_num at this; linarith
    · have h := hc (.inl (1, j))
      simp only [blankEntry] at h
      norm_num at h
      exact h.trans_le hδκ
    · have h := hc (.inl (j, 1))
      simp only [blankEntry] at h
      norm_num at h
      exact h.trans_le hδκ
  obtain ⟨good, hm, hsub, hmass⟩ :=
    hall e he hemax 0 univ (blankQuiet C κ) MeasurableSet.univ hinc
  refine ⟨good, hm, fun ω hω ↦ (hsub hω).2, ?_⟩
  have h1 : G.μ.real univ = 1 := by simp
  rwa [h1, mul_one] at hmass

/-- No presentation count is uniform: for every number n of presentations of
length ℓ, every link level l > 0 and every p > 0, some admitted positive
amplitude makes recruitment by nℓ less likely than p. -/
theorem blank_no_uniform_count (P : Parameters)
    (G : EquationGround Ω (Sources 2)) (hG : CompletedEquationGround G)
    (n : ℕ) (ℓ : ℝ≥0) {l p : ℝ} (hl : 0 < l) (hp : 0 < p) :
    ∃ e : ℝ, ∃ he : 0 < e,
      G.μ.real (blankRecruited (blankSetting (n * ℓ) P he G hG) l) < p := by
  let := G.probability
  have hκ : 0 < min l (1 / 50) := lt_min hl (by norm_num)
  obtain ⟨e₀, he₀, hall⟩ := blank_small_noise (n * ℓ) P G hG (half_pos hp) hκ
  obtain ⟨good, hm, hsub, hmass⟩ := hall e₀ he₀ le_rfl
  refine ⟨e₀, he₀, ?_⟩
  have hR : blankRecruited (blankSetting (n * ℓ) P he₀ G hG) l ⊆ goodᶜ := by
    intro ω hω hg
    obtain ⟨t, ht, h⟩ := hω
    obtain ⟨h1, h2, h3⟩ := (hsub hg).2 t ht
    have hl' := min_le_left l (1 / 50)
    have ha' := min_le_right l (1 / 50)
    rcases h with h | ⟨j, hj⟩ | ⟨j, hj⟩
    · linarith
    · linarith [h2 j]
    · linarith [h3 j]
  calc G.μ.real (blankRecruited (blankSetting (n * ℓ) P he₀ G hG) l)
      ≤ G.μ.real goodᶜ := measureReal_mono hR
    _ = 1 - G.μ.real good := by rw [measureReal_compl hm]; simp
    _ ≤ p / 2 := by linarith
    _ < p := half_lt_self hp

end
end MindFormal.A798CoPresentRecruit
