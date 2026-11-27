import MindFormal.Example.PageBankInterfaceStep
set_option linter.style.header false

/-! The interface hold is outer-measured only on failures. Independence is
used only for innovations against the proved stopped state certificates. -/
namespace MindFormal.PageBank.InWorld
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
variable (P : Program M n) (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G)
  (H : ℝ≥0)
local notation "s" => noiseScale p
local notation "hs" => noiseScale_pos hp hp1
variable (W : ConstructedWorld
  (PageFamily.mind (parameters (noiseScale p) (noiseScale_pos hp hp1))) G)

local notation "bank" => experimentWorld P s hs G hG H W
local notation "clock" => blockClock P s hs G hG H W
local notation "C" => certificates P s hs G hG H W
local notation "I" => blockAgreement P s hs G hG H W
local notation "bad" => blockExcursion P s hs G hG H W

/-- The twelve-row innovation price on all the preceding state certificates.
The constant-loading independence theorem is cited, not assumed. -/
theorem certificate_excursion_bill (K : Set Ω)
    (hK : MeasurableSet[G.filtration 0] K)
    (hH : (1 / 100 : ℝ) + n * (1 / 5) ≤ H) (j : Fin n) :
    G.μ.real (C K j ∩ bad j) ≤ p * G.μ.real (C K j) := by
  have := G.probability
  have hi := (bank).ownExcursion_indep (PageFamily.constantNoise (parameters s hs))
    billedRow (fun _ ↦ 1 / 1000) (blockClock_stopping P s hs G hG H W j)
    (1 / 5) (block_horizon P s hs G hG H W hH j.isLt)
    (certificates_known P s hs G hG H W K hK hH j j.isLt.le)
  have he : G.μ.real (C K j ∩ bad j) = G.μ.real (C K j) * G.μ.real (bad j) := by
    have hh : G.μ.real (bad j ∩ C K j) = G.μ.real (bad j) * G.μ.real (C K j) := by
      simpa only [Measure.real, ENNReal.toReal_mul, blockExcursion, experimentWorld,
        PageFamily.experimentWorld] using
        congrArg ENNReal.toReal hi.measure_inter_eq_mul
    rwa [inter_comm, mul_comm] at hh
  have hb := excursion_price P s hs G hG H W
    (blockClock_stopping P s hs G hG H W j) (1 / 5) (by norm_num)
    (block_horizon P s hs G hG H W hH j.isLt)
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, block_bill hp hp1] at hb
  rw [he, mul_comm p]
  exact mul_le_mul_of_nonneg_left hb measureReal_nonneg

/-- Subadditivity charges presentation disagreement without any measurable
projection. The conditioning event contains K and every preceding certificate. -/
theorem certificate_failure_bill (K : Set Ω)
    (hK : MeasurableSet[G.filtration 0] K)
    (hH : (1 / 100 : ℝ) + n * (1 / 5) ≤ H) (j : Fin n) {ε : ℝ}
    (hI : G.μ.real (C K j \ I j) ≤ ε * G.μ.real (C K j)) :
    G.μ.real (C K j \ C K (j.val + 1)) ≤ (p + ε) * G.μ.real (C K j) := by
  have := G.probability
  have hmono : G.μ.real (C K j \ C K (j.val + 1)) ≤
      G.μ.real ((C K j ∩ bad j) ∪ (C K j \ I j)) := by
    apply ENNReal.toReal_mono (by finiteness)
    apply measure_mono_ae
    filter_upwards [physicalBrownian_good_ae (bank).own.data.toPhysicalNoiseData]
      with ω hω
    rintro ⟨hc, hn⟩
    by_cases hb : ω ∈ bad j
    · exact Or.inl ⟨hc, hb⟩
    · apply Or.inr
      refine ⟨hc, fun hagree ↦ ?_⟩
      exact hn (certificates_step P s hs G hG H W K j hω hc hb hagree).1
  have hu := measureReal_union_le (μ := G.μ) (C K j ∩ bad j) (C K j \ I j)
  have hb := certificate_excursion_bill P p hp hp1 G hG H W K hK hH j
  nlinarith

/-- The combined conditional bill includes null prefixes, whose ratio is zero. -/
theorem certificate_conditional_bill (K : Set Ω)
    (hK : MeasurableSet[G.filtration 0] K)
    (hH : (1 / 100 : ℝ) + n * (1 / 5) ≤ H) (j : Fin n) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hI : G.μ.real (C K j \ I j) ≤ ε * G.μ.real (C K j)) :
    G.μ.real (C K j \ C K (j.val + 1)) / G.μ.real (C K j) ≤ p + ε := by
  by_cases hz : G.μ.real (C K j) = 0
  · rw [hz, div_zero]
    linarith
  · apply (div_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz))).mpr
    exact certificate_failure_bill P p hp hp1 G hG H W K hK hH j hI

/-- One step of the survival product; the next state certificate is measurable
by construction, while the agreement set is used only through its failure hold. -/
theorem certificate_mass_step (K : Set Ω)
    (hK : MeasurableSet[G.filtration 0] K)
    (hH : (1 / 100 : ℝ) + n * (1 / 5) ≤ H) (j : Fin n) {ε : ℝ}
    (hI : G.μ.real (C K j \ I j) ≤ ε * G.μ.real (C K j)) :
    (1 - p - ε) * G.μ.real (C K j) ≤ G.μ.real (C K (j.val + 1)) := by
  have := G.probability
  have hm := (blockClock_stopping P s hs G hG H W (j.val + 1)).measurableSpace_le _
    (certificates_known P s hs G hG H W K hK hH (j.val + 1) j.isLt)
  have hd := measureReal_sdiff (μ := G.μ)
    (certificates_antitone P s hs G hG H W K (Nat.le_succ j.val)) hm
  have hb := certificate_failure_bill P p hp hp1 G hG H W K hK hH j hI
  rw [hd] at hb
  linarith

/-- Wrong initial marks and wrong header presentation are charged together
with p₀. No separate measurability or independence hold is imposed on either error. -/
theorem certificate_initial_mass (K : Set Ω)
    (hK : MeasurableSet[G.filtration 0] K)
    (hH : (1 / 100 : ℝ) + n * (1 / 5) ≤ H) {ε₀ : ℝ}
    (hI₀ : G.μ.real (Kᶜ ∪ (headerAgreement P s hs G hG H W)ᶜ) ≤ ε₀) :
    1 - 24 * (p / 24) ^ 20 - ε₀ ≤ G.μ.real (C K 0) := by
  have := G.probability
  let A := (bank).ownExcursion billedRow (fun _ ↦ 1 / 1000) (fun _ ↦ 0) (1 / 100)
  have hhor : ∀ᵐ ω ∂G.μ, (0 : ℝ≥0) + 1 / 100 ≤ H := by
    apply Eventually.of_forall
    intro _
    have hn : (0 : ℝ) ≤ n * (1 / 5) := by positivity
    exact_mod_cast (show (0 : ℝ) + 1 / 100 ≤ H by linarith)
  have hb := excursion_price P s hs G hG H W
    (isStoppingTime_const G.filtration 0) (1 / 100) (by norm_num) hhor
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, header_bill hp hp1] at hb
  have hmono : G.μ.real (C K 0)ᶜ ≤
      G.μ.real (A ∪ (Kᶜ ∪ (headerAgreement P s hs G hG H W)ᶜ)) := by
    apply ENNReal.toReal_mono (by finiteness)
    apply measure_mono_ae
    filter_upwards [physicalBrownian_good_ae (bank).own.data.toPhysicalNoiseData]
      with ω hω
    intro hn
    by_cases hbad : ω ∈ A
    · exact Or.inl hbad
    · apply Or.inr
      by_contra hnot
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
      have hk : ω ∈ K := hnot.1
      have hi : ω ∈ headerAgreement P s hs G hG H W := hnot.2
      apply hn
      refine ⟨hk, headerReady_of_small P s hs G hG H W ω
        (header_input P s hs G hG H W hi) ?_ ?_⟩
      · intro r hr i
        have hh := driver_of_no_excursion P s hs G hG H W hω hbad
          (by simpa using hr) (.inr i)
        simpa only [billedRow, ((bank).supportHistory ω).driver_zero,
          Pi.zero_apply, sub_zero] using hh
      · intro r hr i l
        have hh := driver_of_no_excursion P s hs G hG H W hω hbad
          (by simpa using hr) (.inl (i, l))
        simpa only [billedRow, ((bank).supportHistory ω).driver_zero,
          Pi.zero_apply, sub_zero] using hh
  have hu := measureReal_union_le (μ := G.μ) A
    (Kᶜ ∪ (headerAgreement P s hs G hG H W)ᶜ)
  have hm := (blockClock_stopping P s hs G hG H W 0).measurableSpace_le _
    (certificates_known P s hs G hG H W K hK hH 0 (Nat.zero_le n))
  have hcomp := probReal_add_probReal_compl (μ := G.μ) hm
  change G.μ.real A ≤ 24 * (p / 24) ^ 20 at hb
  linarith

end
end MindFormal.PageBank.InWorld
