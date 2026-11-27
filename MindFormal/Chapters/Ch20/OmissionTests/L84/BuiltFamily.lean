import MindFormal.Chapters.Ch20.OmissionTests.L84.CertifiedPair

set_option linter.style.header false

/-! The admitted omission family, with complete coefficients, carried
state, strict native query and accuracy bill. These predicates spell out
the conclusions; no certificate or desired native event is an input. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam)
variable {Ω : Type*} [MeasurableSpace Ω]

def pairedSourceCertificate (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) : Prop :=
    let S := fun b ↦ (pairedExperiment hν hlam G hG (pairedNoise hν hlam)
      (paired_noise_positive hν hlam) b).data.toPhysicalBrownianData
    ∃ good : Set Ω, MeasurableSet good ∧ 1-pairedFailure ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        (∀ t ∈ Icc (0 : ℝ) 3,
          ((S true).globalData ω).e t 0 = 0 ∧
          7/10 ≤ actualLoss ((S true).globalData ω) 0 2 t ∧
          actualForcing ((S true).globalData ω) 0 2 t ≤ 90) ∧
        (∀ t ∈ Icc (0 : ℝ) 3,
          (849/1000 ≤ ((S true).globalData ω).x t 2 ∧
            ((S true).globalData ω).x t 2 ≤ 851/1000) ∧
          (849/1000 ≤ mindTrace (((S true).globalData ω).state t) 2 () ∧
            mindTrace (((S true).globalData ω).state t) 2 () ≤ 851/1000)) ∧
        (∀ t ∈ Icc (0 : ℝ) 3,
          ((S true).globalData ω).pulse t = heldMode (some 2) ∧
          |((S true).globalData ω).W t 2 2| < 5) ∧
        ((S true).globalData ω).W 3 0 2 ≤ continuedEnvelope (20*pairedNoise hν hlam) ∧
        |((S false).globalData ω).W 4 0 2-10000| ≤ 1/50 ∧
        |((S true).globalData ω).W 4 0 2-((S true).globalData ω).W 3 0 2| ≤ 3/100 ∧
        ((S true).globalData ω).W 4 0 2 ≤ continuedEnvelope (20*pairedNoise hν hlam)+3/100 ∧
        continuedEnvelope (20*pairedNoise hν hlam)+3/100 < 1400 ∧
        (∀ b, |((S b).globalData ω).W 4 1 3-4000| ≤ 1/50) ∧
        (∀ b, (∀ i, ((S b).globalData ω).x 4 i ≤ 1/10^10) ∧
          (∀ i, mindTrace (((S b).globalData ω).state 4) i () ≤ 1/100000) ∧
          (∀ t ∈ Icc (0 : ℝ) 5, ∀ i,
            |mindValue (((S b).globalData ω).state t) i 0 ()| ≤ 1/500)) ∧
        (∀ b,
          (∀ t ∈ Icc (4 : ℝ) (4 + queryDuration ν),
            ((S b).globalData ω).target (if b then 0 else 1) t < 19/200) ∧
          (∀ t ∈ Icc (4+10/(ν : ℝ)) (4 + queryDuration ν),
            21/200 < ((S b).globalData ω).target (if b then 1 else 0) t)) ∧
        (∀ b, ∀ t ∈ Icc (0 : ℝ) 5, ∀ i,
          |((S b).globalData ω).reads.scores false (((S b).globalData ω).realPath t) i-
            ((S b).globalData ω).x t i|+4*(20*pairedNoise hν hlam) < 1/200) ∧
        (∀ b, ∃ t ∈ Icc (4 : ℝ) (4 + queryDuration ν),
          ((((S b).globalData ω).native 5 false).search 0).event =
            some (t,if b then 1 else 0)) ∧
        7998 < ((S false).globalData ω).W 4 0 2-((S true).globalData ω).W 4 0 2

def pairedAccuracyCertificate (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) : Prop :=
    MeasurableSet {ω | (pairedOutput hν hlam G hG false ω).2 = Sum.inl (0 : Fin 6)} ∧
    MeasurableSet {ω | (pairedOutput hν hlam G hG true ω).2 = Sum.inl (0 : Fin 6)} ∧
    1-pairedFailure ≤ G.μ.real
      {ω | (pairedOutput hν hlam G hG false ω).2 = Sum.inl (0 : Fin 6)} ∧
    G.μ.real {ω | (pairedOutput hν hlam G hG true ω).2 = Sum.inl (0 : Fin 6)} ≤ pairedFailure ∧
    1-2*pairedFailure ≤
      G.μ.real {ω | (pairedOutput hν hlam G hG false ω).2 = Sum.inl (0 : Fin 6)}-
      G.μ.real {ω | (pairedOutput hν hlam G hG true ω).2 = Sum.inl (0 : Fin 6)} ∧
    0 < 1-2*pairedFailure

def builtOmissionFamily (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) : Prop :=
  0 < pairedNoise hν hlam ∧
  InstanceAdmission (exposureInstance hν hlam (pairedNoise hν hlam)) ∧
  (∀ z : InstanceArguments 6 1 Unit Unit,
    (∀ i j, (exposureInstance hν hlam (pairedNoise hν hlam)).amplitude z (.inl (i,j)) () =
      pairedNoise hν hlam) ∧
    (∀ i, (exposureInstance hν hlam (pairedNoise hν hlam)).amplitude z (.inr (.inl i)) () =
      pairedNoise hν hlam) ∧
    (∀ i, (exposureInstance hν hlam (pairedNoise hν hlam)).amplitude z
      (.inr (.inr (.inl (i,0,())))) () = pairedNoise hν hlam) ∧
    (∀ i, (exposureInstance hν hlam (pairedNoise hν hlam)).amplitude z
      (.inr (.inr (.inr (i,())))) () = 0)) ∧
  ((exposureInstance hν hlam (pairedNoise hν hlam)).drift.β ∈ Ioo (0 : ℝ) 1) ∧
  (∀ t, (3 : ℝ) ≤ t → pairedInput false t = pairedInput true t) ∧
  (∀ t, t < (3 : ℝ) → ∀ i, i ≠ (2 : Fin 6) → pairedInput false t i = pairedInput true t i) ∧
  (∀ b t, pairedInput b t 0 = 0 ∧ pairedInput b t 1 = 0 ∧ pairedInput b t 5 = 0) ∧
  (0 < queryDuration ν ∧ queryDuration ν < 1) ∧
  (0 ≤ pairedFailure ∧ pairedFailure < 1/2) ∧
  pairedSourceCertificate hν hlam G hG ∧
  (0 < 1400-90/(7/10 : ℝ)-2*(20*pairedNoise hν hlam)-3/100 ∧
    1400-90/(7/10 : ℝ)-2*(20*pairedNoise hν hlam)-3/100 < 10000-90/(7/10 : ℝ) ∧
    Real.log ((10000-90/(7/10 : ℝ))/
      (1400-90/(7/10 : ℝ)-2*(20*pairedNoise hν hlam)-3/100))/(7/10) < 3) ∧
  pairedAccuracyCertificate hν hlam G hG

theorem built_omission_family (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (hνlarge : (10 ^ 60 : ℝ) ≤ (ν : ℝ)) (hLam : (lam : ℝ) = 10 ^ 15) :
    builtOmissionFamily hν hlam G hG := by
  refine ⟨paired_noise_positive hν hlam,
    exposure_admission hν hlam (paired_noise_positive hν hlam),?_,?_,
    fun _ ht ↦ paired_input_common ht,
    fun _ ht i hi ↦ paired_input_only_cue ht i hi,paired_input_labels,?_,paired_failure_small,
    paired_source_coefficients_event hν hlam G hG hνlarge hLam,
    continued_envelope_cutoff (mul_nonneg (by norm_num) (paired_noise_positive hν hlam).le)
      (paired_noise_small hν hlam),paired_native_probability hν hlam G hG hνlarge hLam⟩
  · intro z
    apply omissionData_noise (exposureData ν lam 1)
      (exposureData_admissible hν hlam (by norm_num)) (pairedNoise hν hlam) _ z
    intro c
    rcases c with c | (c | (c | c)) <;> simp [exposureData,omissionData]
  · rw [omission_beta hν hlam]
    norm_num [exposureBeta]
  · refine ⟨query_duration_positive hν,?_⟩
    rw [queryDuration,div_lt_iff₀ (by exact_mod_cast hν : (0 : ℝ) < (ν : ℝ))]
    linarith

theorem omission_family_nonempty (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    ∃ ν lam : ℚ, ∃ hν : 0 < ν, ∃ hlam : 0 < lam, builtOmissionFamily hν hlam G hG := by
  refine ⟨10^60,10^15,by norm_num,by norm_num,?_⟩
  apply built_omission_family
  · norm_num
  · norm_num

end
end MindFormal.OmissionTests.L84
