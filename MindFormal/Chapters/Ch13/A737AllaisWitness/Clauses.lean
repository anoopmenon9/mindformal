import MindFormal.Chapters.Ch13.A737AllaisWitness.Witness
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! 16.13.1 and 16.13.7: Allais's original pair made natively by the prepared
moving mind, at the (AC7) calibration with the `ζ = 1` common money reads and
at the second calibration with linear money. -/
namespace MindFormal.A737AllaisWitness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A617Choice A730ValueChoice
  A730ValueChoice.Coefficients DescriptionWeightsAlgebra
open scoped NNReal

/-- Each content's amount in units of 100 million: A_o's 100 (`4`); B_o's 500,
100, 0 (`5, 6, 7`); C_o's 100, 0 (`8, 9`); D_o's 500, 0 (`10, 11`); every other
content carries none. -/
def amount (i : Fin 16) : ℝ :=
  if i = 4 ∨ i = 6 ∨ i = 8 then 1 else if i = 5 ∨ i = 10 then 5 else 0

/-- The option output each outcome code is linked to. -/
def owner (j : Fin 16) : Fin 16 :=
  if j = 4 then 12 else if j = 5 ∨ j = 6 ∨ j = 7 then 13 else if j = 8 ∨ j = 9 then 14 else 15

/-- Every bank and every option link reads only its code's amount, through
one common money read `R` with `R 0 = 0`. -/
theorem money_reads {c : Cal} {R : ℝ → ℝ} (hs : c.Gs = R 1) (hh : c.Gh = R 5) (h0 : R 0 = 0) :
    (∀ i b, vbank c i b = if b = 0 then R (amount i) else 0) ∧
    ∀ i j : Fin 16, 4 ≤ j.val → j.val < 12 →
      Wbar c i j = if i = owner j then 200 * R (amount j) / c.χ else 0 := by
  refine ⟨fun i b ↦ ?_, fun i j hj4 hj12 ↦ ?_⟩
  · unfold vbank amount
    split_ifs <;> simp_all
  · fin_cases j <;> simp at hj4 hj12 <;> simp [Wbar, owner, amount, Cal.coef, hs, hh, h0]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : PageFamily.Coord 16 → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

/-- The prepared mind of a calibration: admitted, learning on both value
kinds at unequal positive rates, positive original noise on every activity,
link and value row, entering almost surely in its prepared state, whose banks
and option links read only amounts through one common money read. -/
theorem prepared {c : Cal} (F : Facts c) {R : ℝ → ℝ} (hs : c.Gs = R 1) (hh : c.Gh = R 5)
    (h0 : R 0 = 0) {ε ς : ℝ} (he : 0 < ε) (hσ : 0 < ς) :
    (experiment hB hnull F he hσ).observed.member () = mindOf F he hσ ∧
    InstanceAdmission (mindOf F he hσ) ∧
    (∀ b, 0 < (mindOf F he hσ).η b) ∧ (mindOf F he hσ).η 0 ≠ (mindOf F he hσ).η 1 ∧
    (∀ z, (∀ i, 0 < (mindOf F he hσ).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
      (∀ i j, 0 < (mindOf F he hσ).amplitude z (.inl (i, j)) (.inl (i, j))) ∧
      (∀ i b t, 0 < (mindOf F he hσ).amplitude z (.inr (.inr (.inl (i, b, t))))
        (.inr (.inr (.inl (i, b, t)))))) ∧
    (∀ᵐ ω ∂μ, (experiment hB hnull F he hσ).observed.path () 0 ω = startState c) ∧
    (∀ i, startState c (.inr (.inl i)) = if i = 2 then c.χ else 0) ∧
    (∀ i b, startState c (.inr (.inr (.inl (i, b, ())))) = if b = 0 then R (amount i) else 0) ∧
    ∀ i j : Fin 16, 4 ≤ j.val → j.val < 12 →
      startState c (.inl (i, j)) = if i = owner j then 200 * R (amount j) / c.χ else 0 := by
  have hm := money_reads hs hh h0
  have hA := DescriptionFamily.admission (params F he hσ) false true
  exact ⟨rfl, hA, hA.learning_positive, DescriptionFamily.rates_differ _ false true,
    DescriptionFamily.noise_positive _ false true, experiment_initial hB hnull F he hσ,
    fun _ ↦ rfl, hm.1, hm.2⟩

/-- For every `0 < Q < 1`, strictly positive rates and original noise for
which both original choices are made on one run with probability `≥ 1 − Q`:
the first act is A_o within the first response window, the next is D_o within
the second. -/
theorem choices {c : Cal} (F : Facts c) {Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) :
    ∃ ε ς : ℝ, ∃ he : 0 < ε, ∃ hσ : 0 < ς,
      ∃ good : Set Ω, MeasurableSet good ∧ 1 - Q ≤ μ.real good ∧ ∀ ω ∈ good,
        (∃ t ∈ Icc (2 * dd) (2 * dd + 1),
          ((experiment hB hnull F he hσ).observed.records Hall ω () false).val.val 0 =
            (t, Sum.inl 12)) ∧
        (∃ t ∈ Icc (4 * dd + 11) (4 * dd + 12),
          ((experiment hB hnull F he hσ).observed.records Hall ω () false).val.val 1 =
            (t, Sum.inl 15)) := by
  obtain ⟨ε, ς, he, hσ, good, hm, hp, hg⟩ := witness hB hnull F hQ0 hQ1
  have hK : 0 < Real.log F.K := Real.log_pos F.K_gt
  refine ⟨ε, ς, he, hσ, good, hm, hp, fun ω hω ↦ ?_⟩
  obtain ⟨⟨t, ht, h1⟩, ⟨u, hu, h2⟩⟩ := hg ω hω
  exact ⟨⟨t, ⟨by linarith [ht.1], ht.2⟩, h1⟩, ⟨u, ⟨by linarith [hu.1], hu.2⟩, h2⟩⟩

/-- 16.13.1 (AC17–AC19, AO9–AO11). Allais's original choices, A_o over B_o and
D_o over C_o, are made natively without a certainty-word value and with common
learned reference money reads. The reads are the `ζ = 1` curve's
`G(1) = 1`, `G(5) = 5/3`, `G(0) = 0` (100 and 500 million, zero gain). The
prepared finite mind (sixteen contents, sixteen-by-sixteen links, two value
kinds, the (AC7) field `g = 2/25`) is admitted, learns on both kinds at unequal
strictly positive rates, and has strictly positive original noise on every
activity, link and value row. It enters almost surely in its prepared state:
the task cue at `χ`, every bank and every option link the common read of its
code's amount alone (A_o's sure 100 reads as every other 100, every non-amount
content reads zero), the task inhibiting every output at `−4`. The world shows
A_o then B_o, a response window, a blank, C_o then D_o and a second window,
each reading of length `d = log(200/199)`, with strictly causal pulses after
every act. For every `0 < Q < 1` there are strictly positive learning and
noise rates for which, on the revised complete continuation certificate (the
complete native experiment of this mind and world on any original ground),
with probability at least `1 − Q` the first act is A_o within `[2d, 2d + 1]`
and the next act is D_o within `[4d + 11, 4d + 12]`. -/
@[clause "16.13" 1]
theorem result_16_13_1_L737 {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {B : PageFamily.Coord 16 → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    (cal1.g = 2 / 25 ∧ cal1.χ = 21 / 50 ∧
      cal1.Gs = gainCurve 2 1 1 1 ∧ cal1.Gh = gainCurve 2 1 1 5 ∧ gainCurve 2 1 1 0 = 0 ∧
      gainCurve 2 1 1 1 = 1 ∧ gainCurve 2 1 1 5 = 5 / 3) ∧
    (∀ ε ς : ℝ, ∀ (he : 0 < ε) (hσ : 0 < ς),
      (experiment hB hnull facts1 he hσ).observed.member () = mindOf facts1 he hσ ∧
      InstanceAdmission (mindOf facts1 he hσ) ∧
      (∀ b, 0 < (mindOf facts1 he hσ).η b) ∧
      (mindOf facts1 he hσ).η 0 ≠ (mindOf facts1 he hσ).η 1 ∧
      (∀ z, (∀ i, 0 < (mindOf facts1 he hσ).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
        (∀ i j, 0 < (mindOf facts1 he hσ).amplitude z (.inl (i, j)) (.inl (i, j))) ∧
        (∀ i b t, 0 < (mindOf facts1 he hσ).amplitude z (.inr (.inr (.inl (i, b, t))))
          (.inr (.inr (.inl (i, b, t)))))) ∧
      (∀ᵐ ω ∂μ, (experiment hB hnull facts1 he hσ).observed.path () 0 ω = startState cal1) ∧
      (∀ i, startState cal1 (.inr (.inl i)) = if i = 2 then cal1.χ else 0) ∧
      (∀ i b, startState cal1 (.inr (.inr (.inl (i, b, ())))) =
        if b = 0 then gainCurve 2 1 1 (amount i) else 0) ∧
      (∀ i j : Fin 16, 4 ≤ j.val → j.val < 12 → startState cal1 (.inl (i, j)) =
        if i = owner j then 200 * gainCurve 2 1 1 (amount j) / cal1.χ else 0) ∧
      (∀ i : Fin 16, 12 ≤ i.val → startState cal1 (.inl (i, 2)) = -4)) ∧
    ∀ Q : ℝ, 0 < Q → Q < 1 →
      ∃ ε ς : ℝ, ∃ he : 0 < ε, ∃ hσ : 0 < ς,
        ∃ good : Set Ω, MeasurableSet good ∧ 1 - Q ≤ μ.real good ∧ ∀ ω ∈ good,
          (∃ t ∈ Icc (2 * dd) (2 * dd + 1),
            ((experiment hB hnull facts1 he hσ).observed.records Hall ω () false).val.val 0 =
              (t, Sum.inl 12)) ∧
          (∃ t ∈ Icc (4 * dd + 11) (4 * dd + 12),
            ((experiment hB hnull facts1 he hσ).observed.records Hall ω () false).val.val 1 =
              (t, Sum.inl 15)) := by
  have g1 : gainCurve 2 1 1 1 = 1 := by norm_num [gainCurve]
  have g5 : gainCurve 2 1 1 5 = 5 / 3 := by norm_num [gainCurve]
  have g0 : gainCurve 2 1 1 0 = 0 := by norm_num [gainCurve]
  have hs : cal1.Gs = gainCurve 2 1 1 1 := by rw [g1]; rfl
  have hh : cal1.Gh = gainCurve 2 1 1 5 := by rw [g5]; rfl
  refine ⟨⟨rfl, by norm_num [Cal.χ, cal1], hs, hh, g0, g1, g5⟩, fun ε ς he hσ ↦ ?_,
    fun Q hQ0 hQ1 ↦ choices hB hnull facts1 hQ0 hQ1⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := prepared hB hnull facts1 hs hh g0 he hσ
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun i hi ↦ ?_⟩
  have hd : i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by fin_cases i <;> simp_all
  change Wbar cal1 i 2 = -4
  unfold Wbar
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hd⟩)]

/-- 16.13.7 (AC17–AC19 at the second calibration). Flattening is not necessary
across admitted description fields: the second single common calibration
`g = 9/80`, `χ = 31/80`, with the same mention supports `1 + 4p` and outside
load (`z∘ = 1, z_p = 4, L = 5`, pools 10, 11, 12), realizes the original pair
with linear money `G_h = 5 G_s`. The score pair holds at every `G_s > 0`; B_o's
zero-valued outcome at `.01` sits strictly below the cutoff, so its coefficient
is clipped to zero while its support `26/25` stays in the pool `12` and the
world shows it throughout B_o's reading. Every reading phase's supports equal
the first calibration's. Its revised all-moving native certificate: the same
prepared mind and world at this calibration, with banks and links the linear
reads of the amounts, are admitted with strictly positive learning and
original noise. For every `0 < Q < 1`, with probability at least `1 − Q`, the
first act is A_o within `[2d, 2d + 1]` and the next is D_o within
`[4d + 11, 4d + 12]` on the complete native experiment. -/
@[clause "16.13" 7]
theorem result_16_13_7_L737 {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {B : PageFamily.Coord 16 → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    (cal2.g = 9 / 80 ∧ cal2.χ = 31 / 80 ∧ (31 / 80 : ℝ) = (1 + 4) / famPool 1 4 5 1 - 9 / 80 ∧
      famPool 1 4 5 1 = 10 ∧ famPool 1 4 5 2 = 11 ∧ famPool 1 4 5 3 = 12 ∧
      cal2.Gs = 1 ∧ cal2.Gh = 5 * cal2.Gs) ∧
    (∀ Gs : ℝ, 0 < Gs → (actual 1 4 5 (9 / 80) (31 / 80)).Pair (5 * Gs) Gs 0) ∧
    (fam 1 4 5 (9 / 80) (31 / 80) 3 (1 / 100) = 0 ∧
      (1 + 4 * (1 / 100)) / famPool 1 4 5 3 - 9 / 80 < 0 ∧
      ∀ t, dd ≤ t → t < 2 * dd → zbar cal2 t 7 = 26 / 25 ∧ zpool cal2 t = 12) ∧
    (∀ k : Fin 7, k ≠ 2 → k ≠ 6 → ∀ t, phaseSupport cal2 k t = phaseSupport cal1 k t) ∧
    (∀ ε ς : ℝ, ∀ (he : 0 < ε) (hσ : 0 < ς),
      (∀ (t : ℝ≥0) (ω : Ω), dd ≤ t → t < 2 * dd →
        (experiment hB hnull facts2 he hσ).observed.input t ω () 7 = 26 / 25) ∧
      (experiment hB hnull facts2 he hσ).observed.member () = mindOf facts2 he hσ ∧
      InstanceAdmission (mindOf facts2 he hσ) ∧
      (∀ b, 0 < (mindOf facts2 he hσ).η b) ∧
      (mindOf facts2 he hσ).η 0 ≠ (mindOf facts2 he hσ).η 1 ∧
      (∀ z, (∀ i, 0 < (mindOf facts2 he hσ).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
        (∀ i j, 0 < (mindOf facts2 he hσ).amplitude z (.inl (i, j)) (.inl (i, j))) ∧
        (∀ i b t, 0 < (mindOf facts2 he hσ).amplitude z (.inr (.inr (.inl (i, b, t))))
          (.inr (.inr (.inl (i, b, t)))))) ∧
      (∀ᵐ ω ∂μ, (experiment hB hnull facts2 he hσ).observed.path () 0 ω = startState cal2) ∧
      (∀ i, startState cal2 (.inr (.inl i)) = if i = 2 then cal2.χ else 0) ∧
      (∀ i b, startState cal2 (.inr (.inr (.inl (i, b, ())))) =
        if b = 0 then amount i else 0) ∧
      (∀ i j : Fin 16, 4 ≤ j.val → j.val < 12 → startState cal2 (.inl (i, j)) =
        if i = owner j then 200 * amount j / cal2.χ else 0)) ∧
    ∀ Q : ℝ, 0 < Q → Q < 1 →
      ∃ ε ς : ℝ, ∃ he : 0 < ε, ∃ hσ : 0 < ς,
        ∃ good : Set Ω, MeasurableSet good ∧ 1 - Q ≤ μ.real good ∧ ∀ ω ∈ good,
          (∃ t ∈ Icc (2 * dd) (2 * dd + 1),
            ((experiment hB hnull facts2 he hσ).observed.records Hall ω () false).val.val 0 =
              (t, Sum.inl 12)) ∧
          (∃ t ∈ Icc (4 * dd + 11) (4 * dd + 12),
            ((experiment hB hnull facts2 he hσ).observed.records Hall ω () false).val.val 1 =
              (t, Sum.inl 15)) := by
  obtain ⟨h11, h310, h389, h211, h210, h301⟩ := cal2_weights
  have hχ : cal2.χ = 31 / 80 := by norm_num [Cal.χ, cal2]
  have hs : cal2.Gs = id 1 := rfl
  have hh : cal2.Gh = id 5 := rfl
  have hpools : famPool 1 4 5 1 = 10 ∧ famPool 1 4 5 2 = 11 ∧ famPool 1 4 5 3 = 12 := by
    norm_num [famPool]
  refine ⟨⟨rfl, hχ, by rw [hpools.1]; norm_num, hpools.1, hpools.2.1, hpools.2.2, rfl,
      by norm_num [cal2]⟩, fun Gs hGs ↦ ?_, ⟨?_, by rw [hpools.2.2]; norm_num, fun t h1 h2 ↦ ?_⟩,
    fun k hk2 hk6 t ↦ ?_, fun ε ς he hσ ↦ ?_, fun Q hQ0 hQ1 ↦ choices hB hnull facts2 hQ0 hQ1⟩
  · have hw2 : 0 < fam 1 4 5 (9 / 80) (31 / 80) 2 (10 / 100) := by
      simp only [Cal.w, hχ, show cal2.g = 9 / 80 from rfl] at h210; rw [h210]; norm_num
    have hw3 : 0 < fam 1 4 5 (9 / 80) (31 / 80) 3 (10 / 100) := by
      simp only [Cal.w, hχ, show cal2.g = 9 / 80 from rfl] at h310; rw [h310]; norm_num
    rw [(pair_iff_ratio (actual 1 4 5 (9 / 80) (31 / 80)) (Gh := 5 * Gs) rfl hGs hw3 hw2).1]
    simp only [Cal.w, hχ, show cal2.g = 9 / 80 from rfl] at h11 h210 h211 h310 h389
    have h5 : 5 * Gs / Gs = 5 := by field_simp
    simp only [actual, h11, h210, h211, h310, h389, h5]
    norm_num
  · simpa only [Cal.w, hχ, show cal2.g = 9 / 80 from rfl] using h301
  · have hp := phaseOf_1 h1 h2
    refine ⟨by rw [zbar_eq, hp]; simp [phaseSupport], ?_⟩
    exact (zpool_phase cal2 t).2.1 hp
  · fin_cases k <;> first | exact absurd rfl hk2 | exact absurd rfl hk6 | rfl
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := prepared hB hnull facts2 hs hh rfl he hσ
    refine ⟨fun t ω ht1 ht2 ↦ ?_, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    obtain ⟨h, heq⟩ := experiment_input hB hnull facts2 he hσ t ω
    rw [heq]
    have hp := phaseOf_1 ht1 ht2
    simp [emitInput, ubar_eq, hp, phaseInput, phaseSupport, ports, pulseReturn]

end
end MindFormal.A737AllaisWitness
