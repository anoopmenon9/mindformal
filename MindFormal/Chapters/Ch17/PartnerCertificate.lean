import MindFormal.Chapters.Ch17.PartnerWriter
import MindFormal.Chapters.Ch15.StoppedComparison
import MindFormal.Chapters.Ch15.NativeTube
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.PartnerInformation
noncomputable section
open Set MeasureTheory
open ItoFiltration
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The writer certificate and native probe on one continuing own-noise
history. A probe's full activity/background margins are required in addition
to the learned relation; no relation sign is silently made an output. -/
theorem writer_native_probe {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (H : ℝ≥0) (k : ℕ) (R χ : ℝ)
    (ell : T → Fin n → ℝ) (i : Fin N)
    (p m cue : Fin N) (training star trainingNoise : ℝ)
    (training_nonnegative : 0 ≤ training)
    (training_before : training ≤ R)
    (training_excitation : ∀ t ∈ Icc 0 training,
      damping (E.supportHistory ω) p m t*star ≤ signedForcing (E.supportHistory ω) p m cue t)
    (training_innovation : ∀ t ∈ Icc 0 training,
      |contrastNoise (E.supportHistory ω) p m cue t| ≤ trainingNoise)
    (lower : Fin N → ℝ → ℝ) (absolute : ℝ → ℝ)
    (d bv : Fin N → ℝ) (activityFloor absoluteNoise : ℝ) :
    let G := E.supportHistory ω
    ∀ (_domain : R ∈ Icc 0 (H : ℝ))
      (_released : NumericalCode.readTime E ω H k ≤ R)
      (_early : ∀ t, NumericalCode.readTime E ω H k ≤ t → t < R →
        ∀ j, G.reads.guards false (G.realPath t) j < 0)
      (_affine : ∀ (x : PhysicalState N n T Λ) j,
        G.reads.scores false x j = χ*mindActivity x.val j+
          ∑ a, ∑ b, ell a b*mindValue x.val j b a)
      (_output : E.mind.reads.outputs i = true)
      (_hi : ∀ j, IntervalIntegrable (lower j) volume 0 R)
      (_ha : IntervalIntegrable absolute volume 0 R)
      (_excitation : ∀ t ∈ Icc 0 R, ∀ j, E.mind.reads.outputs j = true → j ≠ i →
        lower j t ≤ Replay.eligibility G i j t*Replay.surprise G ell t)
      (_background : ∀ j, E.mind.reads.outputs j = true → j ≠ i →
        -d j ≤ χ*(G.x R i-G.x R j)+Replay.values G ell i j 0)
      (_noise : ∀ j, E.mind.reads.outputs j = true → j ≠ i →
        |Transactions.ownershipNoise G ell i j R| ≤ bv j)
      (_margin : ∀ j, E.mind.reads.outputs j = true → j ≠ i →
        d j+bv j < ∫ t in (0 : ℝ)..R, lower j t)
      (_floor : activityFloor ≤ χ*G.x R i)
      (_absoluteExcitation : ∀ t ∈ Icc 0 R,
        absolute t ≤ G.p t i*Replay.surprise G ell t)
      (_absoluteInnovation : |∑ a, ∑ b, ell a b*
        G.driver R.toNNReal (.inr (.inr (.inl (i,b,a))))| ≤ absoluteNoise)
      (_qualification : E.mind.reads.actionBar < activityFloor+
        (∑ a, ∑ b, ell a b*G.v 0 i b a)+
          (∫ t in (0 : ℝ)..R, absolute t)-absoluteNoise),
    training ∈ Icc 0 R ∧
    (contrast G p m cue training = doseRetention (damping G p m) training*contrast G p m cue 0+
      (∫ t in (0 : ℝ)..training, doseKernel (damping G p m) training t*signedForcing G p m cue t)+
      (contrastNoise G p m cue training-∫ t in (0 : ℝ)..training,
        doseKernel (damping G p m) training t*damping G p m t*contrastNoise G p m cue t)) ∧
    (doseRetention (damping G p m) training*contrast G p m cue 0+
      star*(1-doseRetention (damping G p m) training)-2*trainingNoise ≤ contrast G p m cue training) ∧
    E.supportRecord H false k ω = (R,Sum.inl i) := by
  dsimp only
  intro domain released early affine output hi ha excitation background noise margin floor absoluteExcitation absoluteInnovation qualification
  have hnative := PayCredit.native_direction E ω H k R χ ell i lower absolute d bv
    activityFloor absoluteNoise domain released early affine output hi ha excitation background noise margin floor
    absoluteExcitation absoluteInnovation qualification
  exact ⟨⟨training_nonnegative,training_before⟩,
    writer_kernel _ p m cue training_nonnegative,
    writer_acquisition E ω p m cue training_nonnegative training_excitation training_innovation,
    hnative.1⟩

/-- A relation-contrast reading of the existing coordinate family. Summing
before squaring keeps the correlation in the exact stopped bracket. -/
def writerRead (p m j : Fin N) : CoordinateIndex (Fin N) n T Λ → ℝ :=
  fun c ↦ Transactions.coordinateRead (.inl (p,j)) c-Transactions.coordinateRead (.inl (m,j)) c

/-- The original stopped contrast innovation pays its complete difference
bracket. Zero variation has zero positive-threshold price. -/
theorem writer_noise_price {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (p m j : Fin N)
    (stop : Ω → WithTop ℝ≥0) (hstop : IsStoppingTime E.ground.filtration stop)
    {H : ℝ≥0} (hH : H ≤ E.horizon) {b Q : ℝ}
    (hQ : 0 ≤ Q) (hb : 0 ≤ b) (hpos : Q ≠ 0 → 0 < b) :
    E.ground.μ.real {z | (∃ t ≤ H, b < |contrastNoise (E.supportHistory z) p m j (stopTime (stop z) t)|) ∧
      Transactions.comparisonBracket E (writerRead p m j) (fun _ ↦ 0) stop H z ≤ ENNReal.ofReal Q} ≤
        Transactions.bracketPrice b Q := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian := E.bridge.brownian
  have hz := itoVecCont_eq_zero hB E.horizon
    (f := fun _ ↦ 0) (fun _ ↦ rfl)
  have hid : ∀ᵐ z ∂E.ground.μ, ∀ t : ℝ≥0,
      Transactions.comparisonInnovation E (writerRead p m j) (fun _ ↦ 0) stop t z =
        contrastNoise (E.supportHistory z) p m j (stopTime (stop z) t) := by
    filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,hz] with z hg hz t
    unfold Transactions.comparisonInnovation
    rw [hz,sub_zero]
    unfold StateExperiment.linearNoise writerRead
    simp only [sub_mul,Finset.sum_sub_distrib,Transactions.coordinate_read_sum]
    unfold contrastNoise
    simp only [Real.toNNReal_coe,StateExperiment.supportHistory,E.own_driver_eq hg]
  have heq :
      {z | (∃ t ≤ H, b < |contrastNoise (E.supportHistory z) p m j (stopTime (stop z) t)|) ∧
        Transactions.comparisonBracket E (writerRead p m j) (fun _ ↦ 0) stop H z ≤ ENNReal.ofReal Q} =ᵐ[E.ground.μ]
      {z | (∃ t ≤ H, b < |Transactions.comparisonInnovation E (writerRead p m j) (fun _ ↦ 0) stop t z|) ∧
        Transactions.comparisonBracket E (writerRead p m j) (fun _ ↦ 0) stop H z ≤ ENNReal.ofReal Q} := by
    filter_upwards [hid] with z hi
    simp only [hi]
  rw [measureReal_def,measure_congr heq]
  exact Transactions.comparison_innovation_tail E (writerRead p m j) (fun _ ↦ 0) stop hstop hH hQ hb hpos

end
end MindFormal.PartnerInformation
