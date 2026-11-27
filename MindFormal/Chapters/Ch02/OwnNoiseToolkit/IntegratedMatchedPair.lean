import MindFormal.Chapters.Ch02.OwnNoiseToolkit.IntegratedInstrument
import MindFormal.Chapters.Ch02.MatchedSaving.Monetary
set_option linter.style.header false

namespace MindFormal.MatchedSaving
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {EL EH : StateExperiment Ω N n T Λ J} {H : ℝ≥0}

/-- Two original own-noise experiments of the same mind on a common
preparation probability space. The held calculation is calibrated to the
actual equation coefficients, complete load vectors and entire value bank.
All read tests are primitive coefficient inequalities, not event premises.
No independence between preparation and run success is required. -/
structure IntegratedMatchedPair (EL EH : StateExperiment Ω N n T Λ J) (H : ℝ≥0) where
  same_mind : EH.mind = EL.mind
  common_measure : EH.ground.μ = EL.ground.μ
  family : ReferenceFamily Ω N
  physical : PhysicalReference family EL.mind
  lowBox : IntegratedBox EL H
  highBox : IntegratedBox EH H
  lowComparison : IntegratedPreparationComparison lowBox
  highComparison : IntegratedPreparationComparison highBox
  lowRead : IntegratedReadCertificate lowComparison
  highRead : IntegratedReadCertificate highComparison
  low_load : lowComparison.load = family.zL
  high_load : highComparison.load = family.zH
  low_value : lowComparison.value = physical.values
  high_value : highComparison.value = physical.values
  low_go : lowRead.go = family.go
  high_go : highRead.go = family.go
  low_stay : lowRead.stay = family.stay
  high_stay : highRead.stay = family.stay
  low_headG : ∀ ω, lowRead.head ω lowRead.go = family.hG ω
  high_headG : ∀ ω, highRead.head ω highRead.go = family.hG ω
  low_headN : ∀ ω, lowRead.head ω lowRead.stay = family.hN ω
  high_headN : ∀ ω, highRead.head ω highRead.stay = family.hN ω

namespace IntegratedMatchedPair
variable (P : IntegratedMatchedPair EL EH H)

def yesL : Set Ω := {ω | ∃ t ∈ Icc (0 : ℝ) H,
  EL.supportRecord H false 0 ω = (t, Sum.inl P.family.go)}
def yesH : Set Ω := {ω | ∃ t ∈ Icc (0 : ℝ) H,
  EH.supportRecord H false 0 ω = (t, Sum.inl P.family.go)}
def retainedL : Set Ω := {ω | ∃ t ∈ Icc (0 : ℝ) H,
  EL.supportRecord H false 0 ω = (t, Sum.inl P.family.go) ∨
    EL.supportRecord H false 0 ω = (t, Sum.inl P.family.stay)}
def retainedH : Set Ω := {ω | ∃ t ∈ Icc (0 : ℝ) H,
  EH.supportRecord H false 0 ω = (t, Sum.inl P.family.go) ∨
    EH.supportRecord H false 0 ω = (t, Sum.inl P.family.stay)}
def pL : ℝ := EL.ground.μ.real P.yesL
def pH : ℝ := EL.ground.μ.real P.yesH
def pL0 : ℝ := EL.ground.μ.real {ω | P.family.ratio ω < (P.family.parameters ω).RL}
def pH0 : ℝ := EL.ground.μ.real {ω | P.family.ratio ω < (P.family.parameters ω).RH}
def delta0 : ℝ := EL.ground.μ.real {ω | (P.family.parameters ω).RH < P.family.ratio ω ∧
  P.family.ratio ω < (P.family.parameters ω).RL}
def zetaL : ℝ := P.lowBox.errorProbability + EL.ground.μ.real P.lowRead.strip
def zetaH : ℝ := P.highBox.errorProbability + EL.ground.μ.real P.highRead.strip
def replyL : ℝ := P.pL / EL.ground.μ.real P.retainedL
def replyH : ℝ := P.pH / EL.ground.μ.real P.retainedH

theorem low_ratio (ω : Ω) : P.lowRead.ratio ω = P.family.ratio ω := by
  simp only [IntegratedReadCertificate.ratio, ReferenceFamily.ratio, P.low_headG, P.low_headN]
theorem high_ratio (ω : Ω) : P.highRead.ratio ω = P.family.ratio ω := by
  simp only [IntegratedReadCertificate.ratio, ReferenceFamily.ratio, P.high_headG, P.high_headN]

theorem low_target (ω : Ω) (i : Fin N) : P.lowComparison.target ω i =
    normalizedTarget (P.family.sigma ω) (P.family.parameters ω).g (P.family.zL ω) i := by
  dsimp [IntegratedPreparationComparison.target]
  rw [P.low_load, ← P.physical.sigma_eq ω, ← P.physical.gate_eq ω]
theorem high_target (ω : Ω) (i : Fin N) : P.highComparison.target ω i =
    normalizedTarget (P.family.sigma ω) (P.family.parameters ω).g (P.family.zH ω) i := by
  dsimp [IntegratedPreparationComparison.target]
  rw [P.high_load, P.same_mind, ← P.physical.sigma_eq ω, ← P.physical.gate_eq ω]

theorem low_targets (ω : Ω) :
    P.lowComparison.target ω P.lowRead.go = (P.family.parameters ω).aGL ∧
    P.lowComparison.target ω P.lowRead.stay = (P.family.parameters ω).aNL := by
  have hL : MindFormal.pool (P.family.sigma ω) (P.family.zL ω) =
      (P.family.parameters ω).PL := P.family.poolL ω
  rw [P.low_go, P.low_stay, P.low_target, P.low_target]
  simp only [normalizedTarget, hL, P.family.savingL, P.family.stayingL]
  exact ⟨max_eq_left (P.family.parameters ω).targets_pos.1.le,
    max_eq_left (P.family.parameters ω).targets_pos.2.2.1.le⟩
theorem high_targets (ω : Ω) :
    P.highComparison.target ω P.highRead.go = (P.family.parameters ω).aGH ∧
    P.highComparison.target ω P.highRead.stay = (P.family.parameters ω).aNH := by
  have hH : MindFormal.pool (P.family.sigma ω) (P.family.zH ω) =
      (P.family.parameters ω).PH := P.family.poolH ω
  rw [P.high_go, P.high_stay, P.high_target, P.high_target]
  simp only [normalizedTarget, hH, P.family.savingH, P.family.stayingH]
  exact ⟨max_eq_left (P.family.parameters ω).targets_pos.2.1.le,
    max_eq_left (P.family.parameters ω).targets_pos.2.2.2.le⟩
theorem low_cutoff (ω : Ω) : P.lowRead.cutoff ω = (P.family.parameters ω).RL := by
  dsimp [IntegratedReadCertificate.cutoff]
  rw [(P.low_targets ω).1, (P.low_targets ω).2, (P.family.parameters ω).ratio_low]
theorem high_cutoff (ω : Ω) : P.highRead.cutoff ω = (P.family.parameters ω).RH := by
  dsimp [IntegratedReadCertificate.cutoff]
  rw [(P.high_targets ω).1, (P.high_targets ω).2, (P.family.parameters ω).ratio_high]

theorem low_reference_set : P.lowRead.referenceYes =
    {ω | P.family.ratio ω < (P.family.parameters ω).RL} := by
  ext ω
  simp only [IntegratedReadCertificate.referenceYes, mem_ofPred_eq, P.low_ratio, P.low_cutoff]
theorem high_reference_set : P.highRead.referenceYes =
    {ω | P.family.ratio ω < (P.family.parameters ω).RH} := by
  ext ω
  simp only [IntegratedReadCertificate.referenceYes, mem_ofPred_eq, P.high_ratio, P.high_cutoff]
theorem low_yes_set : P.lowRead.yes = P.yesL := by
  simp only [IntegratedReadCertificate.yes, yesL, P.low_go]
theorem high_yes_set : P.highRead.yes = P.yesH := by
  simp only [IntegratedReadCertificate.yes, yesH, P.high_go]
theorem low_retained_set : P.lowRead.retained = P.retainedL := by
  ext ω
  simp only [IntegratedReadCertificate.retained, IntegratedReadCertificate.yes,
    IntegratedReadCertificate.no, retainedL, mem_union, mem_ofPred_eq, P.low_go, P.low_stay]
  aesop
theorem high_retained_set : P.highRead.retained = P.retainedH := by
  ext ω
  simp only [IntegratedReadCertificate.retained, IntegratedReadCertificate.yes,
    IntegratedReadCertificate.no, retainedH, mem_union, mem_ofPred_eq, P.high_go, P.high_stay]
  aesop

theorem low_targets_pos (ω : Ω) : 0 < P.lowComparison.target ω P.lowRead.go ∧
    0 < P.lowComparison.target ω P.lowRead.stay := by
  rw [(P.low_targets ω).1, (P.low_targets ω).2]
  exact ⟨(P.family.parameters ω).targets_pos.1, (P.family.parameters ω).targets_pos.2.2.1⟩
theorem high_targets_pos (ω : Ω) : 0 < P.highComparison.target ω P.highRead.go ∧
    0 < P.highComparison.target ω P.highRead.stay := by
  rw [(P.high_targets ω).1, (P.high_targets ω).2]
  exact ⟨(P.family.parameters ω).targets_pos.2.1, (P.family.parameters ω).targets_pos.2.2.2⟩

/-- Both errors refer to the actual first V response on the common
preparation space. The two streams may be correlated with the run success. -/
theorem population
    (hL : H ≤ EL.horizon) (hH : H ≤ EH.horizon)
    (deadlineL : ∀ ω ∈ P.lowBox.stream, P.lowRead.head ω P.lowRead.stay +
      P.lowRead.error ω P.lowRead.stay < P.lowComparison.reference ω P.lowRead.stay H)
    (deadlineH : ∀ ω ∈ P.highBox.stream, P.highRead.head ω P.highRead.stay +
      P.highRead.error ω P.highRead.stay < P.highComparison.reference ω P.highRead.stay H)
    (lowMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RL})
    (highMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RH}) :
    (|P.pL - P.pL0| ≤ P.zetaL ∧
      1 - P.zetaL ≤ EL.ground.μ.real P.retainedL ∧
      |P.pL - P.pL0 * EL.ground.μ.real P.retainedL| ≤ P.zetaL) ∧
    (|P.pH - P.pH0| ≤ P.zetaH ∧
      1 - P.zetaH ≤ EL.ground.μ.real P.retainedH ∧
      |P.pH - P.pH0 * EL.ground.μ.real P.retainedH| ≤ P.zetaH) := by
  have pl := P.lowRead.population hL (fun ω _ ↦ P.low_targets_pos ω) deadlineL
    (P.low_reference_set ▸ lowMeas)
  have ph := P.highRead.population hH (fun ω _ ↦ P.high_targets_pos ω) deadlineH
    (P.high_reference_set ▸ highMeas)
  constructor
  · simpa only [pL, pL0, zetaL, P.low_yes_set, P.low_retained_set, P.low_reference_set] using pl
  · simpa only [pH, pH0, zetaH, P.high_yes_set, P.high_retained_set, P.high_reference_set,
      P.common_measure] using ph

theorem reference_gap
    (highMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RH})
    (noHighAtom : EL.ground.μ.real {ω | P.family.ratio ω = (P.family.parameters ω).RH} = 0) :
    P.pL0 - P.pH0 = P.delta0 := by
  have := EL.ground.probability
  exact preparation_gap EL.ground.μ _ _ _ highMeas
    (fun ω ↦ (P.family.parameters ω).cutoff_order) noHighAtom

/-- M10's positive lower bound is derived from primitive full-source
data and switchable preparation mass. No native probability gap is assumed. -/
theorem strict_gap
    (hL : H ≤ EL.horizon) (hH : H ≤ EH.horizon)
    (deadlineL : ∀ ω ∈ P.lowBox.stream, P.lowRead.head ω P.lowRead.stay +
      P.lowRead.error ω P.lowRead.stay < P.lowComparison.reference ω P.lowRead.stay H)
    (deadlineH : ∀ ω ∈ P.highBox.stream, P.highRead.head ω P.highRead.stay +
      P.highRead.error ω P.highRead.stay < P.highComparison.reference ω P.highRead.stay H)
    (lowMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RL})
    (highMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RH})
    (noHighAtom : EL.ground.μ.real {ω | P.family.ratio ω = (P.family.parameters ω).RH} = 0)
    (margin : 0 < P.delta0 - P.zetaL - P.zetaH) :
    P.delta0 - P.zetaL - P.zetaH ≤ P.pL - P.pH ∧ P.pH < P.pL := by
  have hp := P.population hL hH deadlineL deadlineH lowMeas highMeas
  have hg := all_trial_gap hp.1.1 hp.2.1
  rw [P.reference_gap highMeas noHighAtom] at hg
  exact ⟨hg, by linarith⟩

/-- M10's reply correction pays for errors on retained trials and
omissions together. The denominator is strictly positive in both arms. -/
theorem reply_gap
    (hL : H ≤ EL.horizon) (hH : H ≤ EH.horizon)
    (deadlineL : ∀ ω ∈ P.lowBox.stream, P.lowRead.head ω P.lowRead.stay +
      P.lowRead.error ω P.lowRead.stay < P.lowComparison.reference ω P.lowRead.stay H)
    (deadlineH : ∀ ω ∈ P.highBox.stream, P.highRead.head ω P.highRead.stay +
      P.highRead.error ω P.highRead.stay < P.highComparison.reference ω P.highRead.stay H)
    (lowMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RL})
    (highMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RH})
    (noHighAtom : EL.ground.μ.real {ω | P.family.ratio ω = (P.family.parameters ω).RH} = 0)
    (zL : P.zetaL < 1) (zH : P.zetaH < 1)
    (margin : 0 < P.delta0 - P.zetaL / (1 - P.zetaL) - P.zetaH / (1 - P.zetaH)) :
    (|P.replyL - P.pL0| ≤ P.zetaL / (1 - P.zetaL)) ∧
    (|P.replyH - P.pH0| ≤ P.zetaH / (1 - P.zetaH)) ∧
    P.delta0 - P.zetaL / (1 - P.zetaL) - P.zetaH / (1 - P.zetaH) ≤
      P.replyL - P.replyH ∧ P.replyH < P.replyL := by
  have hp := P.population hL hH deadlineL deadlineH lowMeas highMeas
  have pl := reply_correction zL hp.1.2.1 hp.1.2.2
  have ph := reply_correction zH hp.2.2.1 hp.2.2.2
  have hg := all_trial_gap pl ph
  rw [P.reference_gap highMeas noHighAtom] at hg
  have pos : P.replyH < P.replyL := by
    change P.pH / EL.ground.μ.real P.retainedH < P.pL / EL.ground.μ.real P.retainedL
    linarith only [hg, margin]
  exact ⟨pl, ph, hg, pos⟩

end IntegratedMatchedPair
end
end MindFormal.MatchedSaving
