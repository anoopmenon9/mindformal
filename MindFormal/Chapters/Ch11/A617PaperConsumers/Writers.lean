import MindFormal.Run.A617PaperConsumers.Writers
import MindFormal.Chapters.Ch10.Native

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory Logic
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def linkBracket (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (t : ℝ) : ℝ :=
  (1 - G.data.β) * (G.data.drive (G.input t i) (G.pulse t i)
    (mindValue (G.state t) i) - otherPrediction (G.state t) i j) +
      G.data.β * G.x t i

theorem positive_factor_signs {M C B : ℝ} (hM : 0 < M) (hC : 0 ≤ C) :
    (0 < M * C * B ↔ 0 < C ∧ 0 < B) ∧
      (M * C * B < 0 ↔ 0 < C ∧ B < 0) := by
  have hm : 0 ≤ M * C := mul_nonneg hM.le hC
  constructor
  · constructor
    · intro h
      have hp : 0 < M * C := lt_of_le_of_ne hm (by
        intro he; rw [ ← he, zero_mul] at h; exact (lt_irrefl 0 h))
      exact ⟨(mul_pos_iff_of_pos_left hM).mp hp, (mul_pos_iff_of_pos_left hp).mp h⟩
    · rintro ⟨hc, hb⟩; exact mul_pos (mul_pos hM hc) hb
  · constructor
    · intro h
      have hp : 0 < M * C := lt_of_le_of_ne hm (by
        intro he; rw [ ← he, zero_mul] at h; exact (lt_irrefl 0 h))
      exact ⟨(mul_pos_iff_of_pos_left hM).mp hp,
        (by nlinarith : B < 0)⟩
    · rintro ⟨hc, hb⟩; exact mul_neg_of_pos_of_neg (mul_pos hM hc) hb

/-- 25.2.3 (CO1.3–4). P: any admitted native experiment, receiver/sender,
and actual time in its finite horizon. H: that link is zero at that time.
C: the complete II drift has exactly the stated positive and negative sign
conditions. The gain is the actual positive vector-surprise gain, and the
residual sums every other predictor. Input, focus, III, D4 and both native
records remain those of the experiment. No held gain or empty row is assumed. -/
@[clause "25.2" 3]
theorem result_25_2_3_L622 (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : Icc (0 : ℝ) (E.horizon : ℝ)) (i j : Fin N)
    (hz : (E.supportHistory ω).W t i j = 0) :
    let G := E.supportHistory ω
    (0 < assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i, j)) ↔
      0 < G.p t j ∧ 0 < linkBracket G i j t) ∧
    (assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i, j)) < 0 ↔
      0 < G.p t j ∧ linkBracket G i j t < 0) := by
  let G := E.supportHistory ω
  change _ ∧ _
  have he : assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i, j)) =
      currentGain G.data (G.input t) (G.state t) * G.p t j * linkBracket G i j t := by
    rw [writer_coefficients, show mindRelation (G.state t) i j = 0 from hz, mul_zero, sub_zero]
    rfl
  rw [he]
  exact positive_factor_signs (currentGain_pos E.admission _ _)
    (E.admission.presence_nonnegative _ ((G.realPath t).property.2 j))

/-- 25.2.4 (CO1.5). P: an arbitrary admitted actual native experiment and
link, from its actual signed initial value. H: ordinary finite horizon only.
C: on one full-measure event, at every time and either threshold direction,
the link threshold is equivalent to the complete forward accounting bill.
linkInnovation is the installed adapted integral of the original innovation
against the actual progressive finite-variation factor. No expected mean,
global energy, stationary closure or independent future kernel is assumed. -/
@[clause "25.2" 4]
theorem result_25_2_4_L622 (E : StateExperiment Ω N n T Λ J) (i j : Fin N) :
    StronglyAdapted E.ground.filtration (linkInnovation E i j) ∧
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ E.horizon, ∀ w : ℝ,
      let G := E.supportHistory ω
      let bill := G.W 0 i j + (∫ s in (0 : ℝ)..(t : ℝ),
        linkFactor G i j s * nativeWriterForcing G i j s) + linkInnovation E i j t ω
      (w ≤ G.W t i j ↔ linkFactor G i j t * w ≤ bill) ∧
      (G.W t i j ≤ w ↔ bill ≤ linkFactor G i j t * w) := by
  refine ⟨link_innovation_adapted E i j, ?_⟩
  filter_upwards [native_link_accounting E i j] with ω hω t ht w
  dsimp only
  rw [ ← hω t ht]
  exact ⟨(mul_le_mul_iff_right₀ (link_factor_pos _ _ _ _)).symm,
    (mul_le_mul_iff_right₀ (link_factor_pos _ _ _ _)).symm⟩

theorem native_row_zero_iff (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : ℝ) (i : Fin N) :
    (∀ j, assembledDrift E.mind.drift ((E.supportHistory ω).input t)
      ((E.supportHistory ω).pulse t) ((E.supportHistory ω).state t) (.inl (i, j)) = 0) ↔
    ∀ j, structuralBracket E.mind.drift ((E.supportHistory ω).input t)
      ((E.supportHistory ω).pulse t) ((E.supportHistory ω).state t) i j = 0 := by
  simp only [relation_drift_eq, mul_eq_zero_iff_left (currentGain_pos E.admission _ _).ne']

/-- 25.2.6 (CO1.8). P: any admitted full native state at an actual time.
H: none beyond admission. C: the simultaneous row drift balance has the
unique displayed row when receiving activity is positive, the exact inactive
prediction/presence disjunction, the all-presences-zero active zero row, and
the all-activities-zero nonzero-presence drive-zero degeneracy. Positive gain
cancels pointwise; it is never held constant. These are drift balances, not
stationary means or equilibria of the entire moving mind. -/
@[clause "25.2" 6]
theorem result_25_2_6_L622 (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : ℝ) (i : Fin N) :
    let G := E.supportHistory ω
    let balanced := ∀ j, assembledDrift E.mind.drift (G.input t) (G.pulse t)
      (G.state t) (.inl (i, j)) = 0
    (0 < G.x t i → (balanced ↔ ∀ j, G.W t i j =
      ((1 - E.mind.β) * E.mind.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i) +
        E.mind.β * G.x t i) /
      (E.mind.β * G.x t i + (1 - E.mind.β) * presenceLoad E.mind.drift (G.state t)) * G.p t j)) ∧
    (G.x t i = 0 → (balanced ↔ (∀ j, G.p t j = 0) ∨
      ∑ j, G.W t i j * G.x t j =
        E.mind.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i))) ∧
    ((∀ j, G.p t j = 0) → 0 < G.x t i → (balanced ↔ ∀ j, G.W t i j = 0)) ∧
    ((∀ j, G.p t j = 0) → G.x t i = 0 → balanced) ∧
    ((∀ j, G.x t j = 0) → (∃ j, G.p t j ≠ 0) → (balanced ↔
      E.mind.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i) = 0)) := by
  let G := E.supportHistory ω
  have hload : 0 ≤ presenceLoad E.mind.drift (G.state t) := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (E.admission.presence_nonnegative _ ((G.realPath t).property.2 j))
      ((G.realPath t).property.1 j)
  have ha := fun (hx : 0 < G.x t i) ↦
    (native_row_zero_iff E ω t i).trans (active_row_balance E.mind.drift (G.input t)
      (G.pulse t) (G.state t) i E.admission.binding_positive E.admission.binding_lt_one hx hload)
  have hz := fun (hx : G.x t i = 0) ↦
    (native_row_zero_iff E ω t i).trans (inactive_row_balance E.mind.drift (G.input t)
      (G.pulse t) (G.state t) i E.admission.binding_lt_one hx)
  refine ⟨ha, hz, ?_, ?_, ?_⟩
  · intro hp hx
    constructor
    · intro hb j
      have h := (ha hx).mp hb j
      change G.W t i j = _ * G.p t j at h
      rw [show G.p t j = 0 from hp j, mul_zero] at h
      exact h
    · intro hw
      apply (ha hx).mpr
      intro j
      change G.W t i j = _ * G.p t j
      rw [show G.p t j = 0 from hp j, mul_zero]
      exact hw j
  · intro hp hx
    exact (hz hx).mpr (Or.inl hp)
  · intro hx hp
    have hnot : ¬ ∀ j, G.p t j = 0 := by
      obtain ⟨j, hj⟩ := hp
      exact fun h ↦ hj (h j)
    have h := hz (hx i)
    change (_ ↔ (∀ j, G.p t j = 0) ∨ ∑ j, G.W t i j * G.x t j = _) at h
    have hs : (∑ j, G.W t i j * G.x t j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [show G.x t j = 0 from hx j, mul_zero]
    simp only [hnot, false_or, hs] at h
    exact h.trans eq_comm

end
end MindFormal.A617PaperConsumers
