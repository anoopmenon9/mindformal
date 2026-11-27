import MindFormal.Chapters.Ch15.OwnershipAccounting
import MindFormal.Run.SupportHistory
set_option linter.style.header false

namespace MindFormal.Replay
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def eligibility (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (t : ℝ) : ℝ :=
  G.p t i - G.p t j

def surprise (G : PhysicalGlobalData N n T Λ) (ell : T → Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ a, ∑ b, ell a b * (G.data.η b *
    G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b)

def values (G : PhysicalGlobalData N n T Λ) (ell : T → Fin n → ℝ)
    (i j : Fin N) (t : ℝ) : ℝ := ∑ a, ∑ b, ell a b * (G.v t i b a - G.v t j b a)

def score (G : PhysicalGlobalData N n T Λ) (χ : ℝ) (ell : T → Fin n → ℝ)
    (i j : Fin N) (t : ℝ) : ℝ := χ * (G.x t i - G.x t j) + values G ell i j t

theorem credit_at_integrable (G : PhysicalGlobalData N n T Λ)
    (ell : T → Fin n → ℝ) (k : Fin N) {H : ℝ} (hH : 0 ≤ H) :
    IntervalIntegrable (fun t ↦ G.p t k * surprise G ell t) volume 0 H := by
    have h (a : T) (b : Fin n) :=
      (physicalGlobal_drift_coordinate_integrable G (.inr (.inr (.inl (k,b,a))))
        le_rfl hH).const_mul (ell a b)
    have hs := IntervalIntegrable.sum Finset.univ fun a _ ↦
      IntervalIntegrable.sum Finset.univ fun b _ ↦ h a b
    apply hs.congr
    intro t _
    simp only [Finset.sum_apply, surprise, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      change ell a b * (G.p t k * G.data.η b *
        G.data.response (assembledResidual G.data (G.input t) (G.state t) a) b) = _
      ring
theorem credit_integrable (G : PhysicalGlobalData N n T Λ)
    (ell : T → Fin n → ℝ) (i j : Fin N) {H : ℝ} (hH : 0 ≤ H) :
    IntervalIntegrable (fun t ↦ eligibility G i j t * surprise G ell t) volume 0 H := by
  apply ((credit_at_integrable G ell i hH).sub (credit_at_integrable G ell j hH)).congr
  intro t _
  simp only [eligibility]
  ring

/-- III integrated on the complete history, including the actual own innovations. -/
theorem value_accounting (G : PhysicalGlobalData N n T Λ) (ell : T → Fin n → ℝ)
    (i j : Fin N) {H : ℝ} (hH : 0 ≤ H) :
    values G ell i j H = values G ell i j 0 +
      (∫ t in (0 : ℝ)..H, eligibility G i j t * surprise G ell t) +
        Transactions.ownershipNoise G ell i j H := by
  have hi := actual_read_accounting G H hH i ell
  have hj := actual_read_accounting G H hH j ell
  have he : (∫ t in (0 : ℝ)..H, eligibility G i j t * surprise G ell t) =
      (∫ t in (0 : ℝ)..H, G.p t i * surprise G ell t) -
        ∫ t in (0 : ℝ)..H, G.p t j * surprise G ell t := by
    rw [← intervalIntegral.integral_sub (credit_at_integrable G ell i hH)
      (credit_at_integrable G ell j hH)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [eligibility]
    ring
  rw [he]
  simp only [values, Transactions.ownershipNoise, mul_sub, Finset.sum_sub_distrib]
  dsimp only [surprise, PhysicalGlobalData.p, PhysicalGlobalData.r, PhysicalGlobalData.v] at *
  linear_combination hi - hj

/-- SA1, with the signed innovation/regulator convolution written by parts.
This representation does not differentiate the Brownian path. -/
theorem score_accounting {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (χ : ℝ)
    (ell : T → Fin n → ℝ) (i j : Fin N) {H : ℝ} (hH : 0 ≤ H) :
    let G := E.supportHistory ω
    score G χ ell i j H =
      χ * (expConv G.data.activity.ν (G.x 0 i)
        (fun t ↦ G.target i t - E.supportInnovation ω i t) H -
          expConv G.data.activity.ν (G.x 0 j)
            (fun t ↦ G.target j t - E.supportInnovation ω j t) H) +
      values G ell i j 0 +
      (∫ t in (0 : ℝ)..H, eligibility G i j t * surprise G ell t) +
      Transactions.ownershipNoise G ell i j H +
      χ * (E.supportInnovation ω i H - E.supportInnovation ω j H) := by
  dsimp only
  rw [score, value_accounting _ ell i j hH,
    E.support_integrating_factor ω i H hH, E.support_integrating_factor ω j H hH]
  ring

/-- The complete right side of SA1, using the regulator-inclusive
innovation's ordinary integration-by-parts form. This is a scalar read,
not a certificate or an additional state/process interface. -/
def scoreExpansion {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (χ : ℝ)
    (ell : T → Fin n → ℝ) (i j : Fin N) (H : ℝ) : ℝ :=
  let G := E.supportHistory ω
  χ * (expConv G.data.activity.ν (G.x 0 i)
    (fun t ↦ G.target i t - E.supportInnovation ω i t) H -
      expConv G.data.activity.ν (G.x 0 j)
        (fun t ↦ G.target j t - E.supportInnovation ω j t) H) +
  values G ell i j 0 +
  (∫ t in (0 : ℝ)..H, eligibility G i j t * surprise G ell t) +
  Transactions.ownershipNoise G ell i j H +
  χ * (E.supportInnovation ω i H - E.supportInnovation ω j H)

theorem paired_score_accounting {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : Bool → StateExperiment Ω N n T Λ J) (ω : Ω) (χ : ℝ)
    (ell : T → Fin n → ℝ) (i j : Fin N) {H : ℝ} (hH : 0 ≤ H) :
    (∀ b, score ((E b).supportHistory ω) χ ell i j H =
      scoreExpansion (E b) ω χ ell i j H) ∧
    score ((E true).supportHistory ω) χ ell i j H -
      score ((E false).supportHistory ω) χ ell i j H =
        scoreExpansion (E true) ω χ ell i j H -
          scoreExpansion (E false) ω χ ell i j H := by
  have he b := score_accounting (E b) ω χ ell i j hH
  exact ⟨he, by rw [he true, he false]; rfl⟩

/-- SA3 pays both changed eligibility and changed surprise response. -/
theorem receipt (G F : PhysicalGlobalData N n T Λ) (ell : T → Fin n → ℝ)
    (i j : Fin N) {H : ℝ} (hH : 0 ≤ H) :
    values G ell i j H - values F ell i j H =
      (values G ell i j 0 - values F ell i j 0) +
      (∫ t in (0 : ℝ)..H,
        (eligibility G i j t - eligibility F i j t) * surprise F ell t +
          eligibility G i j t * (surprise G ell t - surprise F ell t)) +
      (Transactions.ownershipNoise G ell i j H -
        Transactions.ownershipNoise F ell i j H) := by
  have he : (∫ t in (0 : ℝ)..H,
      (eligibility G i j t - eligibility F i j t) * surprise F ell t +
        eligibility G i j t * (surprise G ell t - surprise F ell t)) =
      (∫ t in (0 : ℝ)..H, eligibility G i j t * surprise G ell t) -
        ∫ t in (0 : ℝ)..H, eligibility F i j t * surprise F ell t := by
    rw [← intervalIntegral.integral_sub (credit_integrable G ell i j hH)
      (credit_integrable F ell i j hH)]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [he, value_accounting G ell i j hH, value_accounting F ell i j hH]
  ring

/-- The complete receipt contribution, together with its opposing terms,
has a strict sign only after the latter have been paid. -/
theorem receipt_score (G F : PhysicalGlobalData N n T Λ) (χ : ℝ)
    (ell : T → Fin n → ℝ) (i j : Fin N) {H m : ℝ} (hH : 0 ≤ H)
    (credit : m ≤ (∫ t in (0 : ℝ)..H, eligibility G i j t * surprise G ell t) -
      ∫ t in (0 : ℝ)..H, eligibility F i j t * surprise F ell t)
    (opposition : |χ * ((G.x H i - G.x H j) - (F.x H i - F.x H j)) +
      (values G ell i j 0 - values F ell i j 0) +
      (Transactions.ownershipNoise G ell i j H -
        Transactions.ownershipNoise F ell i j H)| < m) :
    score F χ ell i j H < score G χ ell i j H := by
  have ho := (abs_lt.mp opposition).1
  unfold score
  rw [value_accounting G ell i j hH, value_accounting F ell i j hH]
  linarith

/-- The receipt read moves toward the first action exactly when the
complete two-term credit plus all remaining contributions is positive. -/
theorem receipt_score_iff (G F : PhysicalGlobalData N n T Λ) (χ : ℝ)
    (ell : T → Fin n → ℝ) (i j : Fin N) {H : ℝ} (hH : 0 ≤ H) :
    score F χ ell i j H < score G χ ell i j H ↔
      0 < χ * ((G.x H i - G.x H j) - (F.x H i - F.x H j)) +
        (values G ell i j 0 - values F ell i j 0) +
        (∫ t in (0 : ℝ)..H,
          (eligibility G i j t - eligibility F i j t) * surprise F ell t +
            eligibility G i j t * (surprise G ell t - surprise F ell t)) +
        (Transactions.ownershipNoise G ell i j H -
          Transactions.ownershipNoise F ell i j H) := by
  have he := receipt G F ell i j hH
  unfold score
  constructor <;> intro h <;> linarith

end
end MindFormal.Replay
