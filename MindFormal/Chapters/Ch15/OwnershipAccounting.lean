import MindFormal.Chapters.Ch15.Writes
import MindFormal.Chapters.Ch15.Directions
import MindFormal.Chapters.Ch08.ValueWriter
set_option linter.style.header false

/-! TX2's paired accounting on the existing complete physical histories.
These are scalar reads of existing histories, not new run or instrument interfaces. -/
namespace MindFormal.Transactions
noncomputable section
open MeasureTheory Set
open scoped BigOperators NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The fixed affine good-minus-alternative read of a complete history. -/
def ownershipScore (G : PhysicalGlobalData N n T Λ) (ell : T → Fin n → ℝ)
    (i j : Fin N) (t : ℝ) : ℝ :=
  G.x t i - G.x t j + ∑ a, ∑ b, ell a b * (G.v t i b a - G.v t j b a)

/-- The entering vector contrast, before the activity part of the read. -/
def enteringContrast (G : PhysicalGlobalData N n T Λ) (ell : T → Fin n → ℝ)
    (i j : Fin N) : ℝ := ∑ a, ∑ b, ell a b * (G.v 0 i b a - G.v 0 j b a)

/-- The full, separately rated III writes, with each history's own residual. -/
def ownershipWrite (G : PhysicalGlobalData N n T Λ) (ell : T → Fin n → ℝ)
    (i j : Fin N) (t : ℝ) : ℝ :=
  ∑ a, ∑ b, ell a b * ∫ s in (0 : ℝ)..t,
    (G.data.presence (mindTrace (G.state s) i) -
      G.data.presence (mindTrace (G.state s) j)) * G.data.η b *
        G.data.response (assembledResidual G.data (G.input s) (G.state s) a) b

/-- The read of the actual value innovations. -/
def ownershipNoise (G : PhysicalGlobalData N n T Λ) (ell : T → Fin n → ℝ)
    (i j : Fin N) (t : ℝ) : ℝ :=
  ∑ a, ∑ b, ell a b *
    (G.driver t.toNNReal (.inr (.inr (.inl (i,b,a)))) -
      G.driver t.toNNReal (.inr (.inr (.inl (j,b,a)))))

/-- TX2.1 before subtracting histories. This cites the complete III increment. -/
theorem ownership_score_accounting (G : PhysicalGlobalData N n T Λ)
    (ell : T → Fin n → ℝ) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    ownershipScore G ell i j t = G.x t i - G.x t j + enteringContrast G ell i j +
      ownershipWrite G ell i j t + ownershipNoise G ell i j t := by
  have hsum : (∑ a, ∑ b, ell a b * (G.v t i b a - G.v t j b a)) =
      enteringContrast G ell i j + ownershipWrite G ell i j t + ownershipNoise G ell i j t := by
    unfold enteringContrast ownershipWrite ownershipNoise
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    have h := actual_pair_contrast G t ht i j b a
    change (G.v t i b a - G.v t j b a) - (G.v 0 i b a - G.v 0 j b a) = _ at h
    linear_combination ell a b * h
  unfold ownershipScore
  rw [hsum]
  ring

/-- TX2.1 with the unmatched entering term retained. Neither history is held. -/
theorem paired_ownership_accounting (G F : PhysicalGlobalData N n T Λ)
    (ell : T → Fin n → ℝ) (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    ownershipScore G ell i j t - ownershipScore F ell i j t =
      ((G.x t i - G.x t j) - (F.x t i - F.x t j)) +
        (enteringContrast G ell i j - enteringContrast F ell i j) +
        (ownershipWrite G ell i j t - ownershipWrite F ell i j t) +
        (ownershipNoise G ell i j t - ownershipNoise F ell i j t) := by
  rw [ownership_score_accounting G ell i j ht, ownership_score_accounting F ell i j ht]
  ring

/-- The unique affine zero is constructed, not supplied as a cutoff. -/
def affinePriceZero (p0 intercept slope : ℝ) : ℝ := p0 + intercept / slope

theorem affine_price_zero {p0 intercept slope : ℝ} (hs : 0 < slope) :
    (intercept - slope * (affinePriceZero p0 intercept slope - p0) = 0) ∧
    (∀ p, intercept - slope * (p - p0) = 0 ↔ p = affinePriceZero p0 intercept slope) ∧
    (∀ p, 0 < intercept - slope * (p - p0) ↔ p < affinePriceZero p0 intercept slope) := by
  unfold affinePriceZero
  constructor
  · field_simp
    ring
  constructor
  · intro p
    have hc := div_mul_cancel₀ intercept hs.ne'
    constructor <;> intro h <;> nlinarith
  · intro p
    rw [show p < p0 + intercept / slope ↔ p - p0 < intercept / slope by
      constructor <;> intro h <;> linarith, lt_div_iff₀ hs]
    constructor <;> intro h <;> nlinarith

theorem affine_price_gap (p0 own non slope : ℝ) :
    affinePriceZero p0 own slope - affinePriceZero p0 non slope = (own - non) / slope := by
  unfold affinePriceZero
  ring

theorem affine_price_gap_sign (p0 own non : ℝ) {slope : ℝ} (hs : 0 < slope) :
    (0 < affinePriceZero p0 own slope - affinePriceZero p0 non slope ↔ 0 < own - non) ∧
    (affinePriceZero p0 own slope - affinePriceZero p0 non slope = 0 ↔ own - non = 0) ∧
    (affinePriceZero p0 own slope - affinePriceZero p0 non slope < 0 ↔ own - non < 0) := by
  rw [affine_price_gap]
  exact ⟨div_pos_iff_of_pos_right hs, by simp [div_eq_zero_iff, hs.ne'],
    by rw [div_lt_iff₀ hs, zero_mul]⟩

end
end MindFormal.Transactions
