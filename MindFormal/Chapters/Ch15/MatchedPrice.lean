import MindFormal.Chapters.Ch15.OwnershipAccounting
import MindFormal.Equations.NativeCompletion
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set
open scoped BigOperators

/-- Qualification and exclusion leave precisely the two represented marks;
the price calculation therefore does not silently discard a third outcome. -/
theorem qualified_pair_partition {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {r H : ℝ} (search : NativeSearch guard score r H) (hr : r ≤ H)
    (good money : Fin N) (hg : 0 ≤ guard r good) (hm : 0 ≤ guard r money)
    (others : ∀ j, j ≠ good → j ≠ money → guard r j < 0) :
    search.event = some (r,good) ∨ search.event = some (r,money) := by
  by_cases hs : score r money ≤ score r good
  · by_cases hp : score r money = score r good → good ≤ money
    · left
      apply (native_release_iff search hr good).mpr
      refine ⟨hg, ?_, ?_⟩
      · intro j hj
        by_cases h : j = good
        · simp [h]
        by_cases h' : j = money
        · simpa [h'] using hs
        exact False.elim ((not_lt_of_ge hj) (others j h h'))
      · intro j hj he
        by_cases h : j = good
        · simp [h]
        by_cases h' : j = money
        · subst j; exact hp he
        exact False.elim ((not_lt_of_ge hj) (others j h h'))
    · right
      have he : score r money = score r good := by
        by_contra h
        exact hp (fun hh ↦ False.elim (h hh))
      have hprio : money ≤ good := le_of_not_ge (fun h ↦ hp (fun _ ↦ h))
      apply (native_release_iff search hr money).mpr
      refine ⟨hm, ?_, ?_⟩
      · intro j hj
        by_cases h : j = money
        · simp [h]
        by_cases h' : j = good
        · simp [h', he]
        exact False.elim ((not_lt_of_ge hj) (others j h' h))
      · intro j hj _
        by_cases h : j = money
        · simp [h]
        by_cases h' : j = good
        · simpa [h'] using hprio
        exact False.elim ((not_lt_of_ge hj) (others j h' h))
  · right
    have hlt := lt_of_not_ge hs
    apply (native_release_iff search hr money).mpr
    refine ⟨hm, ?_, ?_⟩
    · intro j hj
      by_cases h : j = money
      · simp [h]
      by_cases h' : j = good
      · simpa [h'] using hlt.le
      exact False.elim ((not_lt_of_ge hj) (others j h' h))
    · intro j hj he
      by_cases h : j = money
      · simp [h]
      by_cases h' : j = good
      · subst j; exact False.elim ((ne_of_lt hlt) he)
      exact False.elim ((not_lt_of_ge hj) (others j h' h))

/-- The complete two-qualified-output release test, including the fixed tie rule. -/
theorem qualified_pair_release {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {r H : ℝ} (search : NativeSearch guard score r H) (hr : r ≤ H)
    (good money : Fin N)
    (hg : 0 ≤ guard r good) (hm : 0 ≤ guard r money)
    (others : ∀ j, j ≠ good → j ≠ money → guard r j < 0) :
    search.event = some (r,good) ↔
      0 < score r good - score r money ∨
        (score r good - score r money = 0 ∧ good ≤ money) := by
  rw [native_release_iff search hr good]
  constructor
  · rintro ⟨_, hmax, hp⟩
    have hle := hmax money hm
    rcases lt_or_eq_of_le hle with h | h
    · exact Or.inl (sub_pos.mpr h)
    · exact Or.inr ⟨sub_eq_zero.mpr h.symm, hp money hm h⟩
  · intro h
    refine ⟨hg, ?_, ?_⟩
    · intro j hj
      by_cases he : j = good
      · subst j; exact le_rfl
      have hjm : j = money := by
        by_contra hn
        exact (not_lt_of_ge hj) (others j he hn)
      subst j
      rcases h with h | h
      · exact (sub_pos.mp h).le
      · exact (sub_eq_zero.mp h.1).ge
    · intro j hj hs
      by_cases he : j = good
      · subst j; exact le_rfl
      have hjm : j = money := by
        by_contra hn
        exact (not_lt_of_ge hj) (others j he hn)
      subst j
      rcases h with h | h
      · exact False.elim ((ne_of_gt (sub_pos.mp h)) hs.symm)
      · exact h.2

/-- Represented affine price comparisons construct their cutoffs through the native
release rule. No native acceptance or price cutoff is a premise. -/
theorem matched_price_release {N K : ℕ} (price : Fin K → ℝ)
    (p0 intercept : ℝ) {slope : ℝ} (hs : 0 < slope)
    (guard score : Fin K → ℝ → Fin N → ℝ) (r H : Fin K → ℝ)
    (search : ∀ k, NativeSearch (guard k) (score k) (r k) (H k))
    (good money : Fin N)
    (hr : ∀ k, r k ≤ H k)
    (hg : ∀ k, 0 ≤ guard k (r k) good) (hm : ∀ k, 0 ≤ guard k (r k) money)
    (others : ∀ k j, j ≠ good → j ≠ money → guard k (r k) j < 0)
    (affine : ∀ k, score k (r k) good - score k (r k) money =
      intercept - slope * (price k - p0)) :
    (intercept - slope * (affinePriceZero p0 intercept slope - p0) = 0) ∧
    (∀ p, intercept - slope * (p - p0) = 0 ↔ p = affinePriceZero p0 intercept slope) ∧
    (∀ k, (search k).event = some (r k,good) ↔
      price k < affinePriceZero p0 intercept slope ∨
        (price k = affinePriceZero p0 intercept slope ∧ good ≤ money)) := by
  refine ⟨(affine_price_zero hs).1, (affine_price_zero hs).2.1, ?_⟩
  intro k
  rw [qualified_pair_release (search k) (hr k) good money (hg k) (hm k) (others k),
    affine k, (affine_price_zero hs).2.2, (affine_price_zero hs).2.1]

/-- TX2.2's signed sum, with all elements retained in both affine intercepts. -/
theorem matched_price_gap {A : Type*} [Fintype A] (p0 slope dxOwn dxNon : ℝ)
    (ell owned nonowned : A → ℝ) :
    affinePriceZero p0 (dxOwn + ∑ a, ell a * owned a) slope -
      affinePriceZero p0 (dxNon + ∑ a, ell a * nonowned a) slope =
      (dxOwn - dxNon + ∑ a, ell a * (owned a - nonowned a)) / slope := by
  rw [affine_price_gap]
  congr 1
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem matched_price_sign {A : Type*} [Fintype A] (p0 dxOwn dxNon : ℝ)
    (ell owned nonowned : A → ℝ) {slope : ℝ} (hs : 0 < slope) :
    let gap := affinePriceZero p0 (dxOwn + ∑ a, ell a * owned a) slope -
      affinePriceZero p0 (dxNon + ∑ a, ell a * nonowned a) slope
    let signed := dxOwn - dxNon + ∑ a, ell a * (owned a - nonowned a)
    (0 < gap ↔ 0 < signed) ∧ (gap = 0 ↔ signed = 0) ∧ (gap < 0 ↔ signed < 0) := by
  dsimp only
  rw [matched_price_gap]
  exact ⟨div_pos_iff_of_pos_right hs, by simp [div_eq_zero_iff, hs.ne'],
    by rw [div_lt_iff₀ hs, zero_mul]⟩

/-- Both histories' price cutoffs are constructed from their actual qualified
affine reads on the represented grid before their signed gap is evaluated. -/
theorem paired_matched_price {A : Type*} [Fintype A] {N K : ℕ}
    (price : Fin K → ℝ) (p0 : ℝ) (dx : Bool → ℝ)
    (ell : A → ℝ) (forecast : Bool → A → ℝ) {slope : ℝ} (hs : 0 < slope)
    (guard score : Bool → Fin K → ℝ → Fin N → ℝ) (r H : Bool → Fin K → ℝ)
    (search : ∀ o k, NativeSearch (guard o k) (score o k) (r o k) (H o k))
    (good money : Fin N)
    (hr : ∀ o k, r o k ≤ H o k)
    (hg : ∀ o k, 0 ≤ guard o k (r o k) good)
    (hm : ∀ o k, 0 ≤ guard o k (r o k) money)
    (others : ∀ o k j, j ≠ good → j ≠ money → guard o k (r o k) j < 0)
    (affine : ∀ o k, score o k (r o k) good - score o k (r o k) money =
      dx o + (∑ a, ell a * forecast o a) - slope * (price k - p0)) :
    let cutoff := fun o ↦ affinePriceZero p0 (dx o + ∑ a, ell a * forecast o a) slope
    (∀ o p, dx o + (∑ a, ell a * forecast o a) - slope * (p - p0) = 0 ↔
      p = cutoff o) ∧
    (∀ o k, (search o k).event = some (r o k,good) ↔ price k < cutoff o ∨
      (price k = cutoff o ∧ good ≤ money)) ∧
    cutoff true - cutoff false =
      (dx true - dx false + ∑ a, ell a * (forecast true a - forecast false a)) / slope := by
  intro cutoff
  have h (o : Bool) := matched_price_release price p0
    (dx o + ∑ a, ell a * forecast o a) hs (guard o) (score o) (r o) (H o)
      (search o) good money (hr o) (hg o) (hm o) (others o) (affine o)
  exact ⟨fun o ↦ (h o).2.1, fun o ↦ (h o).2.2,
    matched_price_gap p0 slope (dx true) (dx false) ell (forecast true) (forecast false)⟩

end
end MindFormal.Transactions
