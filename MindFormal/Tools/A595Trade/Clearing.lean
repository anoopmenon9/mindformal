import MindFormal.Tools.A595Trade.Allocation
set_option linter.style.header false

/-! The unit-good quasilinear bundle corner. The interval concerns the
complete asserted budget domain. A finite taught menu certifies only its own
comparisons. Net reallocation is distinct from gross route length. -/

namespace MindFormal.A595Trade
noncomputable section
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def bundleUtility (c b : ℝ) (owns : Bool) (money : ℝ) : ℝ :=
  c * ((if owns then b else 0) + money)

theorem bundle_gains (c b cash price : ℝ) (hc : 0 < c) :
    bundleUtility c b true (cash-price) - bundleUtility c b false cash = c*(b-price) ∧
    bundleUtility c b false (cash+price) - bundleUtility c b true cash = c*(price-b) ∧
    (bundleUtility c b false cash < bundleUtility c b true (cash-price) ↔ price < b) ∧
    (bundleUtility c b true cash < bundleUtility c b false (cash+price) ↔ b < price) := by
  dsimp [bundleUtility]
  constructor
  · ring
  constructor
  · ring
  constructor <;> constructor <;> intro h <;> nlinarith

def DemandCompatible (b : ℕ → ℝ) (price : ℝ) (h : Finset ℕ) (N : ℕ) : Prop :=
  (∀ i ∈ h, price ≤ b i) ∧ (∀ i < N, i ∉ h → b i ≤ price)

def Clears (b : ℕ → ℝ) (price : ℝ) (N K : ℕ) : Prop :=
  ∃ h : Finset ℕ, h.card = K ∧ h ⊆ range N ∧ DemandCompatible b price h N

theorem clearing_holders {N K : ℕ} {b : ℕ → ℝ} {price : ℝ} {h : Finset ℕ}
    (hK : K ≤ N) (hc : h.card = K) (hr : h ⊆ range N)
    (hb : StrictMonoOn b (Set.Iio N)) (hd : DemandCompatible b price h N) :
    h = top N K := by
  by_contra hn
  obtain ⟨s, hs, t, ht, _, hth, hst⟩ := missing_pair hK hc hr hn
  have hbs := hd.1 s hs
  have hbt := hd.2 t (mem_Ico.mp ht).2 hth
  have hstrict := hb (mem_range.mp (hr hs)) (mem_Ico.mp ht).2 hst
  linarith

theorem clearing_interval {N K : ℕ} {b : ℕ → ℝ} {price : ℝ}
    (hK : 0 < K) (hKN : K < N) (hb : StrictMonoOn b (Set.Iio N)) :
    Clears b price N K ↔ b (N-K-1) ≤ price ∧ price ≤ b (N-K) := by
  have hkN := hKN.le
  have hcut : N-K < N := by omega
  have hlow : N-K-1 < N-K := by omega
  have htop : DemandCompatible b price (top N K) N ↔
      b (N-K-1) ≤ price ∧ price ≤ b (N-K) := by
    constructor
    · intro hd
      refine ⟨hd.2 (N-K-1) (by omega) ?_, hd.1 (N-K) ?_⟩
      · simp only [top, mem_Ico, not_and]
        omega
      · exact mem_Ico.mpr ⟨le_rfl, hcut⟩
    · rintro ⟨hl, hu⟩
      constructor
      · intro i hi
        have hi' := mem_Ico.mp hi
        exact hu.trans (hb.monotoneOn hcut hi'.2 hi'.1)
      · intro i hi hin
        have hilt : i < N-K := by
          simp only [top, mem_Ico, not_and] at hin
          omega
        exact (hb.monotoneOn hi (hlow.trans hcut) (by omega : i ≤ N-K-1)).trans hl
  constructor
  · rintro ⟨h, hc, hr, hd⟩
    rw [clearing_holders hkN hc hr hb hd] at hd
    exact htop.mp hd
  · intro hp
    exact ⟨top N K, top_card hkN, fun i hi ↦ mem_range.mpr (mem_Ico.mp hi).2,
      htop.mpr hp⟩

def missing (target h : Finset ℕ) : ℕ := (target \ h).card

theorem missing_equals_excess {target h : Finset ℕ} (hc : target.card = h.card) :
    missing target h = (h \ target).card := by
  unfold missing
  rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm h target, hc]

theorem missing_transfer_le_one (target h : Finset ℕ) (s b : ℕ) :
    missing target h ≤ missing target (transfer h s b) + 1 := by
  classical
  have hsub : target \ h ⊆ insert b (target \ transfer h s b) := by
    intro i hi
    by_cases hib : i = b
    · exact mem_insert.mpr (Or.inl hib)
    · apply mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1, ?_⟩))
      simp only [transfer, mem_insert, mem_erase]
      exact not_or.mpr ⟨hib, fun hh ↦ (mem_sdiff.mp hi).2 hh.2⟩
  exact (card_le_card hsub).trans (card_insert_le _ _)

/-- A complete budget domain retains both binary holdings choices. -/
def Budget (price wealth : ℝ) (z : Bool × ℝ) : Prop :=
  0 ≤ z.2 ∧ z.2 + (if z.1 then price else 0) = wealth

def LearnedOrder (c b price wealth : ℝ) (pref : (Bool × ℝ) → (Bool × ℝ) → Prop) : Prop :=
  ∀ x, Budget price wealth x → ∀ y, Budget price wealth y →
    (pref x y ↔ bundleUtility c b x.1 x.2 ≤ bundleUtility c b y.1 y.2)

theorem full_budget_demand {c b price wealth : ℝ} (hc : 0 < c)
    (hw : 0 ≤ wealth) (haff : price ≤ wealth)
    {pref : (Bool × ℝ) → (Bool × ℝ) → Prop} (hl : LearnedOrder c b price wealth pref) :
    ((∀ z, Budget price wealth z → pref z (true, wealth-price)) ↔ price ≤ b) ∧
    ((∀ z, Budget price wealth z → pref z (false, wealth)) ↔ b ≤ price) := by
  have hown : Budget price wealth (true, wealth-price) := ⟨by linarith, by simp⟩
  have hnone : Budget price wealth (false, wealth) := ⟨hw, by simp⟩
  constructor
  · constructor
    · intro h
      have hh := (hl _ hnone _ hown).mp (h _ hnone)
      dsimp [bundleUtility] at hh
      nlinarith
    · intro hp z hz
      apply (hl z hz _ hown).mpr
      rcases z with ⟨own, cash⟩
      cases own <;> dsimp [Budget, bundleUtility] at * <;> nlinarith [hz.2]
  · constructor
    · intro h
      have hh := (hl _ hown _ hnone).mp (h _ hown)
      dsimp [bundleUtility] at hh
      nlinarith
    · intro hp z hz
      apply (hl z hz _ hnone).mpr
      rcases z with ⟨own, cash⟩
      cases own <;> dsimp [Budget, bundleUtility] at * <;> nlinarith [hz.2]

theorem missing_transfer {target h : Finset ℕ} {s b : ℕ}
    (hst : s ∉ target) (hb : b ∉ h) (hbt : b ∈ target) :
    missing target (transfer h s b) + 1 = missing target h := by
  have he : target \ transfer h s b = (target \ h).erase b := by
    ext i
    simp only [transfer, mem_sdiff, mem_insert, mem_erase]
    aesop
  unfold missing
  rw [he, card_erase_of_mem (mem_sdiff.mpr ⟨hbt, hb⟩)]
  exact Nat.sub_add_cancel (card_pos.mpr ⟨b, mem_sdiff.mpr ⟨hbt, hb⟩⟩)

theorem common_price_direct {N K : ℕ} {b : ℕ → ℝ} {price : ℝ} {s t : ℕ}
    (hK : 0 < K) (hKN : K < N) (hb : StrictMonoOn b (Set.Iio N))
    (hprice : b (N - K - 1) < price ∧ price < b (N - K))
    (hs : s < N) (ht : t < N) (hag : b s < price ∧ price < b t) :
    s ∉ top N K ∧ t ∈ top N K := by
  have hcut : N-K < N := by omega
  have hlow : N-K-1 < N := by omega
  constructor
  · intro hmem
    have hm := (mem_Ico.mp hmem).1
    have hc := hb.monotoneOn hcut hs hm
    linarith [hprice.2, hag.1]
  · apply mem_Ico.mpr
    refine ⟨?_, ht⟩
    by_contra hn
    have hm : t ≤ N-K-1 := by omega
    have hc := hb.monotoneOn ht hlow hm
    linarith [hprice.1, hag.2]

end
end MindFormal.A595Trade
