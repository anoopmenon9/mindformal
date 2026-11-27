import MindFormal.Example.PageBankInterfaceChance
import MindFormal.Example.PageBankResult
set_option linter.style.header false

/-! PG1.14e with interface errors, on every world of the bank's class. -/
namespace MindFormal.PageBank.InWorld
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators

/-- The finite product bill is at most the sum bill, even when the initial
allowance exceeds one. No positivity of the initial lower bound is held. -/
theorem finite_product_error {a : ℝ} (ha : 0 ≤ a) (e : ℕ → ℝ) (n : ℕ)
    (he : ∀ j < n, 0 ≤ e j ∧ e j ≤ 1) :
    1 - (1 - a) * ∏ j ∈ Finset.range n, (1 - e j) ≤ a + ∑ j ∈ Finset.range n, e j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun j hj ↦ he j (by omega))
    have hnon : 0 ≤ ∏ j ∈ Finset.range n, (1 - e j) :=
      Finset.prod_nonneg (fun j hj ↦ sub_nonneg.mpr (he j (by
        have := Finset.mem_range.mp hj; omega)).2)
    have hone : (∏ j ∈ Finset.range n, (1 - e j)) ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj ↦ sub_nonneg.mpr (he j (by
        have := Finset.mem_range.mp hj; omega)).2)
        (fun j hj ↦ by have hh := (he j (by
          have := Finset.mem_range.mp hj; omega)).1; linarith)
    have hnonerr : 0 ≤ 1 - (1 - a) * ∏ j ∈ Finset.range n, (1 - e j) := by
      nlinarith [mul_nonneg ha hnon]
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    nlinarith [mul_nonneg (he n (by omega)).1 hnonerr]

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

/-- PG1.14e's interface extension, for every finite program and every world
of the class. K and the initial and conditional interface charges are the
entry's holds. All clocks, conditioning measurability, native acts, marks,
focus on the block certificate, innovation prices and the product are derived.
The ε sequence is unconstrained outside the finite program. -/
theorem interface_guarantee (K : Set Ω) (hK : MeasurableSet[G.filtration 0] K)
    (hH : (1 / 100 : ℝ) + n * (1 / 5) ≤ H) (ε₀ : ℝ) (ε : ℕ → ℝ)
    (hε : ∀ j < n, 0 ≤ ε j ∧ p + ε j < 1)
    (hI₀ : G.μ.real (Kᶜ ∪ (headerAgreement P s hs G hG H W)ᶜ) ≤ ε₀)
    (hI : ∀ j < n, G.μ.real (C K j \ I j) ≤ ε j * G.μ.real (C K j)) :
    (∀ j : Fin n, G.μ.real (C K j \ C K (j.val + 1)) / G.μ.real (C K j) ≤ p + ε j) ∧
    (∀ᵐ ω ∂G.μ, ∀ j : Fin n, ω ∈ C K j → ω ∉ bad j → ω ∈ I j →
      ∃ k t i, t ∈ Icc ((clock j ω : ℝ) + 1 / 10) (clock (j.val + 1) ω : ℝ) ∧
        ((((bank).supportHistory ω).native (clock (j.val + 1) ω) true).search k).event =
          some (t, i)) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      (1 - 24 * (p / 24) ^ 20 - ε₀) *
        ∏ j ∈ Finset.range n, (1 - p - ε j) ≤ G.μ.real good ∧
      G.μ.real goodᶜ ≤ 1 - (1 - 24 * (p / 24) ^ 20 - ε₀) *
        ∏ j ∈ Finset.range n, (1 - p - ε j) ∧
      1 - (1 - 24 * (p / 24) ^ 20 - ε₀) * ∏ j ∈ Finset.range n, (1 - p - ε j) ≤
        24 * (p / 24) ^ 20 + ε₀ + ∑ j ∈ Finset.range n, (p + ε j) ∧
      ∀ ω ∈ good,
        (∀ j : Fin n, ∃ i,
          ((((bank).supportHistory ω).native H false).search (j.val + 1)).event =
            some ((clock (j.val + 1) ω : ℝ), i) ∧
          (i == 2) = !(idealMarks P j (P.gates j).1 || idealMarks P j (P.gates j).2.1)) ∧
        ∀ k ≤ n, copiedMarks P (fun j ↦
          (((((bank).supportHistory ω).native H false).search (j.val + 1)).event).elim
            0 Prod.snd) k = idealMarks P k := by
  have := G.probability
  have hmass : ∀ k ≤ n,
      (1 - 24 * (p / 24) ^ 20 - ε₀) *
        ∏ j ∈ Finset.range k, (1 - p - ε j) ≤ G.μ.real (C K k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa only [Finset.range_zero, Finset.prod_empty, mul_one] using
        certificate_initial_mass P p hp hp1 G hG H W K hK hH hI₀
    | succ k ih =>
      intro hk
      have hfac : 0 ≤ 1 - p - ε k := by linarith [(hε k (by omega)).2]
      have hstep := certificate_mass_step P p hp hp1 G hG H W K hK hH
        (⟨k, by omega⟩ : Fin n) (hI k (by omega))
      rw [Finset.prod_range_succ]
      nlinarith [mul_le_mul_of_nonneg_right (ih (by omega)) hfac]
  refine ⟨fun j ↦ certificate_conditional_bill P p hp hp1 G hG H W K hK hH j
    (hε j j.isLt).1 (hI j j.isLt), ?_, C K n, ?_, hmass n le_rfl, ?_, ?_, ?_⟩
  · filter_upwards [physicalBrownian_good_ae (bank).own.data.toPhysicalNoiseData]
      with ω hω
    intro j hc hn hi
    exact (certificates_step P s hs G hG H W K j hω hc hn hi).2
  · exact (blockClock_stopping P s hs G hG H W n).measurableSpace_le _
      (certificates_known P s hs G hG H W K hK hH n le_rfl)
  · have hm := (blockClock_stopping P s hs G hG H W n).measurableSpace_le _
      (certificates_known P s hs G hG H W K hK hH n le_rfl)
    have hcomp := probReal_add_probReal_compl (μ := G.μ) hm
    linarith [hmass n le_rfl]
  · have hε₀ : 0 ≤ ε₀ := measureReal_nonneg.trans hI₀
    have hb := finite_product_error (a := 24 * (p / 24) ^ 20 + ε₀)
      (by positivity) (fun j ↦ p + ε j) n
      (fun j hj ↦ ⟨by linarith [(hε j hj).1], (hε j hj).2.le⟩)
    simpa only [sub_add_eq_sub_sub] using hb
  · intro ω hc
    have hB : clock n ω ≤ H :=
      (blockClock_bound P s hs G hG H W n ω).trans (by exact_mod_cast hH)
    have hn := (certificates_native P s hs G hG H W K le_rfl hc H hB).2
    have hbits : ∀ j : Fin n, ∃ i,
        ((((bank).supportHistory ω).native H false).search (j.val + 1)).event =
          some ((clock (j.val + 1) ω : ℝ), i) ∧
        (i == 2) = !(idealMarks P j (P.gates j).1 || idealMarks P j (P.gates j).2.1) := by
      intro j
      obtain ⟨i, hi, hb⟩ := hn j j.isLt
      exact ⟨i, hi, correct_decodes _ _ _ hb⟩
    refine ⟨hbits, ?_⟩
    intro k hk
    apply copiedMarks_eq_of_bits P _ hk
    intro j _
    obtain ⟨i, hi, hb⟩ := hbits j
    simpa only [hi, Option.elim] using hb

end
end MindFormal.PageBank.InWorld
