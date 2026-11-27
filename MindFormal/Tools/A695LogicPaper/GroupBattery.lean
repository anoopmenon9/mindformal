import MindFormal.Tools.A695LogicPaper.GroupedEpisodes
import MindFormal.Tools.A617Judgment.EpisodeBatteryProbability

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Grouped
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {G J : ℕ}

abbrev Word (G J m : ℕ) := (k : Fin (m+1)) × (Fin k.val → Port G J)

def wordSet {m : ℕ} (w : Word G J m) : Finset (Port G J) :=
  Finset.univ.image w.2

theorem wordSet_card {m : ℕ} (w : Word G J m) : (wordSet w).card ≤ m := by
  calc
    (wordSet w).card ≤ (Finset.univ : Finset (Fin w.1.val)).card := Finset.card_image_le
    _ = w.1.val := by simp
    _ ≤ m := by have hh := w.1.isLt; omega

theorem word_count (m : ℕ) :
    Fintype.card (Word G J m)=∑ k : Fin (m+1),(G*J)^k.val := by
  simp [Word,Fintype.card_sigma]

def closure (S : Set (Port G J)) : Set (Port G J) :=
  {i | ∃ j ∈ S,groupIndex j=groupIndex i}

def denotes (valuation : Fin G → Bool) (i : Port G J) : Prop :=
  valuation (groupIndex i)=true

def entails (S : Set (Port G J)) (i : Port G J) : Prop :=
  ∀ valuation : Fin G → Bool,(∀ j ∈ S,denotes valuation j) → denotes valuation i

/-- Each group names its own independent Boolean atom. No exclusivity,
negation, implication or formula calculus is added to this annotation. -/
theorem entails_iff_closure (S : Set (Port G J)) (i : Port G J) :
    entails S i ↔ i ∈ closure S := by
  classical
  constructor
  · intro h
    by_contra hn
    let valuation : Fin G → Bool := fun k ↦ decide (k ≠ groupIndex i)
    have hv (j : Port G J) (hj : j ∈ S) : denotes valuation j := by
      have hne : groupIndex j ≠ groupIndex i := fun he ↦ hn ⟨j,hj,he⟩
      simpa only [denotes,valuation,decide_eq_true_eq] using hne
    have hh := h valuation hv
    simp [denotes,valuation] at hh
  · rintro ⟨j,hj,he⟩ valuation hv
    simpa only [denotes,← he] using hv j hj

theorem closure_empty : closure (G := G) (J := J) ∅=∅ := by
  ext i
  simp [closure]

theorem closure_extensive (S : Set (Port G J)) : S ⊆ closure S :=
  fun i hi ↦ ⟨i,hi,rfl⟩

theorem closure_monotone : Monotone (closure (G := G) (J := J)) := by
  rintro S T h i ⟨j,hj,he⟩
  exact ⟨j,h hj,he⟩

theorem closure_idempotent (S : Set (Port G J)) : closure (closure S)=closure S := by
  ext i
  constructor
  · rintro ⟨j,⟨k,hk,hkj⟩,hji⟩
    exact ⟨k,hk,hkj.trans hji⟩
  · exact fun hi ↦ closure_extensive (closure S) hi

/-- Presenting an already concluded atom preserves the entire set. This
gives both cautious monotonicity and matched-prefix cut on the battery. -/
theorem closure_insert (S : Set (Port G J)) (j : Port G J) (hj : j ∈ closure S) :
    closure (insert j S)=closure S := by
  apply Set.Subset.antisymm _ (closure_monotone (Set.subset_insert j S))
  rintro i ⟨k,hk,he⟩
  rcases hk with rfl | hk
  · obtain ⟨l,hl,hlj⟩ := hj
    exact ⟨l,hl,hlj.trans he⟩
  · exact ⟨k,hk,he⟩

theorem closure_two_context_cut (S T : Set (Port G J)) (j i : Port G J)
    (hj : j ∈ closure S) (hi : i ∈ closure (insert j T)) :
    i ∈ closure (S∪T) := by
  obtain ⟨k,hk,he⟩ := hi
  rcases hk with rfl | hk
  · obtain ⟨l,hl,hlj⟩ := hj
    exact ⟨l,Or.inl hl,hlj.trans he⟩
  · exact ⟨k,Or.inr hk,he⟩

theorem no_empty_atom (i : Port G J) : ¬entails ∅ i := by
  rw [entails_iff_closure,closure_empty]
  exact id

/-- One event for every physical word pays the sum of the actual word
prices. The assertion uses the supplied joint distribution and no
independence between acquisition, response, or different words. -/
theorem battery_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ)
    (events : Word G J m → Set Ω) (hmeas : ∀ w,MeasurableSet (events w))
    (price : Word G J m → ℝ) (hprice : ∀ w,1-price w ≤ μ.real (events w)) :
    MeasurableSet (⋂ w,events w) ∧
      1-∑ w,price w ≤ μ.real (⋂ w,events w) :=
  A617Judgment.finite_intersection_probability μ events hmeas price hprice

/-- A joint event of mass above one half determines every individual
majority bit. The answer event itself need not be replaced by a proxy. -/
theorem majority_on_event {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set Ω) (hS : MeasurableSet S)
    (hm : (1/2:ℝ) < μ.real S) (answer : Ω → Prop) (expected : Prop)
    (h : ∀ ω ∈ S,answer ω ↔ expected) :
    ((1/2:ℝ) < μ.real {ω | answer ω} ↔ expected) := by
  by_cases he : expected
  · have hs : S ⊆ {ω | answer ω} := fun ω hω ↦ (h ω hω).mpr he
    exact ⟨fun _ ↦ he,fun _ ↦ hm.trans_le (measureReal_mono hs)⟩
  · have hs : {ω | answer ω} ⊆ Sᶜ := by
      intro ω ha hω
      exact he ((h ω hω).mp ha)
    have hp := measureReal_mono (μ := μ) hs
    rw [measureReal_compl hS] at hp
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one] at hp
    change μ.real {ω | answer ω} ≤ 1-μ.real S at hp
    have hn : ¬ (1/2:ℝ) < μ.real {ω | answer ω} := by linarith
    exact ⟨fun hh ↦ (hn hh).elim,fun hh ↦ (he hh).elim⟩

/-- At a settled normalized comparison the entire positive pool bounds
the number of aware ports. This is a balance fact, with no transient cap. -/
theorem settled_resource {N : ℕ} {σ g α : ℝ} (hσ : 0 < σ)
    (f : Fin N → ℝ) (hf : ∀ i,0 ≤ f i) (S : Finset (Fin N))
    (hS : ∀ i ∈ S,g+α ≤ f i/(σ+∑ j,f j)) :
    S.card*(g+α) < 1 := by
  have hsum : 0 ≤ ∑ j,f j := Finset.sum_nonneg fun i _ ↦ hf i
  have hd : 0 < σ+∑ j,f j := add_pos_of_pos_of_nonneg hσ hsum
  calc
    _ = ∑ _ ∈ S,(g+α) := by simp; ring
    _ ≤ ∑ i ∈ S,f i/(σ+∑ j,f j) := Finset.sum_le_sum hS
    _ ≤ ∑ i,f i/(σ+∑ j,f j) :=
      Finset.sum_le_univ_sum_of_nonneg fun i ↦ div_nonneg (hf i) hd.le
    _ = (∑ i,f i)/(σ+∑ j,f j) := by rw [Finset.sum_div]
    _ < 1 := (div_lt_one hd).mpr (by linarith)

end
end MindFormal.A695LogicPaper.Grouped
