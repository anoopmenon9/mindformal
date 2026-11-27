import MindFormal.Tools.CountableScopeRepair.Tail
set_option linter.style.header false
set_option linter.style.longLine false
namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set GroupsWorld ItoFiltration CountableScopeRepair
open scoped NNReal ENNReal BigOperators
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- PM2.4 uses the full read decomposition. A contains the complete
Stieltjes writer/push term, Hessian correction and any native ledger jumps.
The original combined row retains all coordinate noise correlations. -/
theorem comparison_survival (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : OriginalRow ℱ μ H J) (read A : ℝ≥0 → Ω → ℝ)
    (cap : Set Ω) {Δ drift b V ε : ℝ} (hb : 0 < b) (hV : 0 ≤ V)
    (hgap : drift + b < Δ)
    (hinit : ∀ ω ∈ cap, Δ ≤ read 0 ω)
    (hA : ∀ ω ∈ cap, ∀ t ≤ H, -drift ≤ A t ω)
    (hread : ∀ᵐ ω ∂μ, ∀ t ≤ H, read t ω = read 0 ω + A t ω + rowCont hB H f t ω)
    (henergy : ∀ ω ∈ cap, sourceEnergy H f ω ≤ ENNReal.ofReal V)
    (hcap : μ.real capᶜ ≤ ε) :
    μ.real {ω | ∃ t ≤ H, read t ω ≤ 0} ≤ rowPrice b V + ε := by
  have ht := row_bracket_tail_le hB H f hV hb
  have hs : {ω | ∃ t ≤ H, read t ω ≤ 0} ≤ᵐ[μ]
      {ω | (∃ t ≤ H, b ≤ |rowCont hB H f t ω|) ∧ sourceEnergy H f ω ≤ ENNReal.ofReal V} ∪ capᶜ := by
    filter_upwards [hread] with ω hr ⟨t,ht,hr0⟩
    by_cases hc : ω ∈ cap
    · left
      refine ⟨⟨t,ht,?_⟩,henergy ω hc⟩
      have h1 := hinit ω hc
      have h2 := hA ω hc t ht
      have h3 := hr t ht
      have h4 := neg_le_abs (rowCont hB H f t ω)
      linarith
    · exact Or.inr hc
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hs)).trans
    ((measureReal_union_le _ _).trans (add_le_add ht hcap))

/-- The cash/inventory event term is literal finite read increments.
It is not silently absorbed into a continuous writer. -/
theorem read_event_accounting {X L : Type*} (F : X → L → ℝ)
    (x : ℕ → X) (ledger : ℕ → L) (m : ℕ) :
    F (x m) (ledger m) - F (x 0) (ledger 0) =
      ∑ j ∈ Finset.range m,
        ((F (x (j+1)) (ledger j) - F (x j) (ledger j)) +
          (F (x (j+1)) (ledger (j+1)) - F (x (j+1)) (ledger j))) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring

theorem lipschitz_read_margin {X : Type*} [PseudoMetricSpace X] (read : X → ℝ)
    {L : ℝ≥0} (hl : LipschitzWith L read) {x reference : X} {Δ δ : ℝ}
    (href : Δ ≤ read reference) (htube : dist x reference ≤ δ)
    (hgap : (L : ℝ) * δ < Δ) : 0 < read x := by
  have h := hl.dist_le_mul x reference
  rw [Real.dist_eq] at h
  have hm := mul_le_mul_of_nonneg_left htube L.coe_nonneg
  have hn := (abs_le.mp (h.trans hm)).1
  linarith
end
end MindFormal.A595Trade
