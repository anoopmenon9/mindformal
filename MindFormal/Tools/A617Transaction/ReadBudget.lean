import MindFormal.Tools.A617Transaction.ReadProcess
import MindFormal.Tools.SequentialEvents

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A617Transaction
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld CountableScopeRepair Set Filter
open scoped NNReal ENNReal BigOperators

/-- A bound on cumulative adverse variation, expressed on all finite time
partitions. Ledger jumps belong in this process as well as continuous writes. -/
def AdverseBudget (A : ℝ≥0 → ℝ) (H : ℝ≥0) (v : ℝ) : Prop :=
  ∀ (n : ℕ) (t : Fin (n+1) → ℝ≥0), t 0=0 → Monotone t → (∀ i, t i ≤ H) →
    (∑ i : Fin n, max 0 (A (t i.castSucc)-A (t i.succ))) ≤ v

theorem AdverseBudget.lower {A : ℝ≥0 → ℝ} {H : ℝ≥0} {v : ℝ}
    (h : AdverseBudget A H v) {s : ℝ≥0} (hs : s ≤ H) : -v ≤ A s-A 0 := by
  let t : Fin 2 → ℝ≥0 := fun i ↦ if i=0 then 0 else s
  have hm : Monotone t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have hb : ∀ i, t i ≤ H := by
    intro i
    fin_cases i
    · exact bot_le
    · exact hs
  have hh := h 1 t (by simp [t]) hm hb
  norm_num [t] at hh
  linarith [hh.2]

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- One original-row bill per tested read, one common cap bill. Strict
deterministic slack permits b=0 exactly when the bracket bound is zero. -/
theorem complete_read_battery (hB : BrownianFiltration μ ℱ B)
    {K : Type*} [Fintype K] (H : ℝ≥0) (f : K → OriginalRow ℱ μ H J)
    (read A : K → ℝ≥0 → Ω → ℝ) (cap : Set Ω)
    (Δ drift b V : K → ℝ) {ε : ℝ}
    (hb : ∀ k, 0 ≤ b k) (hV : ∀ k, 0 ≤ V k)
    (hpos : ∀ k, V k≠0 → 0 < b k)
    (hgap : ∀ k, drift k+b k < Δ k)
    (hinit : ∀ ω ∈ cap, ∀ k, Δ k ≤ read k 0 ω)
    (hA : ∀ ω ∈ cap, ∀ k t, t ≤ H → -drift k ≤ A k t ω)
    (hread : ∀ᵐ ω ∂μ, ω ∈ cap → ∀ k t, t ≤ H →
      read k t ω=read k 0 ω+A k t ω+rowCont hB H (f k) t ω)
    (henergy : ∀ ω ∈ cap, ∀ k, sourceEnergy H (f k) ω ≤ ENNReal.ofReal (V k))
    (hcap : μ.real capᶜ ≤ ε) :
    μ.real {ω | ∃ k t, t ≤ H ∧ read k t ω ≤ 0} ≤
      ε+∑ k, rowPrice (b k) (V k) := by
  let bad := fun k ↦ {ω | (∃ t ≤ H, b k < |rowCont hB H (f k) t ω|) ∧
    sourceEnergy H (f k) ω ≤ ENNReal.ofReal (V k)}
  have hs : {ω | ∃ k t, t ≤ H ∧ read k t ω ≤ 0} ≤ᵐ[μ] capᶜ ∪ ⋃ k, bad k := by
    filter_upwards [hread] with ω hr ⟨k,t,ht,hlose⟩
    by_cases hc : ω ∈ cap
    · right
      refine mem_iUnion.mpr ⟨k,⟨⟨t,ht,?_⟩,henergy ω hc k⟩⟩
      have hi := hinit ω hc k
      have ha := hA ω hc k t ht
      have he := hr hc k t ht
      have hn := neg_le_abs (rowCont hB H (f k) t ω)
      have hg := hgap k
      linarith
    · exact Or.inl hc
  calc
    _ ≤ μ.real (capᶜ ∪ ⋃ k, bad k) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hs)
    _ ≤ μ.real capᶜ+μ.real (⋃ k, bad k) := measureReal_union_le _ _
    _ ≤ ε+∑ k, μ.real (bad k) := add_le_add hcap (measureReal_iUnion_fintype_le bad)
    _ ≤ _ := add_le_add_right (Finset.sum_le_sum fun k _ ↦
      row_bracket_tail hB H (f k) (hV k) (hb k) (hpos k)) ε

end
end MindFormal.A617Transaction
