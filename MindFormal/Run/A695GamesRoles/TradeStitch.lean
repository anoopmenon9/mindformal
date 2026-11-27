import MindFormal.Tools.A695GamesRoles.TradeBands
import MindFormal.Run.CountableScopeRepair.WindowEstimates

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld ItoFiltration
open CountableScopeRepair OriginalWindows
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Finite J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {H : ℝ≥0} {X : I → ℝ≥0 → Ω → ℝ} {loading : I → ℝ≥0 × Ω → J → ℝ}

/-- The complete finite stochastic integral selected by past holdings.
The source index stays J; each coefficient multiplies its full row. -/
def tradeLoading (τ σ : I → Ω → ℝ≥0) (Z : I → Ω → ℝ)
    (loading : I → ℝ≥0 × Ω → J → ℝ) (z : ℝ≥0 × Ω) (j : J) : ℝ :=
  ∑ i, (if τ i z.2 < z.1 ∧ z.1 ≤ σ i z.2 then Z i z.2 else 0)*loading i z j

def tradeRemainder (τ σ : I → Ω → ℝ≥0) (Z : I → Ω → ℝ)
    (X : I → ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, Z i ω*(X i (σ i ω) ω-X i (τ i ω) ω)

variable (w : (i : I) → ℕ → Window hB H (X i) (loading i))
  (cover : ∀ i, ∀ᵐ ω ∂μ, ∃ k, (w i k).time ω=H)
  (τ σ : I → Ω → ℝ≥0)
  (hτ : ∀ i, IsStoppingTime ℱ (fun ω ↦ (τ i ω:WithTop ℝ≥0)))
  (hσ : ∀ i, IsStoppingTime ℱ (fun ω ↦ (σ i ω:WithTop ℝ≥0)))
  (order : ∀ i ω, τ i ω ≤ σ i ω)
  (horizon : ∀ i ω, σ i ω ≤ H) (Z : I → Ω → ℝ)
  (known : ∀ i, KnownAtStop (ℱ := ℱ) (fun ω ↦ (τ i ω:WithTop ℝ≥0)) (Z i))

def localTradeRow (k : ℕ) : OriginalRow ℱ μ H J :=
  projectedRow H (fun _ : I ↦ (1:ℝ)) fun i ↦ tradeBand H (hτ i) (hσ i)
    (fun ω ↦ WithTop.coe_le_coe.mpr (order i ω))
    ((known i).clip (Nat.cast_nonneg k)) (fun ω ↦ A617Settling.clip_bounds (Nat.cast_nonneg k) (Z i ω))
    (Window.cumulative (w i) k).row

include horizon in
/-- The original row and its complete bracket agree when the original
localizations cover H and the proof's coefficient truncation is inactive.
No bounds on the physical mind have been introduced. -/
theorem localTradeRow_identity (k : ℕ) : ∀ᵐ ω ∂μ,
    (∀ i, (Window.cumulative (w i) k).time ω=H) →
    (∀ i, |Z i ω| ≤ (k:ℝ)) →
    rowCont hB H (localTradeRow w τ σ hτ hσ order Z known k) H ω =
      tradeRemainder τ σ Z X ω ∧
    sourceEnergy H (localTradeRow w τ σ hτ hσ order Z known k) ω =
      OriginalWindows.bracket H (tradeLoading τ σ Z loading) ω := by
  let f (i : I) := tradeBand H (hτ i) (hσ i)
    (fun ω ↦ WithTop.coe_le_coe.mpr (order i ω))
    ((known i).clip (Nat.cast_nonneg k)) (fun ω ↦ A617Settling.clip_bounds (Nat.cast_nonneg k) (Z i ω))
    (Window.cumulative (w i) k).row
  have hload := ae_time_of_pred (ae_all_iff.mpr fun i : I ↦ ae_all_iff.mpr fun j : J ↦
    tradeBand_coe H (hτ i) (hσ i) (fun ω ↦ WithTop.coe_le_coe.mpr (order i ω))
      ((known i).clip (Nat.cast_nonneg k))
      (fun ω ↦ A617Settling.clip_bounds (Nat.cast_nonneg k) (Z i ω))
      (Window.cumulative (w i) k).row j)
  have hsum := ae_time_of_pred (projectedRow_coe H (fun _ : I ↦ (1:ℝ)) f)
  filter_upwards [ae_all_iff.mpr fun i : I ↦ (Window.cumulative (w i) k).full_identity,
    ae_all_iff.mpr fun i : I ↦ (Window.cumulative (w i) k).row_native,
    rowCont_projected hB H (fun _ : I ↦ (1:ℝ)) f,
    ae_all_iff.mpr fun i : I ↦ tradeBand_terminal hB H (hτ i) (hσ i)
      (fun ω ↦ WithTop.coe_le_coe.mpr (order i ω))
      ((known i).clip (Nat.cast_nonneg k))
      (fun ω ↦ A617Settling.clip_bounds (Nat.cast_nonneg k) (Z i ω))
      (Window.cumulative (w i) k).row, hload,hsum]
    with ω hp hn hs ht hl hc hfull hbound
  have hid (i : I) := (hp i (hfull i)).1
  have hclip (i : I) := A617Settling.clip_eq (hbound i)
  constructor
  · change rowCont hB H (projectedRow H (fun _ : I ↦ (1:ℝ)) f) H ω = _
    rw [hs H]
    unfold tradeRemainder
    apply Finset.sum_congr rfl
    intro i _
    rw [one_mul,ht i,hclip i]
    have hsigma : (min (σ i ω:WithTop ℝ≥0) H).untopA = σ i ω := by
      rw [min_eq_left (WithTop.coe_le_coe.mpr (horizon i ω))]; rfl
    have htau : (min (τ i ω:WithTop ℝ≥0) H).untopA = τ i ω := by
      rw [min_eq_left (WithTop.coe_le_coe.mpr ((order i ω).trans (horizon i ω)))]; rfl
    rw [hsigma,htau,hid i _ (horizon i ω),hid i _ ((order i ω).trans (horizon i ω))]
  · apply lintegral_congr_ae
    filter_upwards [hl,hc,ae_all_iff.mpr hn,ae_restrict_mem measurableSet_Ioc] with t hl hc hn ht
    apply tsum_congr
    intro j
    change ‖(projectedRow H (fun _ : I ↦ (1:ℝ)) f) j (t,ω)‖ₑ^2 = _
    rw [hc j]
    congr 2
    unfold tradeLoading
    apply Finset.sum_congr rfl
    intro i _
    rw [one_mul,hl i j,hn i j,hfull i,ite_eq_left ht.2,hclip i]
    simp only [WithTop.coe_lt_coe,WithTop.coe_le_coe]

include w cover hτ hσ order horizon known in
/-- Native holdings noise inherits its original-source exponential price
through exhausting equation windows. This is valid without a global
square-integrability bound or independence among component innovations. -/
theorem tradeRemainder_tail {b V : ℝ} (hV : 0 ≤ V) (hb : 0 < b) :
    μ.real {ω | b ≤ |tradeRemainder τ σ Z X ω| ∧
      OriginalWindows.bracket H (tradeLoading τ σ Z loading) ω ≤ ENNReal.ofReal V}
      ≤ rowPrice b V := by
  let f := localTradeRow w τ σ hτ hσ order Z known
  apply price_of_eventual _ (fun k ↦ {ω | (∃ t ≤ H, b ≤ |rowCont hB H (f k) t ω|) ∧
    sourceEnergy H (f k) ω ≤ ENNReal.ofReal V})
    (fun k ↦ row_bracket_tail_le hB H (f k) hV hb)
  filter_upwards [ae_all_iff.mpr fun i : I ↦ Window.cumulative_exhausts (w i) (cover i),
    ae_all_iff.mpr (localTradeRow_identity w τ σ hτ hσ order horizon Z known)]
    with ω hex hid hbad
  have htime : ∀ᶠ k in atTop, ∀ i, (Window.cumulative (w i) k).time ω=H := by
    apply Filter.eventually_all.mpr
    intro i
    obtain ⟨K,hK⟩ := hex i
    exact eventually_atTop.mpr ⟨K,hK⟩
  have hbound : ∀ᶠ (k : ℕ) in atTop, ∀ i, |Z i ω| ≤ (k:ℝ) := by
    apply Filter.eventually_all.mpr
    intro i
    obtain ⟨K,hK⟩ := exists_nat_gt |Z i ω|
    exact eventually_atTop.mpr ⟨K,fun k hk ↦ hK.le.trans (Nat.cast_le.mpr hk)⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp (htime.and hbound)
  refine ⟨K,fun k hk ↦ ?_⟩
  obtain ⟨hp,hq⟩ := hid k (hK k hk).1 (hK k hk).2
  exact ⟨⟨H,le_rfl,by simpa only [f,hp] using hbad.1⟩,
    by simpa only [f,hq] using hbad.2⟩

end
end MindFormal.A695GamesRoles
