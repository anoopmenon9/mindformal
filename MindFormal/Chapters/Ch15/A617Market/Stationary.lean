import MindTag
import MindFormal.Tools.A617Market.MarkTransport
import MindFormal.Run.A617Market.Marks

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.A617Market
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A595Trade
open scoped NNReal

/-- 18.11.37, L618. P: the two complete encounter-state kernels and their
invariant probability laws. H: the printed uniform whole-kernel coupling
with rate 0<=r<1, measurable common distance, and finite first moments.
C: the invariant W1 transport distance is at most epsilon0/(1-r). This
uses arbitrarily near-optimal invariant starts and one actual coupled step;
it neither iterates a finite certificate nor asserts invariant existence.
The state includes gain, every value kind, traces, both residual releases,
unfinished pulses, inventory, balances and retained causal-world data. -/
@[clause "18.11" 37]
theorem result_18_11_37_L618 {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (K L : Kernel X X)
    (c : CoupledStep K L) (hP : K ∘ₘ P=P) (hQ : L ∘ₘ Q=Q)
    (hd : Measurable (fun z : X × X ↦ dist z.1 z.2)) (o : X)
    (hPm : Integrable (fun x ↦ dist x o) P) (hQm : Integrable (fun x ↦ dist x o) Q)
    {r e : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ z,(∫ y,dist y.1 y.2 ∂c.joint z) ≤ r*dist z.1 z.2+e) :
    wassersteinOne P Q ≤ e/(1-r) :=
  stationary_wasserstein_bound P Q K L c hP hQ hd o hPm hQm hr hr1 hbound

/-- 18.11.38, L618. P/H: the same whole-state stationary coupling and the
complete actual finite paid-price mark, including every refusal, failed
first act and unaffordable opportunity. Its conditional mark kernel is
constructed from the original native history and random ledger. H: the
printed mark-coupling mismatch bound epsilon1+L1*d, L1>=0. C: its invariant
price-mark law and the reference mark law differ in TV by at most
epsilon1+L1*epsilon0/(1-r). No conditioning or acceptance reserve is hidden. -/
@[clause "18.11" 38]
theorem result_18_11_38_L618 {Ω J X : Type*} [mΩ : MeasurableSpace Ω]
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {N K : ℕ} {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
    [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    (native : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (enter : Ω → X) (H : ℝ≥0) (offers : List (Ticket M × Fin K))
    (s : Ω → Ledger N) (hs : LedgerMeasurable s) (Q : Measure X) [IsProbabilityMeasure Q]
    (K₀ L₀ : Kernel X X) (c : CoupledStep K₀ L₀)
    (hP : K₀ ∘ₘ μ.map enter=μ.map enter) (hQ : L₀ ∘ₘ Q=Q)
    (hd : Measurable (fun z : X × X ↦ dist z.1 z.2)) (o : X)
    (hPm : Integrable (fun x ↦ dist x o) (μ.map enter))
    (hQm : Integrable (fun x ↦ dist x o) Q)
    (R : Kernel X (Option (Fin K))) [IsMarkovKernel R]
    (cm : CoupledMarks (firstPaidKernel native enter H offers s) R)
    {r e₀ e₁ L₁ : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hL : 0 ≤ L₁)
    (hbound : ∀ z,(∫ y,dist y.1 y.2 ∂c.joint z) ≤ r*dist z.1 z.2+e₀)
    (hm : ∀ z,(cm.joint z).real {y | y.1≠y.2} ≤ e₁+L₁*dist z.1 z.2)
    (he : Measurable enter) :
    Page.totalVariation (firstPaidKernel native enter H offers s ∘ₘ μ.map enter)
      (R ∘ₘ Q) ≤ e₁+L₁*e₀/(1-r) ∧
    ∀ k,paidMass native H offers s hs k=
      ∫ x,paidRow native enter H offers s (fun z ↦ decide (z=some k)) x ∂μ.map enter := by
  have : IsProbabilityMeasure (μ.map enter) := inferInstance
  have : IsMarkovKernel (firstPaidKernel native enter H offers s) := by
    unfold firstPaidKernel encounterKernel
    infer_instance
  have hstate := result_18_11_37_L618 (μ.map enter) Q K₀ L₀ c hP hQ hd o hPm hQm hr hr1 hbound
  have hmark := stationary_mark_bound (μ.map enter) Q
    (firstPaidKernel native enter H offers s) R cm hd o hPm hQm hL hm
  constructor
  · calc
      _ ≤ e₁+L₁*wassersteinOne (μ.map enter) Q := hmark
      _ ≤ e₁+L₁*(e₀/(1-r)) := by gcongr
      _ = _ := by ring
  · exact paidMass_eq_row native enter he H offers s hs

end
end MindFormal.A617Market
