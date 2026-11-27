import MindFormal.Run.A641Awareness.MeanGeometry
import MindFormal.Tools.A641Awareness.MatrixBills

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory GroupsWorld GivenCompleteHistory Module Submodule Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) (hB:=hB))
  {R C : Type*} [Fintype R] [Fintype C]

/-- A fixed monitored matrix instrument. The complete native writer and
normalization pool stay inside every entry. Repeated/omitted monitored
rows or columns never change the underlying finite group. -/
def meanInstrument (member : R → A) (receiver : (r : R) → Fin (N (member r)))
    (column : (r : R) → C → Fin (N (member r))) (H : ℝ≥0) (ω : Ω) : Matrix R C ℝ :=
  fun r j ↦ timeMean H (meanWeight E (member r) ω (receiver r) (column r j))

def principalInstrument (member : R → A) (receiver : (r : R) → Fin (N (member r)))
    (column : (r : R) → C → Fin (N (member r))) (H : ℝ≥0) (ω : Ω) : Matrix R C ℝ :=
  fun r j ↦ timeMean H (meanForce E (member r) ω (receiver r))/
    timeMean H (loss E (member r) ω (receiver r))*
      timeMean H (meanPresence E (member r) ω (column r j))

def remainderInstrument (member : R → A) (receiver : (r : R) → Fin (N (member r)))
    (column : (r : R) → C → Fin (N (member r))) (k : ℕ) (H : ℝ≥0) (ω : Ω) : Matrix R C ℝ :=
  fun r j ↦ nativeRemainder E k H ω (member r) (receiver r) (column r) j

def instrumentBill (member : R → A) (receiver : (r : R) → Fin (N (member r)))
    (column : (r : R) → C → Fin (N (member r))) (k : ℕ) (H : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sqrt (∑ r,nativeRemainderBill E k H ω (member r) (receiver r) (column r)^2)

theorem remainderInstrument_bound
    (member : R → A) (receiver : (r : R) → Fin (N (member r)))
    (column : (r : R) → C → Fin (N (member r))) (k : ℕ) {H : ℝ≥0} (hH : 0 < H) (ω : Ω)
    (h : ∀ r,MeanRowHold E H ω (member r) (receiver r) (column r)) :
    matrixNorm (remainderInstrument E member receiver column k H ω) ≤
      instrumentBill E member receiver column k H ω := by
  apply matrixNorm_rows_le
  intro r
  exact nativeRemainder_bound E k hH ω (member r) (receiver r) (column r) (h r)

theorem finite_instrument_mean
    (lower : ∀ a i j,(E.normal.range a).lower (.inl (i,j))=none)
    (upper : ∀ a i j,(E.normal.range a).upper (.inl (i,j))=none)
    (member : R → A) (receiver : (r : R) → Fin (N (member r)))
    (column : (r : R) → C → Fin (N (member r))) :
    ∀ᵐ ω ∂μ,∀ H : ℝ≥0,0 < H → ∃ k : ℕ,H ≤ (E.equations.window k).time ω ∧
      ∀ _h : ∀ r,MeanRowHold E H ω (member r) (receiver r) (column r),
      meanInstrument E member receiver column H ω=
        principalInstrument E member receiver column H ω+
          remainderInstrument E member receiver column k H ω ∧
      matrixNorm (remainderInstrument E member receiver column k H ω) ≤
        instrumentBill E member receiver column k H ω := by
  filter_upwards [native_mean_identity (C:=C) E lower upper] with ω he H hH
  obtain ⟨k,hk,hh⟩ := he H hH
  refine ⟨k,hk,fun h ↦ ⟨?_,remainderInstrument_bound E member receiver column k hH ω h⟩⟩
  funext r j
  exact hh (member r) (receiver r) (column r) (h r) j

end
end MindFormal.A641Awareness
