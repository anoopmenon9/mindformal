import MindFormal.Run.A674GeneralNoise.Contract
import MindFormal.Run.CountableScopeRepair.CompleteEstimates
import MindFormal.Tools.GroupsWorld.RowCutMaximal

set_option linter.style.header false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration GroupsWorld
open CountableScopeRepair CountableScopeRepair.OriginalWindows
open scoped NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Finite J] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Subtract original rows after stopping both at their common window.
The Brownian sources are shared before squaring, so cross terms remain. -/
def differenceWindow {H : ℝ≥0} {X Y : ℝ≥0 → Ω → ℝ}
    {f g : ℝ≥0 × Ω → J → ℝ} (v : Window hB H X f) (w : Window hB H Y g) :
    Window hB H (fun t ω ↦ X t ω - Y t ω) (fun z j ↦ f z j - g z j) where
  time ω := min (v.time ω) (w.time ω)
  time_le ω := (min_le_left _ _).trans (v.time_le ω)
  stopping := by simpa only [WithTop.coe_min] using v.stopping.min w.stopping
  row := (v.stop (fun ω ↦ w.time ω) w.stopping).row -
    (w.stop (fun ω ↦ v.time ω) v.stopping).row
  row_native := by
    let vc := v.stop (fun ω ↦ w.time ω) w.stopping
    let wc := w.stop (fun ω ↦ v.time ω) v.stopping
    filter_upwards [vc.row_native, wc.row_native,
      ae_time_of_pred (ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (vc.row j) (wc.row j))]
      with ω hv hw hs
    filter_upwards [hv, hw, hs] with t hv hw hs j
    change (vc.row j - wc.row j) (t, ω) = _
    rw [hs j]
    change vc.row j (t, ω) - wc.row j (t, ω) = _
    rw [hv j, hw j]
    change (if t ≤ v.time ω then _ else 0) -
      (if t ≤ w.time ω then _ else 0) = _
    have hv' : (t, ω) ∈ stopSet (fun ω ↦ (v.time ω : WithTop ℝ≥0)) ↔
        t ≤ v.time ω := WithTop.coe_le_coe
    have hw' : (t, ω) ∈ stopSet (fun ω ↦ (w.time ω : WithTop ℝ≥0)) ↔
        t ≤ w.time ω := WithTop.coe_le_coe
    by_cases ht : t ≤ v.time ω
    · by_cases hu : t ≤ w.time ω
      · rw [ite_eq_left ht, ite_eq_left hu, indicator_of_mem (hw'.mpr hu),
          indicator_of_mem (hv'.mpr ht), ite_eq_left (le_min ht hu)]
      · rw [ite_eq_left ht, ite_eq_right hu, indicator_of_notMem (hw'.not.mpr hu),
          ite_eq_right (fun h ↦ hu (h.trans (min_le_right _ _)))]
        simp
    · by_cases hu : t ≤ w.time ω
      · rw [ite_eq_right ht, ite_eq_left hu, indicator_of_notMem (hv'.not.mpr ht),
          ite_eq_right (fun h ↦ ht (h.trans (min_le_left _ _)))]
        simp
      · rw [ite_eq_right ht, ite_eq_right hu, ite_eq_right (fun h ↦ ht (h.trans (min_le_left _ _)))]
        simp
  path_native := by
    let vc := v.stop (fun ω ↦ w.time ω) w.stopping
    let wc := w.stop (fun ω ↦ v.time ω) v.stopping
    filter_upwards [vc.path_native, wc.path_native, rowCont_sub hB H vc.row wc.row]
      with ω hv hw hs t ht
    rw [← hs t, hv t ht, hw t ht]
    have hstop (q : ℝ≥0) (s : ℝ≥0) : stopTime (q : WithTop ℝ≥0) s = min s q := by
      apply WithTop.coe_injective
      simp only [coe_stopTime, WithTop.coe_min]
    change X (stopTime (w.time ω : WithTop ℝ≥0) (min t (v.time ω))) ω -
      Y (stopTime (v.time ω : WithTop ℝ≥0) (min t (w.time ω))) ω = _
    simp only [hstop, min_assoc, min_left_comm, min_comm]

variable {A : Type*} [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  (E F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def differenceInnovation (a b : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (d : CoordinateIndex (Fin (N b)) (n b) (V b) (Λ b) → ℝ)
    (t : ℝ≥0) (ω : Ω) :=
  CompleteProjection.innovation E a c t ω - CompleteProjection.innovation F b d t ω

def differenceLoading (a b : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (d : CoordinateIndex (Fin (N b)) (n b) (V b) (Λ b) → ℝ) (z : ℝ≥0 × Ω) (j : J) :=
  CompleteProjection.loading E a c z j - CompleteProjection.loading F b d z j

def nativeDifferenceWindow (a b : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (d : CoordinateIndex (Fin (N b)) (n b) (V b) (Λ b) → ℝ)
    (H : ℝ≥0) (k : ℕ) :=
  differenceWindow (CompleteProjection.window E a c H (Nat.unpair k).1)
    (CompleteProjection.window F b d H (Nat.unpair k).2)

theorem nativeDifference_covers (a b : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (d : CoordinateIndex (Fin (N b)) (n b) (V b) (Λ b) → ℝ) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∃ k, (nativeDifferenceWindow E F a b c d H k).time ω = H := by
  filter_upwards [CompleteProjection.window_covers E a c H,
    CompleteProjection.window_covers F b d H] with ω hE hF
  obtain ⟨k, hk⟩ := hE
  obtain ⟨l, hl⟩ := hF
  refine ⟨Nat.pair k l, ?_⟩
  simp only [nativeDifferenceWindow, Nat.unpair_pair, differenceWindow, hk, hl, min_self]

def differenceBracket (a b : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (d : CoordinateIndex (Fin (N b)) (n b) (V b) (Λ b) → ℝ)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) :=
  bracket H (fun z j ↦ (stopSet τ).indicator (fun z ↦ differenceLoading E F a b c d z j) z)

theorem difference_tail (a b : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (d : CoordinateIndex (Fin (N b)) (n b) (V b) (Λ b) → ℝ)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    {allowance cap : ℝ} (hcap : 0 ≤ cap) (ha : 0 < allowance) :
    μ.real {ω | (∃ t ≤ H, allowance ≤
        |differenceInnovation E F a b c d (stopTime (τ ω) t) ω|) ∧
      differenceBracket E F a b c d H τ ω ≤ ENNReal.ofReal cap} ≤
      rowPrice allowance cap :=
  OriginalWindows.tail_le (fun k ↦ (nativeDifferenceWindow E F a b c d H k).stop τ hτ)
    (nativeDifference_covers E F a b c d H) hcap ha

theorem difference_quadratic_variation (a b : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (d : CoordinateIndex (Fin (N b)) (n b) (V b) (Λ b) → ℝ)
    (H : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ) :
    TendstoInMeasure μ (BrownianFiltration.quadraticSum
      (fun t ω ↦ differenceInnovation E F a b c d (stopTime (τ ω) t) ω) H)
      atTop (fun ω ↦ (differenceBracket E F a b c d H τ ω).toReal) :=
  OriginalWindows.quadraticSum_bracket
    (fun k ↦ (nativeDifferenceWindow E F a b c d H k).stop τ hτ)
    (nativeDifference_covers E F a b c d H)

end
end MindFormal.A678NativeEncounter
