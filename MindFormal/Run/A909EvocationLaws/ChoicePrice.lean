import MindFormal.Run.A909EvocationLaws.ChoiceCertificate
set_option linter.style.header false
set_option linter.style.longLine false

/-! The conditional innovation price of one coordinate over the window of
the `k`-th choice, on every unresolved history, at any start time. The row
cap is paid inside the state box, before its exit. -/

namespace MindFormal.A909EvocationLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration Filter
open CountableContinuationRepair A897NativeProbability A881NativeLaw CountableScopeRepair
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB} {a : A}
  {answer : Ω → ℕ → Fin (N a)} {k : ℕ}

/-- One coordinate's innovation over the window of the `k`-th choice,
stopped at the box exit. -/
def windowInnovation (Z : ChoiceCertificate E a answer k)
    (c : Coord (N := N) (n := n) (V := V) (Λ := Λ) a) (t : ℝ≥0) (ω : Ω) : ℝ :=
  stoppedProcess (stoppedProcess (CompleteProjection.innovation E a (coordinateWeight c))
      (boxExit E a k Z.ρ)) (fun ω ↦ trialStart E.observed a k ω + Z.h) t ω -
    stoppedProcess (stoppedProcess (CompleteProjection.innovation E a (coordinateWeight c))
      (boxExit E a k Z.ρ)) (trialStart E.observed a k) t ω

/-- The excursion event of one coordinate over the window. -/
def excursion (Z : ChoiceCertificate E a answer k)
    (c : Coord (N := N) (n := n) (V := V) (Λ := Λ) a) : Set Ω :=
  {ω | ∃ t : ℝ≥0, Z.budget c ≤ |windowInnovation Z c t ω|}

omit mΩ in
theorem stopped_at_coe {f : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} {τ₀ : ℝ≥0}
    (h : τ ω = (τ₀ : WithTop ℝ≥0)) (t : ℝ≥0) :
    stoppedProcess f τ t ω = f (min t τ₀) ω := by
  unfold stoppedProcess
  rw [h, ← WithTop.coe_min]
  rfl

omit mΩ in
theorem stopped_at_add {f : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} {τ₀ : ℝ≥0}
    (h : τ ω = (τ₀ : WithTop ℝ≥0)) (d t : ℝ≥0) :
    stoppedProcess f (fun ω ↦ τ ω + d) t ω = f (min t (τ₀ + d)) ω := by
  unfold stoppedProcess
  change f (min (t : WithTop ℝ≥0) (τ ω + d)).untopA ω = _
  rw [h, ← WithTop.coe_add, ← WithTop.coe_min]
  rfl

/-- The window innovation is frozen after the end of the window. -/
theorem windowInnovation_freeze (Z : ChoiceCertificate E a answer k) (c) {ω : Ω}
    (hact : trialStart E.observed a k ω < ⊤) (t : ℝ≥0) :
    windowInnovation Z c t ω = windowInnovation Z c (min t (startAt E a k ω + Z.h)) ω := by
  have h0 := trialStart_eq E a hact
  unfold windowInnovation
  rw [stopped_at_add h0, stopped_at_add h0, stopped_at_coe h0, stopped_at_coe h0]
  simp only [min_assoc, min_self,
    min_eq_right (le_self_add : startAt E a k ω ≤ startAt E a k ω + Z.h)]

/-- The conditional price of one coordinate on every history of the
`k`-th choice, including the window's row cap inside the state box. -/
theorem excursion_price (Z : ChoiceCertificate E a answer k)
    (c : Coord (N := N) (n := n) (V := V) (Λ := Λ) a) {S : Set Ω}
    (hS : MeasurableSet[trialFiltration E.observed a k] S)
    (hact : S ⊆ {ω | trialStart E.observed a k ω < ⊤}) :
    μ.real (S ∩ Z.enclosure ∩ excursion Z c) ≤
      2 * Real.exp (-(Z.budget c) ^ 2 / (2 * (Z.rowBound c ^ 2 * Z.h))) * μ.real S := by
  set τ := trialStart E.observed a k with hτdef
  have hτ : IsStoppingTime ℱ τ := trialStart_stopping E.observed a k
  have hσ := boxExit_stopping E a k Z.ρ
  set price := 2 * Real.exp (-(Z.budget c) ^ 2 / (2 * (Z.rowBound c ^ 2 * Z.h)))
  have hprice : 0 ≤ price := by positivity
  have hV : 0 < Z.rowBound c ^ 2 * Z.h :=
    mul_pos (pow_pos (Z.rowBound_pos c) 2) (by exact_mod_cast Z.h_pos)
  let T : ℕ → Set Ω := fun m ↦ S ∩ {ω | τ ω ≤ (m : WithTop ℝ≥0)} ∩ Z.enclosure ∩ excursion Z c
  have hTm : Monotone T := by
    intro m l hml ω hω
    refine ⟨⟨⟨hω.1.1.1, ?_⟩, hω.1.2⟩, hω.2⟩
    exact le_trans (α := WithTop ℝ≥0) hω.1.1.2 (by exact_mod_cast hml)
  have hpiece (m : ℕ) : μ.real (T m) ≤ price * μ.real S := by
    have hSm : MeasurableSet[hτ.measurableSpace] (S ∩ {ω | τ ω ≤ (m : WithTop ℝ≥0)}) :=
      hS.inter (hτ.measurableSet_le' (m : ℝ≥0))
    let Hn : ℝ≥0 := ⌈((m : ℝ≥0) + Z.h : ℝ≥0)⌉₊
    have hle := native_projection_duration E a (coordinateWeight c) Hn hτ hσ Z.h hSm
      (Z.budget_pos c) hV
    refine le_trans (measureReal_mono ?_) (hle.trans ?_)
    · rintro ω ⟨⟨⟨hS', hm⟩, he⟩, hx⟩
      have hact' : τ ω < ⊤ := hact hS'
      have hτ0 : τ ω = (startAt E a k ω : WithTop ℝ≥0) := trialStart_eq E a hact'
      obtain ⟨t, ht⟩ := hx
      refine ⟨⟨hS', hm⟩, ⟨min t (startAt E a k ω + Z.h), ?_, ?_⟩, ?_⟩
      · have hm' : startAt E a k ω ≤ (m : ℝ≥0) := by
          have hm2 : τ ω ≤ (m : WithTop ℝ≥0) := hm
          rw [hτ0] at hm2; exact_mod_cast hm2
        refine (min_le_right _ _).trans ?_
        exact (add_le_add hm' le_rfl).trans (Nat.le_ceil _)
      · rw [windowInnovation_freeze Z c hact'] at ht
        exact ht
      · refine Filter.Eventually.of_forall fun s hs ↦ ?_
        obtain ⟨hs1, hs2, hs3⟩ := hs
        rw [hτ0] at hs1 hs2
        have hs1' : startAt E a k ω < s := by exact_mod_cast hs1
        have hs2' : s ≤ startAt E a k ω + Z.h := by exact_mod_cast hs2
        have hs0 : 0 < s := lt_of_le_of_lt zero_le hs1'
        have hbox := norm_le_of_le_exitTime (carriedIncrement_continuous E a k ω) hs0 hs3
        rw [carriedIncrement_after E a hact' hs1'.le] at hbox
        have hr := Z.row ω he s hs1' hs2' hbox c
        simpa only [coordinate_loading] using hr
    · exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) hprice
  have hunion : S ∩ Z.enclosure ∩ excursion Z c ⊆ ⋃ m, T m := by
    rintro ω ⟨⟨hS', he⟩, hx⟩
    refine mem_iUnion.mpr ⟨⌈(startAt E a k ω : ℝ)⌉₊, ⟨⟨hS', ?_⟩, he⟩, hx⟩
    change τ ω ≤ _
    rw [show τ ω = _ from trialStart_eq E a (hact hS')]
    refine WithTop.coe_le_coe.mpr ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
    exact Nat.le_ceil _
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hTm
  have hbound : μ (⋃ m, T m) ≤ ENNReal.ofReal (price * μ.real S) := by
    refine le_of_tendsto' hlim fun m ↦ ?_
    change μ (T m) ≤ _
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (T m))]
    exact ENNReal.ofReal_le_ofReal (hpiece m)
  have hfin := (measure_mono hunion).trans hbound
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfin

end
end MindFormal.A909EvocationLaws
