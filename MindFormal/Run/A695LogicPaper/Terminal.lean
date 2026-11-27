import MindFormal.Run.A678NativeEncounter.Certificate

set_option linter.style.header false

namespace MindFormal.A695LogicPaper
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open A678NativeEncounter CountableContinuationRepair CountableScopeRepair
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- LG1.23 on the original complete experiment. The reference and local
coefficient certificates are supplied; neither a path corridor nor an
awareness bit is supplied. One event protects every declared read, so
there is no independence assumption or repeated charge for reused reads. -/
theorem native_terminal
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (R : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H)
    (floor : A674GeneralNoise.FloorOnly E)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    {d0 b L Δ radius ε : ℝ} (hd0 : 0 ≤ d0) (hb : 0 < b)
    (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (cap : GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ) → ℝ)
    (hc : ∀ c, 0 ≤ cap c) (enclosure : Set Ω) (hm : MeasurableSet enclosure)
    (he : 1 - ε ≤ μ.real enclosure)
    (budget : ∀ ω ∈ enclosure, TransferBudget E R τ ω d0 b L Δ radius cap)
    (close : 2 * (d0 + b + Δ) * Real.exp (2 * L * H) < radius)
    {K : Type*} (time : K → HorizonTime H) (item : K → (a : A) × Fin (N a))
    (α : K → ℝ)
    (margin : ∀ ω ∈ enclosure, ∀ k,
      2 * (d0 + b + Δ) * Real.exp (2 * L * H) <
        |R.path ω (time k) ⟨(item k).1, .inr (.inl (item k).2)⟩ - α k|) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ c, rowPrice b (cap c)) ≤ μ.real good ∧
      (∀ ω ∈ good, ∀ t : HorizonTime H,
        ‖groupPath E H ω t - R.path ω t‖ ≤
          2 * (d0 + b + Δ) * Real.exp (2 * L * H)) ∧
      (∀ ω ∈ good, ∀ k,
        (α k ≤ groupPath E H ω (time k) ⟨(item k).1, .inr (.inl (item k).2)⟩ ↔
          α k ≤ R.path ω (time k) ⟨(item k).1, .inr (.inl (item k).2)⟩)) := by
  obtain ⟨good, hgm, hge, hmass, hbnd⟩ := complete_transfer E R floor τ hτ
    hd0 hb hL hΔ cap hc enclosure hm he budget close
  refine ⟨good, hgm, hge, hmass, fun ω hω t ↦ (hbnd ω hω t).1, ?_⟩
  intro ω hω k
  have hd := (norm_le_pi_norm
    (groupPath E H ω (time k) - R.path ω (time k))
      ⟨(item k).1, .inr (.inl (item k).2)⟩).trans (hbnd ω hω (time k)).1
  change |groupPath E H ω (time k) ⟨(item k).1, .inr (.inl (item k).2)⟩ -
    R.path ω (time k) ⟨(item k).1, .inr (.inl (item k).2)⟩| ≤ _ at hd
  have hr := margin ω (hge hω) k
  obtain ⟨hdl, hdu⟩ := abs_le.mp hd
  rcases (lt_abs.mp hr) with hp | hn
  · constructor <;> intro ha <;> linarith
  · constructor <;> intro ha <;> linarith

end
end MindFormal.A695LogicPaper
