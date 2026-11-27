import MindFormal.Run.A695LogicPaper.UnitComplete
import MindFormal.Tools.GroupsWorld.RowCovarianceAlgebra

set_option linter.style.header false

namespace MindFormal.A695LogicPaper.Units
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld UnitTransport
open scoped NNReal

section Coefficients
variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ] [Fintype J]

omit [Fintype V] [Fintype Λ] [Fintype J] in
theorem original_loading (I : EquationInstance N n V Λ J) (a : ℝ) (ha : 0 < a)
    (s : MindState (Fin N) n V Λ) (u q : Fin N → ℝ)
    (i : CoordinateIndex (Fin N) n V Λ) (j : J) :
    (rescale I a ha).amplitude (state a s, u, q) i j = factor a i*I.amplitude (s, u, q) i j := by
  change factor a i*I.amplitude (state a⁻¹ (state a s), u, q) i j = _
  rw [state_inv ha.ne']

omit [Fintype V] [Fintype Λ] in
/-- Every cross covariance is transported by both coordinate factors,
with the original common Brownian columns retained in the sum. -/
theorem full_covariance (I : EquationInstance N n V Λ J) (a : ℝ) (ha : 0 < a)
    (s : MindState (Fin N) n V Λ) (u q : Fin N → ℝ)
    (i j : CoordinateIndex (Fin N) n V Λ) :
    ∑ k, (rescale I a ha).amplitude (state a s, u, q) i k *
      (rescale I a ha).amplitude (state a s, u, q) j k =
        factor a i*factor a j*∑ k, I.amplitude (s, u, q) i k*I.amplitude (s, u, q) j k := by
  simp_rw [original_loading]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

end Coefficients

/-- Each nonzero hidden coordinate changes its numerical reading at a
nonunit scale, while the physical activity and trace coordinates agree. -/
theorem hidden_readings {N n : ℕ} {V Λ : Type*} (a : ℝ) (hunit : a ≠ 1)
    (s : MindState (Fin N) n V Λ) :
    (∀ i j, mindRelation s i j ≠ 0 → mindRelation (state a s) i j ≠ mindRelation s i j) ∧
    (∀ i b t, mindValue s i b t ≠ 0 → mindValue (state a s) i b t ≠ mindValue s i b t) := by
  have scaled (c : ℝ) (hc : c ≠ 1) (z : ℝ) (hz : z ≠ 0) : c*z ≠ z := by
    intro he
    have hh : (c-1)*z = 0 := by nlinarith
    exact hc (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hz))
  have hinv : a⁻¹ ≠ 1 := by
    intro he
    apply hunit
    calc
      a = (a⁻¹)⁻¹ := (inv_inv a).symm
      _ = 1 := by rw [he, inv_one]
  exact ⟨fun i j hz ↦ scaled a hunit _ hz, fun i b t hz ↦ scaled a⁻¹ hinv _ hz⟩

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ b, Fintype (V b)] [∀ b, Fintype (Λ b)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The cross-variation path of any two stopped innovations has both
factors, including across members. This is an original-row identity. -/
theorem stopped_covariance
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E) (a : ℝ) (ha : 0 < a)
    (k : ℕ) (b c : A)
    (i : CoordinateIndex (Fin (N b)) (n b) (V b) (Λ b))
    (j : CoordinateIndex (Fin (N c)) (n c) (V c) (Λ c)) :
    ∀ᵐ ω ∂μ, ∀ t,
      rowCovPath (((complete E floor a ha).equations.window k).rows b i)
        (((complete E floor a ha).equations.window k).rows c j) t ω =
      factor a i*factor a j*
        rowCovPath ((E.equations.window k).rows b i) ((E.equations.window k).rows c j) t ω := by
  have hl := rowCovPath_smul_left (factor a i) ((E.equations.window k).rows b i)
    (factor a j • (E.equations.window k).rows c j)
  have hr := rowCovPath_smul_right (factor a j) ((E.equations.window k).rows b i)
    ((E.equations.window k).rows c j)
  filter_upwards [hl, hr] with ω hl hr t
  change rowCovPath (factor a i • _) (factor a j • _) t ω = _
  rw [hl t, hr t, mul_assoc]

omit [Fintype J] in
/-- Any complete native experiment on the declared zero-floor domain,
including a verified projection of a complete underlying realization,
has the transported experiment on the same original probability space.
No bound on signed W or v and no additional world solver is supplied. -/
theorem native_conjugacy [Finite J]
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E) (a : ℝ) (ha : 0 < a) :
    ∃ E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB,
      A674GeneralNoise.FloorOnly E' ∧
      (∀ b, E'.observed.member b = rescale (E.observed.member b) a ha) ∧
      E'.receipts.emit = E.receipts.emit ∧
      E'.observed.release = E.observed.release ∧
      E'.observed.pulseRemaining = E.observed.pulseRemaining ∧
      (∀ b t ω, E'.observed.path b t ω = state a (E.observed.path b t ω)) ∧
      (∀ k ω, (E'.equations.window k).time ω = (E.equations.window k).time ω) ∧
      (∀ k b i, (E'.equations.window k).rows b i = factor a i • (E.equations.window k).rows b i) ∧
      (∀ H ω b, E'.observed.records H ω b = E.observed.records H ω b) ∧
      (∀ t ω, E'.observed.input t ω = E.observed.input t ω ∧
        E'.observed.rawMode t ω = E.observed.rawMode t ω) ∧
      (∀ b t ω, mindActivity (E'.observed.path b t ω) = mindActivity (E.observed.path b t ω) ∧
        mindTrace (E'.observed.path b t ω) = mindTrace (E.observed.path b t ω)) := by
  let : Fintype J := Fintype.ofFinite J
  refine ⟨complete E floor a ha, complete_floor E floor a ha, fun _ ↦ rfl,
    rfl, rfl, rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun H ω b ↦ records E.observed a ha H ω b, fun t ω ↦ ⟨rfl, mode _ a ha t ω⟩, ?_⟩
  intro b t ω
  exact ⟨funext (activity_state a _), funext (trace_state a _)⟩

end
end MindFormal.A695LogicPaper.Units
