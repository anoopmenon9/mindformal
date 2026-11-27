import MindFormal.Run.A699Shared.NormActivity
import MindFormal.Tools.A699Shared.DelayFloor
import MindFormal.Tools.A699Shared.RetentionFloor
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open GivenCompleteHistory
open scoped NNReal ENNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

omit [Fintype A] [Finite J] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] in
/-- The zero-start, zero-target passage read on one original source.
The proved Brownian path law makes its value independent of the selected
source, its realization, and the native loading direction. -/
def sourcePassageFloor (hB : BrownianFiltration μ ℱ B) (j : J)
    (ν : ℝ≥0) (χ : ℝ) (H : ℝ≥0) (α : ℝ) : ℝ :=
  zeroTargetPassage (μ := μ) ν χ (zeroBrownian_continuous (hB.brownian j)) H α

def nativePassageRead
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (H d : ℝ≥0) (α : ℝ) : ℝ :=
  μ.real {ω | ∃ s : ℝ≥0, s ≤ H ∧ α ≤ activity E.observed a (d + s) ω i}

/-- G16 native constant-norm passage floor. Takes the complete native
experiment, its actual positive constant sought-coordinate norm, positive
awareness and probe duration, and the ordinary zero-only activity floor.
Provides the actual zero-target reflected passage probability as a common
strictly positive lower bound at every delay. Initial activities may be
arbitrary random physical values, and the full target is derived nonnegative
from I. All moving II/III/D4 writers, input, pool and IV/V clocks stay in E.
Sol instantiates the sought coordinate and primitive norm identity. The
original source j only evaluates the universal comparison law; it is not
substituted for the native innovation. -/
theorem native_delay_floor
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (j : J) {χ : ℝ} (hχ : 0 < χ)
    (hn : ∀ᵐ ω ∂μ, ∀ t, (∑' k, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) k) ^ 2) = χ ^ 2)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    {H : ℝ≥0} (hH : 0 < H) {α : ℝ} (hα : 0 < α) :
    let ν : ℝ≥0 := ⟨(E.observed.member a).activity.ν, (E.observed.member a).activity.ν_pos.le⟩
    0 < sourcePassageFloor hB j ν χ H α ∧
      (∀ d, sourcePassageFloor hB j ν χ H α ≤ nativePassageRead E a i H d α) ∧
      ¬ Tendsto (fun d ↦ nativePassageRead E a i H d α) atTop (𝓝 0) := by
  dsimp only
  let ν : ℝ≥0 := ⟨(E.observed.member a).activity.ν, (E.observed.member a).activity.ν_pos.le⟩
  obtain ⟨W, hW, hm, hc, _, hx⟩ := exists_native_norm_activity E a i hχ hn hlo hup
  have h := delay_uniform_passage_floor hW hm hc
    (show 0 < ν from (E.observed.member a).activity.ν_pos) hχ hH hα
    (fun t ω ↦ activity E.observed a t ω i) (fun t ω ↦ target E.observed a t ω i)
    (fun ω ↦ activity_continuous E.observed a ω i) hx
    (.of_forall fun ω t ↦ (assembledTarget_bounds (E.observed.member a).drift
      (E.observed.input t ω a) (E.observed.rawMode t ω a) (E.observed.path a t ω) i).1)
  have he := zeroTargetPassage_eq hW (zeroBrownian_law (hB.brownian j)) hm
    (zeroBrownian_measurable (hB.brownian j)) hc (zeroBrownian_continuous (hB.brownian j))
    ν χ H α
  simpa only [he, sourcePassageFloor, nativePassageRead] using h

/-- Uniformity also holds across distinct complete delay/probe arms on
the same original Brownian ground. Their preparations, entering states,
world inputs and subsequent writers may differ. Only the printed scalar
rate, norm, awareness and duration are common. This exposes the uniform
floor for the actual protocol family rather than treating every probe as
the same unaltered future path. It also excludes exact positive decaying
exponentials and all finite positive mixtures with no zero-rate atom. -/
theorem native_family_floor
    (E : ℝ≥0 → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (j : J) (ν : ℝ≥0) {χ : ℝ} (hχ : 0 < χ)
    (hrate : ∀ d, ((E d).observed.member a).activity.ν = ν)
    (hn : ∀ d, ∀ᵐ ω ∂μ, ∀ t, (∑' k, (((E d).observed.member a).amplitude
      ((E d).observed.path a t ω, (E d).observed.input t ω a, (E d).observed.rawMode t ω a)
        (.inr (.inl i)) k) ^ 2) = χ ^ 2)
    (hlo : ∀ d, ((E d).normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : ∀ d, ((E d).normal.range a).upper (.inr (.inl i)) = none)
    {H : ℝ≥0} (hH : 0 < H) {α : ℝ} (hα : 0 < α) :
    0 < sourcePassageFloor hB j ν χ H α ∧
    (∀ d, sourcePassageFloor hB j ν χ H α ≤ nativePassageRead (E d) a i H d α) ∧
    (¬ Tendsto (fun d ↦ nativePassageRead (E d) a i H d α) atTop (𝓝 0)) ∧
    (∀ c lam : ℝ, 0 < lam → ¬ ∀ d : ℝ≥0,
      nativePassageRead (E d) a i H d α = c * Real.exp (-(lam * d))) ∧
    (∀ ρ : Measure ℝ≥0, IsFiniteMeasure ρ → ρ {0} = 0 → ¬ ∀ d : ℝ≥0,
      nativePassageRead (E d) a i H d α = ∫ r : ℝ≥0, Real.exp (-((d : ℝ) * r)) ∂ρ) := by
  have h (d : ℝ≥0) := native_delay_floor (E d) a i j hχ (hn d) (hlo d) (hup d) hH hα
  have he (d : ℝ≥0) : (⟨((E d).observed.member a).activity.ν,
      ((E d).observed.member a).activity.ν_pos.le⟩ : ℝ≥0) = ν := Subtype.ext (hrate d)
  simp only [he] at h
  have hp := (h 0).1
  have hb (d : ℝ≥0) := (h d).2.1 d
  exact ⟨hp, hb, positive_floor_exclusions _ hp hb⟩

end
end MindFormal.A699Shared
