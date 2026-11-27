import MindFormal.Run.A695LogicPaper.UnitEquations

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Units
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ b, Fintype (V b)] [∀ b, Fintype (Λ b)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- The fixed native domain has an activity zero floor, signed unbounded
learned coordinates and no upper boundary. -/
structure NativeFloor {r : ObservedContinuation μ ℱ A N n V Λ J}
    (P : r.NormalPush) : Prop where
  activity : ∀ b i, (P.range b).lower (.inr (.inl i)) = some 0
  upper : ∀ b i, (P.range b).upper i = none
  links : ∀ b i j, (P.range b).lower (.inl (i, j)) = none
  values : ∀ b i k t, (P.range b).lower (.inr (.inr (.inl (i, k, t)))) = none

variable (r : ObservedContinuation μ ℱ A N n V Λ J)
  (P : r.NormalPush) (floor : NativeFloor P)

omit [IsProbabilityMeasure μ] in
include floor in
theorem prefix_lower_factor (a : ℝ) (b : A)
    (i : CoordinateIndex (Fin (N b)) (n b) (V b) (Λ b))
    {z : ℝ} (hz : (P.range b).lower i = some z) :
    UnitTransport.factor a i = 1 := by
  rcases i with ⟨i, j⟩ | i | ⟨i, k, t⟩ | ⟨i, l⟩
  · rw [floor.links] at hz
    contradiction
  · rfl
  · rw [floor.values] at hz
    contradiction
  · rfl

omit [IsProbabilityMeasure μ] in
include floor in
theorem prefix_range_state (a : ℝ) (b : A) (s : MindState (Fin (N b)) (n b) (V b) (Λ b))
    (hs : (P.range b).Contains s) :
    (P.range b).Contains (UnitTransport.state a s) := by
  intro i
  constructor
  · intro z hz
    change z ≤ UnitTransport.factor a i*s i
    rw [prefix_lower_factor r P floor a b i hz, one_mul]
    exact (hs i).1 z hz
  · intro z hz
    rw [floor.upper] at hz
    contradiction

def prefixNormal (a : ℝ) (ha : 0 < a) : (observed r a ha).NormalPush where
  range := P.range
  lower b t ω := UnitTransport.state a (P.lower b t ω)
  upper b t ω := UnitTransport.state a (P.upper b t ω)
  lower_adapted b t := (UnitTransport.stateLinear a).continuous.comp_stronglyMeasurable
    (P.lower_adapted b t)
  upper_adapted b t := (UnitTransport.stateLinear a).continuous.comp_stronglyMeasurable
    (P.upper_adapted b t)
  lower_continuous b ω := (UnitTransport.stateLinear a).continuous.comp
    (P.lower_continuous b ω)
  upper_continuous b ω := (UnitTransport.stateLinear a).continuous.comp
    (P.upper_continuous b ω)
  lower_monotone := by
    filter_upwards [P.lower_monotone] with ω hm b i s t hst
    have hp : 0 ≤ UnitTransport.factor a i := by
      rcases i with ij | i | iba | il <;> simp [UnitTransport.factor, ha.le]
    exact mul_le_mul_of_nonneg_left (hm b i hst) hp
  upper_monotone := by
    filter_upwards [P.upper_monotone] with ω hm b i s t hst
    have hp : 0 ≤ UnitTransport.factor a i := by
      rcases i with ij | i | iba | il <;> simp [UnitTransport.factor, ha.le]
    exact mul_le_mul_of_nonneg_left (hm b i hst) hp
  zero := by
    filter_upwards [P.zero] with ω hz b
    constructor
    · rw [(hz b).1]
      exact (UnitTransport.stateLinear a).map_zero
    · rw [(hz b).2]
      exact (UnitTransport.stateLinear a).map_zero
  net := by
    filter_upwards [P.net] with ω hn b t
    exact congrArg (UnitTransport.state a) (hn b t) |>.trans
      ((UnitTransport.stateLinear a).map_sub _ _)
  physical_range := by
    filter_upwards [P.physical_range] with ω hr b t
    exact prefix_range_state r P floor a b _ (hr b t)
  lower_absent := by
    filter_upwards [P.lower_absent] with ω hl b i hi t
    change UnitTransport.factor a i*P.lower b t ω i = 0
    rw [hl b i hi t, mul_zero]
  upper_absent := by
    filter_upwards [P.upper_absent] with ω hu b i hi t
    change UnitTransport.factor a i*P.upper b t ω i = 0
    rw [hu b i hi t, mul_zero]
  lower_support := by
    filter_upwards [P.lower_support] with ω hl b i z hz s t hst hg
    have hf := prefix_lower_factor r P floor a b i hz
    have hbound (v : ℝ≥0) (hv : v ∈ Icc s t) : z < r.path b v ω i := by
      have hh := hg v hv
      change z < UnitTransport.factor a i*r.path b v ω i at hh
      simpa only [hf, one_mul] using hh
    exact congrArg (fun x : ℝ ↦ UnitTransport.factor a i*x)
      (hl b i z hz s t hst hbound)
  upper_support := by
    filter_upwards [] with ω b i z hz
    rw [floor.upper] at hz
    contradiction
  trace_zero := by
    filter_upwards [P.trace_zero] with ω hz b t i l
    change 1*r.push b t ω (.inr (.inr (.inr (i, l)))) = 0
    rw [hz b t i l, mul_zero]

omit [IsProbabilityMeasure μ] in
theorem prefix_floor (a : ℝ) (ha : 0 < a) :
    NativeFloor (prefixNormal r P floor a ha) :=
  ⟨floor.activity, floor.upper, floor.links, floor.values⟩

end
end MindFormal.A695LogicPaper.Units
