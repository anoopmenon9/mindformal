import MindFormal.Run.CountableContinuationRepair.SharpNative
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableContinuationRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableScopeRepair
open scoped NNReal ENNReal BigOperators Topology

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The artificial exit monitors activity and both writers. D4's closed
trace bound is derived from the activity prefix and is not an exit face. -/
def sharpGauge (X ρW ρv : ℝ) (s0 s : MindState (Fin N) n T Λ) :
    MindState (Fin N) n T Λ := fun c ↦ match c with
  | .inl ij => (s (.inl ij) - s0 (.inl ij)) / ρW
  | .inr (.inl i) => s (.inr (.inl i)) / X
  | .inr (.inr (.inl iba)) => (s (.inr (.inr (.inl iba))) - s0 (.inr (.inr (.inl iba)))) / ρv
  | .inr (.inr (.inr _)) => 0

theorem sharpGauge_le {X ρW ρv : ℝ} (hX : 0 < X) (hW : 0 < ρW) (hv : 0 < ρv)
    (s0 s : MindState (Fin N) n T Λ) (hg : ‖sharpGauge X ρW ρv s0 s‖ ≤ 1) :
    (∀ i, mindActivity s i ≤ X) ∧
    (∀ i j, |mindRelation s i j - mindRelation s0 i j| ≤ ρW) ∧
    (∀ i b t, |mindValue s i b t - mindValue s0 i b t| ≤ ρv) := by
  have hc (c : CoordinateIndex (Fin N) n T Λ) : |sharpGauge X ρW ρv s0 s c| ≤ 1 :=
    (norm_le_pi_norm _ c).trans hg
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i b t ↦ ?_⟩
  · have hi := hc (.inr (.inl i))
    change |mindActivity s i / X| ≤ 1 at hi
    rw [abs_div, abs_of_pos hX] at hi
    exact (le_abs_self _).trans ((div_le_one hX).mp hi)
  · have hi := hc (.inl (i,j))
    change |(mindRelation s i j - mindRelation s0 i j) / ρW| ≤ 1 at hi
    rw [abs_div, abs_of_pos hW] at hi
    exact (div_le_one hW).mp hi
  · have hi := hc (.inr (.inr (.inl (i,b,t))))
    change |(mindValue s i b t - mindValue s0 i b t) / ρv| ≤ 1 at hi
    rw [abs_div, abs_of_pos hv] at hi
    exact (div_le_one hv).mp hi

theorem sharpGauge_lt {X ρW ρv : ℝ} (hX : 0 < X) (hW : 0 < ρW) (hv : 0 < ρv)
    (s0 s : MindState (Fin N) n T Λ) (hp : PhysicalMindState s)
    (hx : ∀ i, mindActivity s i < X)
    (hw : ∀ i j, |mindRelation s i j - mindRelation s0 i j| < ρW)
    (hvv : ∀ i b t, |mindValue s i b t - mindValue s0 i b t| < ρv) :
    ‖sharpGauge X ρW ρv s0 s‖ < 1 := by
  apply (pi_norm_lt_iff zero_lt_one).mpr
  intro c
  rcases c with ij | (i | (iba | il))
  · change |(s (.inl ij) - s0 (.inl ij)) / ρW| < 1
    rw [abs_div, abs_of_pos hW]
    exact (div_lt_one hW).mpr (hw ij.1 ij.2)
  · change |mindActivity s i / X| < 1
    rw [abs_div, abs_of_pos hX, abs_of_nonneg (hp.1 i)]
    exact (div_lt_one hX).mpr (hx i)
  · change |(s (.inr (.inr (.inl iba))) - s0 (.inr (.inr (.inl iba)))) / ρv| < 1
    rw [abs_div, abs_of_pos hv]
    exact (div_lt_one hv).mpr (hvv iba.1 iba.2.1 iba.2.2)
  · change |(0 : ℝ)| < 1
    norm_num

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {M k : A → ℕ} {V Ls : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Ls a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := M) (n := k) (V := V) (Λ := Ls) hB)

structure SharpControl (a : A) (H : ℝ≥0) where
  floor : OrdinaryFloor E a
  X : ℝ
  Xr : ℝ
  ρW : ℝ
  ρv : ℝ
  X_pos : 0 < X
  ρW_pos : 0 < ρW
  ρv_pos : 0 < ρv
  trace_box : X ≤ Xr
  KW : ℝ
  Kv : ℝ
  lam : ℝ
  bx : ℝ
  bW : ℝ
  bv : ℝ
  bx_nonneg : 0 ≤ bx
  bW_nonneg : 0 ≤ bW
  bv_nonneg : 0 ≤ bv
  KW_nonneg : 0 ≤ KW
  Kv_nonneg : 0 ≤ Kv
  lam_nonneg : 0 ≤ lam
  rate : ∀ l, (E.observed.member a).rate l ≤ lam
  allowance : Coord (N := M) (n := k) (V := V) (Λ := Ls) a → ℝ
  rowBound : Coord (N := M) (n := k) (V := V) (Λ := Ls) a → ℝ
  allowance_nonneg : ∀ c, 0 ≤ allowance c
  allowance_zero : ∀ c, allowance c = 0 → rowBound c = 0
  activity_allowance : ∀ i, allowance (.inr (.inl i)) ≤ bx
  relation_allowance : ∀ i j, allowance (.inl (i,j)) ≤ bW
  value_allowance : ∀ i b t, allowance (.inr (.inr (.inl (i,b,t)))) ≤ bv
  enclosure : Set Ω
  measurable : MeasurableSet enclosure
  ε : ℝ
  mass : 1 - ε ≤ μ.real enclosure
  inputs : Set (Fin (M a) → ℝ)
  input : ∀ ω ∈ enclosure, ∀ t ≤ H, E.observed.input t ω a ∈ inputs
  trace_start : ∀ ω ∈ enclosure, ∀ i l, mindTrace (E.observed.path a 0 ω) i l ≤ Xr
  relation_writer : ∀ ω ∈ enclosure, ∀ s,
    InCorridorBox (E.observed.path a 0 ω) X Xr ρW ρv s →
    ∀ u q : Fin (M a) → ℝ, 0 ≤ u → u ∈ inputs →
    (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift (E.observed.member a).drift u q s (.inl (i,j))| ≤ KW
  value_writer : ∀ ω ∈ enclosure, ∀ s,
    InCorridorBox (E.observed.path a 0 ω) X Xr ρW ρv s →
    ∀ u q : Fin (M a) → ℝ, 0 ≤ u → u ∈ inputs →
    (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b t,
      |assembledDrift (E.observed.member a).drift u q s (.inr (.inr (.inl (i,b,t))))| ≤ Kv
  row : ∀ ω ∈ enclosure, ∀ t ∈ Ioc 0 H,
    InCorridorBox (E.observed.path a 0 ω) X Xr ρW ρv (E.observed.path a t ω) → ∀ c,
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) c j‖ₑ ^ 2)
          ≤ ENNReal.ofReal (rowBound c ^ 2)
  relation_close : KW * H + bW < ρW
  value_close : Kv * H + bv < ρv
  activity_close : ∀ ω ∈ enclosure, ∀ i,
    max (mindActivity (E.observed.path a 0 ω) i) (1-(E.observed.member a).activity.g) + 2 * bx < X

variable {E}

def SharpControl.gauge {a : A} {H : ℝ≥0} (C : SharpControl E a H) (t : ℝ≥0) (ω : Ω) :=
  sharpGauge C.X C.ρW C.ρv (E.observed.path a 0 ω) (E.observed.path a t ω)

theorem SharpControl.gauge_continuous {a : A} {H : ℝ≥0} (C : SharpControl E a H) (ω : Ω) :
    Continuous fun t ↦ C.gauge t ω := by
  have hcoord (c) := (continuous_apply c).comp (E.observed.continuous a ω)
  apply continuous_pi
  intro c
  rcases c with ij | (i | (iba | il)) <;>
    dsimp only [SharpControl.gauge, sharpGauge] <;>
    fun_prop

theorem SharpControl.gauge_adapted {a : A} {H : ℝ≥0} (C : SharpControl E a H) :
    StronglyAdapted ℱ C.gauge := by
  intro t
  have ht := E.observed.adapted a t
  have h0 := (E.observed.adapted a 0).mono (ℱ.mono (show 0 ≤ t from bot_le))
  let : MeasurableSpace Ω := ℱ t
  apply Measurable.stronglyMeasurable
  apply measurable_pi_iff.mpr
  intro c
  rcases c with ij | (i | (iba | il))
  · exact (((measurable_pi_apply _).comp ht.measurable).sub
      ((measurable_pi_apply _).comp h0.measurable)).div_const _
  · exact ((measurable_pi_apply _).comp ht.measurable).div_const _
  · exact (((measurable_pi_apply _).comp ht.measurable).sub
      ((measurable_pi_apply _).comp h0.measurable)).div_const _
  · exact measurable_const

end
end MindFormal.CountableContinuationRepair
