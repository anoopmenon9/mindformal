import MindFormal.Run.A630TwoRaces.PathEstimate
import MindFormal.Run.A630TwoRaces.Prefix
import MindFormal.Run.A630TwoRaces.FirstTime
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- TR1.12--TR1.14's primitive finite-run data. The centered artificial
box, original bracket and complete II/III bounds are supplied through P;
the stream bound ends at the actual first action. No reference solution,
activity enclosure, native pulse or selected output is a field. -/
structure FiniteData (P : Prefix.Parameters E a H) where
  activity_radius : P.X = 1
  relation_radius : P.W = 1
  value_radius : P.v = 1
  initial : ∀ ω ∈ P.stream, E.observed.path a 0 ω = P.center
  physical : PhysicalMindState P.center
  initial_activity : ∀ i, mindActivity P.center i ≤ 1 - (E.observed.member a).activity.g
  initial_trace : ∀ i l, mindTrace P.center i l ≤ P.Xr
  release : ∀ ω c, E.observed.release a ω c = 0
  entering_pulse : ∀ ω i, E.observed.pulseRemaining a ω i = 0
  endTime : ∀ ω, P.endTime ω = firstQualification E.observed a false ω
  (KW Kv b lam du Du Dv LR Lψ : ℝ≥0)
  relation_bound : ∀ i j, P.FW i j ≤ KW
  value_bound : ∀ i b t, P.Fv i b t ≤ Kv
  allowance : ∀ c, P.allowance c ≤ b
  rate : ∀ l, (E.observed.member a).rate l ≤ lam
  referenceInput : ℝ → Fin (N a) → ℝ
  reference_measurable : Measurable referenceInput
  reference_nonneg : ∀ t, 0 ≤ referenceInput t
  reference_region : ∀ t ∈ Icc 0 (H : ℝ), referenceInput t ∈ P.inputs
  stream_distance : ∀ ω ∈ P.stream, ∀ t ≤ H,
    (t : WithTop ℝ≥0) ≤ P.endTime ω →
    ‖E.observed.input t ω a - referenceInput t‖ ≤ du
  drive : ∀ t ∈ Icc 0 (H : ℝ), ∀ u ∈ P.inputs, ∀ i,
    ∀ v : Fin (n a) → V a → ℝ,
    (∀ b z, |v b z - mindValue P.center i b z| ≤ 1) →
    |(E.observed.member a).drive (u i) 0 v -
      (E.observed.member a).drive (referenceInput t i) 0 (mindValue P.center i)| ≤
      Du * |u i - referenceInput t i| + Dv * ‖v - mindValue P.center i‖
  residue : ∀ i (r : Λ a → ℝ), (∀ l, 0 ≤ r l ∧ r l ≤ P.Xr) →
    |(E.observed.member a).residue r -
      (E.observed.member a).residue (mindTrace P.center i)| ≤
      LR * ‖r - mindTrace P.center i‖
  transform : ∀ s s' (u u' q q' : Fin (N a) → ℝ),
    InCorridorBox P.center P.X P.Xr P.W P.v s →
    InCorridorBox P.center P.X P.Xr P.W P.v s' →
    0 ≤ u → u ∈ P.inputs → 0 ≤ u' → u' ∈ P.inputs →
    (∀ i, q i ∈ ({0, 1} : Set ℝ)) → (∀ i, q' i ∈ ({0, 1} : Set ℝ)) → ∀ i,
    |(E.observed.member a).transform.ψ (corridorRaw (E.observed.member a).drift u q s i) -
      (E.observed.member a).transform.ψ (corridorRaw (E.observed.member a).drift u' q' s' i)| ≤
      Lψ * |corridorRaw (E.observed.member a).drift u q s i -
        corridorRaw (E.observed.member a).drift u' q' s' i|

namespace FiniteData
variable {P : Prefix.Parameters E a H} (C : FiniteData P)

def Ev : ℝ := C.Kv * (H : ℝ) + C.b
def EW : ℝ := C.KW * (H : ℝ) + C.b
def Er : ℝ := C.lam * P.Xr * (H : ℝ)
def LT : ℝ := (N a : ℝ) * C.Lψ / (E.observed.member a).activity.σ
def LW : ℝ := C.Lψ / (E.observed.member a).activity.σ *
  ∑ l, ∑ k, |mindRelation P.center l k|
def Q : ℝ := C.LT * (C.Du * C.du + C.Dv * C.Ev + C.LR * C.Er + (N a : ℝ) * C.EW)
def Ex (Pmax : ℝ) : ℝ :=
  (2 * C.b + C.Q + C.LW * (1 - Real.exp (-(E.observed.member a).activity.ν * H)) * Pmax) *
    Real.exp ((E.observed.member a).activity.ν * C.LW * H)

include C in
theorem held_box (x : Fin (N a) → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    InCorridorBox P.center P.X P.Xr P.W P.v (heldState P.center x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    change 0 ≤ x i ∧ x i ≤ P.X
    simpa only [C.activity_radius] using hx i
  · intro i l
    exact ⟨C.physical.2 i l, C.initial_trace i l⟩
  · intro i j
    change |mindRelation P.center i j - mindRelation P.center i j| ≤ P.W
    simp only [sub_self, abs_zero]
    exact P.W_pos.le
  · intro i b t
    change |mindValue P.center i b t - mindValue P.center i b t| ≤ P.v
    simp only [sub_self, abs_zero]
    exact P.v_pos.le

theorem reference_exists :
    ∃ x : C(ℝ, Fin (N a) → ℝ), x 0 = mindActivity P.center ∧
      (∀ t ∈ Icc 0 (H : ℝ), ∀ i,
        0 ≤ x t i ∧ x t i ≤ 1 - (E.observed.member a).activity.g) ∧
      (∀ i, IntervalIntegrable (fun t ↦ frozenTarget (E.observed.member a).drift P.center
        C.referenceInput t (x t) i) volume 0 (H : ℝ)) ∧
      ∀ t ∈ Icc 0 (H : ℝ), ∀ i,
        x t i = expConv (E.observed.member a).activity.ν (mindActivity P.center i)
          (fun s ↦ frozenTarget (E.observed.member a).drift P.center
            C.referenceInput s (x s) i) t := by
  apply frozen_reference_exists _ (E.admitted a).regular P.center C.physical
    C.initial_activity C.referenceInput C.reference_measurable C.reference_nonneg
    H.coe_nonneg C.Lψ.coe_nonneg
  intro t ht x y hx hy i
  exact C.transform _ _ _ _ 0 0 (C.held_box x hx) (C.held_box y hy)
    (C.reference_nonneg t) (C.reference_region t ht)
    (C.reference_nonneg t) (C.reference_region t ht) (fun _ ↦ by simp) (fun _ ↦ by simp) i

def reference : C(ℝ, Fin (N a) → ℝ) := C.reference_exists.choose

theorem reference_initial : C.reference 0 = mindActivity P.center :=
  C.reference_exists.choose_spec.1

theorem reference_bounds (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin (N a)) :
    0 ≤ C.reference t i ∧ C.reference t i ≤ 1 - (E.observed.member a).activity.g :=
  C.reference_exists.choose_spec.2.1 t ht i

def referenceTarget (i : Fin (N a)) (t : ℝ) : ℝ :=
  frozenTarget (E.observed.member a).drift P.center C.referenceInput t (C.reference t) i

theorem reference_integrable (i : Fin (N a)) :
    IntervalIntegrable (C.referenceTarget i) volume 0 (H : ℝ) :=
  C.reference_exists.choose_spec.2.2.1 i

theorem reference_formula (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin (N a)) :
    C.reference t i = expConv (E.observed.member a).activity.ν (mindActivity P.center i)
      (C.referenceTarget i) t := C.reference_exists.choose_spec.2.2.2 t ht i

end FiniteData
end
end MindFormal.A630TwoRaces
