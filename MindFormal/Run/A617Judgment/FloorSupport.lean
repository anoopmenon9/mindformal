import MindFormal.Tools.A617Judgment.FloorSupport
import MindFormal.Run.GroupsWorld.ObservedPrimitive
set_option linter.style.header false

/-! The installed primitive native construction has the literal ordinary
floor normal push. Every support condition below is derived through the
cutoff, receipt, entering-state and finite-horizon pastings. -/
namespace MindFormal.A617Judgment
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld
open scoped NNReal Topology
open ItoFiltration
attribute [local instance] Classical.propDecidable

variable {Ω C V Λ J : Type*} {n : ℕ} [mΩ : MeasurableSpace Ω]
  [Fintype C] [Fintype V] [Fintype Λ] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {d : MindDriftData C n V Λ} {a : NativeHSLoading C n V Λ J}
  {H : ℝ≥0} {s₀ : Ω → MindState C n V Λ} {u q : ℝ≥0 → Ω → C → ℝ}

omit [Fintype C] [Fintype V] [Fintype Λ] in
private theorem start_floor {s : MindState C n V Λ}
    (h : ∀ i, 0 ≤ mindActivity s i) : ∀ c, mindFloor c = true → 0 ≤ s c := by
  rintro (ij | (i | (ibt | il))) hc
  · simp [mindFloor] at hc
  · exact h i
  · simp [mindFloor] at hc
  · simp [mindFloor] at hc

theorem input_floor_support (r : NativeInputRealization d a hB H s₀ u q)
    (L : r.Regulator) (hu : Progressive ℱ u)
    (hl : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hs : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ mindActivity (s₀ ω) i) :
    ∀ᵐ ω ∂μ, FloorSupport mindFloor (fun t ↦ r.path t ω) (fun t ↦ L.path t ω) H := by
  have hf := hs.mono fun _ h ↦ start_floor h
  filter_upwards [r.identifies, L.identifies, hl,
    ae_all_iff.mpr fun k ↦ local_floor_support (L.bounded k) hf]
    with ω hz hk hlω hp
  obtain ⟨k, hcover⟩ := occupationStop_coverage hu ω hlω H
  exact (hp k).congr
    (fun t ht ↦ hz k t ((WithTop.coe_le_coe.mpr ht).trans hcover.le))
    (fun t ht ↦ hk k t ((WithTop.coe_le_coe.mpr ht).trans hcover.le))

theorem start_floor_support (r : NativeStartRealization d a hB H s₀ u q)
    (L : r.Regulator) (hu : Progressive ℱ u)
    (hl : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hs : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ mindActivity (s₀ ω) i) :
    ∀ᵐ ω ∂μ, FloorSupport mindFloor (fun t ↦ r.path t ω) (fun t ↦ L.path t ω) H := by
  have hc (k : ℕ) : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ mindActivity (clampBox k (s₀ ω)) i := by
    filter_upwards [hs] with ω h i
    exact clampBox_coordinate_nonnegative k (h i)
  filter_upwards [ae_all_iff.mpr fun k ↦
    input_floor_support (r.bounded k) (L.bounded k) hu hl (hc k)] with ω hp
  exact (hp (startLevel s₀ ω)).congr
    (fun t _ ↦ r.identifies ω t) (fun t _ ↦ L.identifies ω t)

theorem global_floor_support (r : NativeGlobalRealization d a hB s₀ u q)
    (L : r.Regulator) (hu : Progressive ℱ u)
    (hl : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ R : ℝ, ∀ t ≤ T, ‖u t ω‖ ≤ R)
    (hs : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ mindActivity (s₀ ω) i) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      FloorSupport mindFloor (fun t ↦ r.path t ω) (fun t ↦ L.path t ω) T := by
  filter_upwards [r.identifies, L.identifies, ae_all_iff.mpr fun k ↦
    start_floor_support (r.finite k) (L.finite k) hu hl hs] with ω hz hk hp T
  obtain ⟨k, hT⟩ := exists_nat_ge T
  exact ((hp k).mono hT).congr
    (fun t ht ↦ hz k t (ht.trans hT)) (fun t ht ↦ hk k t (ht.trans hT))

variable {A : Type*} [Fintype A] {N m : A → ℕ} {Val Lab : A → Type*}
  [∀ a, Fintype (Val a)] [∀ a, Fintype (Lab a)]
  {G : PrimitiveGroup μ ℱ A N m Val Lab J}
  {r : PrimitiveGroup.NativeContinuation G hB}

def ordinaryRange (I : Type*) (mask : I → Bool) : ProductRange I where
  lower i := if mask i then some 0 else none
  upper _ := none
  width := by simp
  anchor _ := 0
  anchor_lower := by intro i a ha; split_ifs at ha; simp_all
  anchor_upper := by simp

theorem primitive_floor_support (L : r.Regulator) :
    ∀ᵐ ω ∂μ, ∀ a T, FloorSupport mindFloor
      (fun t ↦ L.observed.path a t ω) (fun t ↦ L.observed.push a t ω) T := by
  have hp (a) := global_floor_support (L.equation a) (L.normal a)
    (progressive_group_apply r.rawInput_progressive a)
    (locallyBounded_group_apply r.rawInput_locallyBounded a)
    ((G.start_physical a).mono fun _ h ↦ h.1)
  filter_upwards [ae_all_iff.mpr hp, L.identifies] with ω hs hz a T
  exact (hs a T).congr (fun t _ ↦ (hz a t).symm) (fun _ _ ↦ rfl)

def primitive_normal (L : r.Regulator) : L.observed.NormalPush where
  range a := ordinaryRange _ mindFloor
  lower := L.observed.push
  upper _ _ _ := 0
  lower_adapted := L.observed.push_adapted
  upper_adapted _ _ := stronglyMeasurable_const
  lower_continuous := L.observed.push_continuous
  upper_continuous _ _ := continuous_const
  lower_monotone := by
    apply ae_all_iff.mpr
    intro a
    exact (L.normal a).monotone
      (progressive_group_apply r.rawInput_progressive a)
      (locallyBounded_group_apply r.rawInput_locallyBounded a)
  upper_monotone := .of_forall fun _ _ _ ↦ monotone_const
  zero := by
    filter_upwards [primitive_floor_support L] with ω hs a
    exact ⟨(hs a 0).zero, rfl⟩
  net := .of_forall fun _ _ _ ↦ (sub_zero _).symm
  physical_range := by
    filter_upwards [r.physical] with ω hp a t
    intro c
    constructor
    · intro b hb
      change (if mindFloor c then some 0 else none) = some b at hb
      split_ifs at hb with hc
      · have hb0 : b = 0 := (Option.some.inj hb).symm
        subst b
        exact start_floor (hp a t).1 c hc
    · simp [ordinaryRange]
  lower_absent := by
    filter_upwards [primitive_floor_support L] with ω hs a c hc t
    have hm : mindFloor c = false := by
      change (if mindFloor c then some 0 else none) = none at hc
      cases h : mindFloor c <;> simp_all
    exact (hs a t).absent c hm t le_rfl
  upper_absent := .of_forall fun _ _ _ _ _ ↦ rfl
  lower_support := by
    filter_upwards [primitive_floor_support L] with ω hs a c b hc s t hst hp
    change (if mindFloor c then some 0 else none) = some b at hc
    split_ifs at hc with hm
    · have hb : b = 0 := (Option.some.inj hc).symm
      subst b
      exact (hs a t).flat c hm s t hst le_rfl hp
  upper_support := by simp [ordinaryRange]
  trace_zero := by
    filter_upwards [primitive_floor_support L] with ω hs a t i l
    exact (hs a t).absent _ rfl t le_rfl

end
end MindFormal.A617Judgment
