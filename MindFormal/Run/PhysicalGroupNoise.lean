import MindFormal.Run.PhysicalGroupWorld
import MindFormal.Run.PhysicalBrownianRun
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable

/-- Primitive stochastic data for the heterogeneous group. A member has its
own noise case on the common measure and filtration. The world hypotheses
concern prescribed joint action histories only; no endogenous path, stopping
property, progressive actual input or member identification is supplied.
The noise interface permits a later state-dependent driver without changing
the finite group, its clocks or the horizon construction. -/
structure PhysicalGroupNoiseData (Ω A : Type*) [mΩ : MeasurableSpace Ω]
    (N n : A → ℕ) (T Λ : A → Type*) [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
    (J : Type*) [Fintype J]
    (𝒩 : (a : A) → NoiseCase Ω (CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)) J) where
  μ : Measure Ω
  filtration : Filtration ℝ≥0 mΩ
  complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[filtration 0] s
  data : (a : A) → MindDriftData (Fin (N a)) (n a) (T a) (Λ a)
  regular : ∀ a, PhysicalCoefficientRegularity (data a)
  rate_nonneg : ∀ a l, 0 ≤ (data a).rate l
  start : Ω → (a : A) → PhysicalState (N a) (n a) (T a) (Λ a)
  start_measurable : ∀ a, Measurable[filtration 0] (fun z ↦ (start z a).val)
  noise : (a : A) → (𝒩 a).Data μ filtration
  trace_zero : ∀ a t z i l, ((𝒩 a).driver (noise a)).path t z (.inr (.inr (.inr (i, l)))) = 0
  world : ℝ → ((a : A) → FiniteActionHistory (Fin (N a))) → Ω → (a : A) → Fin (N a) → ℝ
  joint : ∀ a, Measurable (fun p : (Ω × FiniteClocks.Histories A N) × ℝ≥0 ↦
    world p.2 (fun b ↦ actionPast p.2 (p.1.2 b).val) p.1.1 a)
  progressive : ∀ H : ℝ≥0, ∀ a,
    Measurable[((filtration H).prod (inferInstance : MeasurableSpace
      (FiniteClocks.Histories A N))).prod
      (inferInstance : MeasurableSpace (HorizonTime (H : ℝ)))]
      (fun p : (Ω × FiniteClocks.Histories A N) × HorizonTime (H : ℝ) ↦
        world p.2 (fun b ↦ actionPast p.2 (p.1.2 b).val) p.1.1 a)
  common_bound : ∀ᵐ z ∂μ, ∀ h : FiniteClocks.Histories A N, ∀ a H, 0 ≤ H →
    ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Icc 0 H,
      ‖world t (fun b ↦ actionPast t (h b).val) z a‖ ≤ U
  nonnegative : ∀ z (h : FiniteClocks.Histories A N) a t, 0 ≤ t →
    0 ≤ world t (fun b ↦ actionPast t (h b).val) z a
  pause : A → Bool → ℝ
  pause_pos : ∀ a c, 0 < pause a c
  reads : (a : A) → PhysicalNativeReads (N a) (n a) (T a)

variable {Ω A : Type*} [MeasurableSpace Ω] [Countable A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {𝒩 : (a : A) → NoiseCase Ω (CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)) J}

/-- One full-measure condition, before all horizons and all joint histories. -/
def PhysicalGroupNoiseData.Good (S : PhysicalGroupNoiseData Ω A N n T Λ J 𝒩) (z : Ω) : Prop :=
  (∀ a, Continuous (fun t ↦ ((𝒩 a).driver (S.noise a)).path t z) ∧
    ((𝒩 a).driver (S.noise a)).path 0 z = 0) ∧
  ∀ h : FiniteClocks.Histories A N, ∀ a H, 0 ≤ H →
    ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Icc 0 H,
      ‖S.world t (fun b ↦ actionPast t (h b).val) z a‖ ≤ U

/-- The primitive driver and world bounds give a single full-measure event
valid simultaneously for every member, horizon and prescribed joint history. -/
theorem physicalGroup_good_ae (S : PhysicalGroupNoiseData Ω A N n T Λ J 𝒩) :
    ∀ᵐ z ∂S.μ, S.Good z := by
  have hn := ae_all_iff.mpr fun a ↦
    (((𝒩 a).driver (S.noise a)).continuous.and ((𝒩 a).driver (S.noise a)).zero)
  exact hn.and S.common_bound

/-- Completion puts the common exceptional event in the initial information. -/
theorem physicalGroup_good_measurable (S : PhysicalGroupNoiseData Ω A N n T Λ J 𝒩) :
    MeasurableSet[S.filtration 0] {z | S.Good z} := by
  have hn : S.μ {z | ¬ S.Good z} = 0 := ae_iff.mp (physicalGroup_good_ae S)
  simpa only [Set.compl_ofPred, not_not] using
    @MeasurableSet.compl Ω {z | ¬ S.Good z} (S.filtration 0) (S.complete _ hn)

/-- The same global group constructor, using the original drivers and world
on the common event and zero innovations/input on its null complement. -/
def PhysicalGroupNoiseData.globalData (S : PhysicalGroupNoiseData Ω A N n T Λ J 𝒩)
    (z : Ω) : PhysicalGroupGlobalData A N n T Λ where
  data := S.data
  regular := S.regular
  rate_nonneg := S.rate_nonneg
  start := S.start z
  driver := fun a ↦ if hz : S.Good z then
    ⟨fun t ↦ ((𝒩 a).driver (S.noise a)).path t z, (hz.1 a).1⟩ else 0
  driver_zero := by
    intro a
    split_ifs with hz
    · exact (hz.1 a).2
    · rfl
  driver_trace := by
    intro a t i l
    split_ifs
    · exact S.trace_zero a t z i l
    · rfl
  read := fun t h a ↦ if S.Good z then S.world t h z a else 0
  measurable := by
    intro h hh a
    by_cases hz : S.Good z
    · simp only [hz, ite_true]
      let h' : FiniteClocks.Histories A N := fun b ↦ ⟨h b, hh b⟩
      have ht : Measurable (fun t : ℝ ↦ (⟨max t 0, le_max_right _ _⟩ : ℝ≥0)) :=
        (measurable_id.max measurable_const).subtype_mk
      exact (S.joint a).comp ((measurable_const (a := (z, h'))).prodMk ht)
    · simp only [hz, ite_false]
      exact measurable_const
  nonnegative := by
    intro h hh a t ht
    split_ifs
    · exact S.nonnegative z (fun b ↦ ⟨h b, hh b⟩) a t ht
    · exact le_rfl
  bounded := by
    intro h hh a H hH
    by_cases hz : S.Good z
    · simpa only [hz, ite_true] using hz.2 (fun b ↦ ⟨h b, hh b⟩) a H hH
    · exact ⟨0, le_rfl, by simp [hz]⟩
  pause := S.pause
  pause_pos := S.pause_pos
  reads := S.reads

/-- The constructed global group retains every member's exact primitive
source driver and joint-world rule on one common event of probability one. -/
theorem physicalGroup_source_identification (S : PhysicalGroupNoiseData Ω A N n T Λ J 𝒩) :
    ∀ᵐ z ∂S.μ,
      (∀ a t, (S.globalData z).driver a t = ((𝒩 a).driver (S.noise a)).path t z) ∧
      (∀ t h a, (S.globalData z).read t h a = S.world t h z a) := by
  filter_upwards [physicalGroup_good_ae S] with z hz
  constructor
  · intro a t
    simp only [PhysicalGroupNoiseData.globalData, hz, dite_true, ContinuousMap.coe_mk]
  · intro t h a
    simp only [PhysicalGroupNoiseData.globalData, hz, ite_true]

/-- Primitive progressive prescribed-world information survives the common
null-set extension and the projection from joint clocks to joint action histories. -/
theorem physicalGroup_world_information (S : PhysicalGroupNoiseData Ω A N n T Λ J 𝒩)
    (H : ℝ≥0) (a : A) :
    Measurable[((S.filtration H).prod (inferInstance : MeasurableSpace
      (FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)))).prod
      (inferInstance : MeasurableSpace (HorizonTime (H : ℝ)))]
      (fun p : (Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) ×
        HorizonTime (H : ℝ) ↦
        (S.globalData p.1.1).read p.2 (fun b ↦ actionPast p.2 (p.1.2 (b, false)).val) a) := by
  have hg := (S.filtration.mono (show (0 : ℝ≥0) ≤ H from bot_le)) _
    (physicalGroup_good_measurable S)
  have hprog := S.progressive H a
  let : MeasurableSpace Ω := S.filtration H
  have hh : Measurable (fun h : FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) ↦
      fun b ↦ h (b, false)) := Measurable.of_eval (fun b ↦ measurable_pi_apply (b, false))
  have hm := hprog.comp
    ((measurable_fst.fst.prodMk (hh.comp measurable_fst.snd)).prodMk measurable_snd)
  exact Measurable.ite (hg.preimage measurable_fst.fst) hm measurable_const

variable [Fintype A] [Nonempty A]

omit [Countable A] in
/-- Primitive-data adaptation and stopping for the stochastic group. Each
member's state and encountered input are progressive; actual finite records
are adapted, every native event is a stopping time, and global paths are
Borel measurable. There is no endogenous measurability hypothesis. -/
theorem physicalGroup_adapted_stopping (S : PhysicalGroupNoiseData Ω A N n T Λ J 𝒩) :
    (∀ a, Adapted S.filtration (fun t z ↦ (S.globalData z).path a t)) ∧
    Adapted S.filtration (fun H z ↦ ((S.globalData z).toFinite H).history) ∧
    (∀ a, IsProgressive S.filtration (fun t z ↦ (S.globalData z).path a t)) ∧
    (∀ a, Measurable (fun z ↦ (S.globalData z).path a)) ∧
    (∀ c j, IsStoppingTime S.filtration (fun z ↦ (S.globalData z).hitTime c j)) ∧
    ∀ a, IsProgressive S.filtration (fun t z ↦ (S.globalData z).input t a) := by
  have hw a : Adapted S.filtration (fun t z ↦ (S.globalData z).driver a t) := by
    intro t
    have he : (fun z ↦ (S.globalData z).driver a t) =
        (fun z ↦ if S.Good z then ((𝒩 a).driver (S.noise a)).path t z else 0) := by
      funext z
      dsimp [PhysicalGroupNoiseData.globalData]
      split_ifs <;> rfl
    have hg := (S.filtration.mono (show (0 : ℝ≥0) ≤ t from bot_le)) _
      (physicalGroup_good_measurable S)
    change Measurable[S.filtration t] (fun z ↦ (S.globalData z).driver a t)
    rw [he]
    have hl i := (((𝒩 a).driver (S.noise a)).adapted i t).measurable
    let : MeasurableSpace Ω := S.filtration t
    exact Measurable.ite hg (Measurable.of_eval hl) measurable_const
  have hf := physicalGroupGlobal_finite_adapted S.globalData S.filtration S.data S.regular
    (fun _ _ ↦ rfl) S.start_measurable hw (physicalGroup_world_information S)
    S.reads (fun _ _ ↦ rfl) S.pause S.pause_pos (fun _ _ ↦ rfl)
  have ha a := physicalGroupGlobal_path_adapted S.globalData S.filtration (fun H ↦ (hf H).2) a
  refine ⟨ha, fun H ↦ (hf H).1, ?_, ?_, ?_, ?_⟩
  · intro a
    exact ((ha a).stronglyAdapted.isStronglyProgressive_of_continuous
      (fun z ↦ ((S.globalData z).path a).continuous)).isProgressive
  · intro a
    exact ContinuousMap.measurable_iff_eval.mpr
      (fun t ↦ (ha a t).mono (S.filtration.le t) le_rfl)
  · exact physicalGroupGlobal_hitTime_stopping S.globalData S.filtration (fun H ↦ (hf H).1)
  · exact physicalGroupGlobal_input_progressive S.globalData S.filtration
      (fun H ↦ (hf H).1) (physicalGroup_world_information S)

end
end MindFormal
