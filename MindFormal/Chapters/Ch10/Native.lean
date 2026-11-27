import MindFormal.Chapters.Ch10.Rules
import MindFormal.Chapters.Ch10.WriterBudget
import MindFormal.Chapters.Ch08.ValueTransfer
import MindFormal.Chapters.Ch07Concepts.ConceptRuns
import MindFormal.Run.OwnCorridor
set_option linter.style.header false
set_option linter.style.whitespace false

/-! The declared word battery is read at its actual terminal times on the own-driver run.
This module keeps all coordinates and the completed world's native feedback. -/
namespace MindFormal.Logic
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

abbrev ownGlobal (E : StateExperiment Ω N n T Λ J) (ω : Ω) :=
  E.own.data.toPhysicalNoiseData.globalData ω

def verdictProbability (E : List (Fin N) → StateExperiment Ω N n T Λ J)
    (H : ∀ w, Icc (0:ℝ) ((E w).horizon:ℝ)) (α : ℝ) (w : List (Fin N)) (i : Fin N) : ℝ :=
  (E w).own.data.toPhysicalNoiseData.μ.real
    {ω | α ≤ mindActivity ((ownGlobal (E w) ω).state (H w)) i}

section Tests
variable (E : List (Fin N) → StateExperiment Ω N n T Λ J)
  (H : ∀ w, Icc (0:ℝ) ((E w).horizon:ℝ)) (α : ℝ) (m : ℕ)

theorem weakening_test :
    Weakening m (Majority (verdictProbability E H α)) ↔
      ¬ ∃ w j i, w.length+1 ≤ m ∧ 1/2 < verdictProbability E H α w i ∧
        verdictProbability E H α (w++[j]) i ≤ 1/2 :=
  (majority_tests _ m (fun _ _ ↦ False) (fun _ _ ↦ False)).1

theorem contraction_test :
    Contraction m (Majority (verdictProbability E H α)) ↔
      ¬ ∃ w j i, w.length+2 ≤ m ∧
        ¬ (1/2 < verdictProbability E H α (w++[j]) i ↔
          1/2 < verdictProbability E H α (w++[j,j]) i) :=
  (majority_tests _ m (fun _ _ ↦ False) (fun _ _ ↦ False)).2.1

theorem exchange_test :
    Exchange m (Majority (verdictProbability E H α)) ↔
      ¬ ∃ w v i, w.length ≤ m ∧ w.Perm v ∧
        ¬ (1/2 < verdictProbability E H α w i ↔ 1/2 < verdictProbability E H α v i) :=
  (majority_tests _ m (fun _ _ ↦ False) (fun _ _ ↦ False)).2.2.1

theorem cut_test :
    Cut m (Majority (verdictProbability E H α)) ↔
      ¬ ∃ w j i, w.length+1 ≤ m ∧ 1/2 < verdictProbability E H α w j ∧
        1/2 < verdictProbability E H α (w++[j]) i ∧ verdictProbability E H α w i ≤ 1/2 :=
  (majority_tests _ m (fun _ _ ↦ False) (fun _ _ ↦ False)).2.2.2.1

theorem cautious_test :
    Cautious m (Majority (verdictProbability E H α)) ↔
      ¬ ∃ w j i, w.length+1 ≤ m ∧ 1/2 < verdictProbability E H α w j ∧
        1/2 < verdictProbability E H α w i ∧ verdictProbability E H α (w++[j]) i ≤ 1/2 :=
  (majority_tests _ m (fun _ _ ↦ False) (fun _ _ ↦ False)).2.2.2.2.1

theorem reflexive_test :
    Reflexive m (Majority (verdictProbability E H α)) ↔
      ¬ ∃ w j, w.length ≤ m ∧ j ∈ w ∧ verdictProbability E H α w j ≤ 1/2 :=
  (majority_tests _ m (fun _ _ ↦ False) (fun _ _ ↦ False)).2.2.2.2.2.1

theorem semantic_test (entails : Set (Fin N) → Fin N → Prop) :
    SemanticClosure m (Majority (verdictProbability E H α)) entails ↔
      ¬ ∃ w S i, w.length ≤ m ∧ (∀ j ∈ S, 1/2 < verdictProbability E H α w j) ∧
        entails S i ∧ verdictProbability E H α w i ≤ 1/2 :=
  (majority_tests _ m entails (fun _ _ ↦ False)).2.2.2.2.2.2.1

theorem description_test
    (equiv : (List (Fin N) × Fin N) → (List (Fin N) × Fin N) → Prop) :
    DescriptionInvariant m (Majority (verdictProbability E H α)) equiv ↔
      ¬ ∃ w v i j, w.length ≤ m ∧ v.length ≤ m ∧ equiv (w,i) (v,j) ∧
        ¬ (1/2 < verdictProbability E H α w i ↔ 1/2 < verdictProbability E H α v j) :=
  (majority_tests _ m (fun _ _ ↦ False) equiv).2.2.2.2.2.2.2

end Tests

def ownInputs (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) : Fin N → ℝ :=
  assembledInputs (ownGlobal E ω).data ((ownGlobal E ω).input t)
    ((ownGlobal E ω).pulse t) ((ownGlobal E ω).state t)

theorem own_margin (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : Icc (0:ℝ) (E.horizon:ℝ)) (α : ℝ)
    (i : Fin N) (hα : 0 < α) :
    (α < (ownGlobal E ω).target i t ↔
      0 < ownInputs E ω t i - ((ownGlobal E ω).data.activity.g + α) *
        pool (ownGlobal E ω).data.activity.σ (ownInputs E ω t)) ∧
    (α ≤ (ownGlobal E ω).target i t ↔
      0 ≤ ownInputs E ω t i - ((ownGlobal E ω).data.activity.g + α) *
        pool (ownGlobal E ω).data.activity.σ (ownInputs E ω t)) := by
  apply target_margin_iff _ _ ?_ hα
  exact pool_pos _ _ (ownGlobal E ω).data.activity.σ_pos fun i ↦
    (ownGlobal E ω).data.transform.nonneg _

theorem own_writer (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : Icc (0:ℝ) (E.horizon:ℝ)) (i j : Fin N) :
    assembledDrift (ownGlobal E ω).data ((ownGlobal E ω).input t)
      ((ownGlobal E ω).pulse t) ((ownGlobal E ω).state t) (.inl (i,j)) =
    linkForcing (ownGlobal E ω).data ((ownGlobal E ω).input t)
      ((ownGlobal E ω).pulse t) ((ownGlobal E ω).state t) i j -
    linkDamping (ownGlobal E ω).data ((ownGlobal E ω).input t)
      ((ownGlobal E ω).state t) i j * mindRelation ((ownGlobal E ω).state t) i j :=
  writer_coefficients _ _ _ _ _ _

theorem own_zero_link_negative (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : Icc (0:ℝ) (E.horizon:ℝ))
    (i j : Fin N) (zeroLink : mindRelation ((ownGlobal E ω).state t) i j = 0) :
    assembledDrift (ownGlobal E ω).data ((ownGlobal E ω).input t)
      ((ownGlobal E ω).pulse t) ((ownGlobal E ω).state t) (.inl (i,j)) < 0 ↔
    0 < E.mind.presence (mindTrace ((ownGlobal E ω).state t) j) ∧
      E.mind.β * mindActivity ((ownGlobal E ω).state t) i / (1-E.mind.β) <
        otherPrediction ((ownGlobal E ω).state t) i j -
          E.mind.drive ((ownGlobal E ω).input t i) ((ownGlobal E ω).pulse t i)
            (mindValue ((ownGlobal E ω).state t) i) := by
  apply zero_link_negative_iff _ _ _ _ _ _ ?_ ?_ E.admission.binding_lt_one zeroLink
  · exact currentGain_pos E.admission _ _
  · exact E.admission.presence_nonnegative _ (((ownGlobal E ω).realPath t).property.2 j)

theorem own_damping_nonnegative (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : Icc (0:ℝ) (E.horizon:ℝ))
    (i j : Fin N) :
    0 ≤ linkDamping (ownGlobal E ω).data ((ownGlobal E ω).input t)
      ((ownGlobal E ω).state t) i j := by
  apply link_damping_nonneg _ _ _ _ _ (currentGain_pos E.admission _ _).le
    E.admission.binding_positive.le E.admission.binding_lt_one.le
  · exact E.admission.presence_nonnegative _ (((ownGlobal E ω).realPath t).property.2 j)
  · exact ((ownGlobal E ω).realPath t).property.1 i
  · exact ((ownGlobal E ω).realPath t).property.1 j

theorem own_trace_convolution (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : Icc (0:ℝ) (E.horizon:ℝ)) (j : Fin N) (l : Λ) :
    mindTrace ((ownGlobal E ω).state t) j l =
      Real.exp (-E.mind.rate l*t)*mindTrace ((ownGlobal E ω).state 0) j l +
        E.mind.rate l * ∫ s in (0:ℝ)..(t:ℝ), Real.exp (-E.mind.rate l*(t-s))*
          mindActivity ((ownGlobal E ω).state s) j :=
  actual_trace_convolution _ _ _ t.property.1

/-- Moving-state finite terminal reads, retaining equality at the awareness bar.
The reference, its certified control, containment and known input are explicit. -/
theorem own_terminal_transfer (C : StateLearning Ω N n T Λ J)
    (hC : C.Contained) (hu : C.control.εu = 0) :
    ∀ᵐ ω ∂C.run.data.μ, ω ∈ C.run.good →
      ∀ t ∈ Icc 0 (C.horizon : ℝ), ∀ i : Fin N, ∀ α : ℝ,
      (α + C.run.control.error ≤ C.run.refCoordinate ω (.inr (.inl i)) t →
        α ≤ mindActivity ((ownGlobal C.experiment ω).state t) i) ∧
      (C.run.refCoordinate ω (.inr (.inl i)) t < α - C.run.control.error →
        mindActivity ((ownGlobal C.experiment ω).state t) i < α) := by
  filter_upwards [C.own_eq_run hC hu] with ω hown hg t ht i α
  have h := learningRun_coordinate_distance C.run ω hg (.inr (.inl i)) t ht
  have he := hown hg t ht
  change |C.run.coordinate ω (.inr (.inl i)) t - _| ≤ _ at h
  have hd : |mindActivity ((ownGlobal C.experiment ω).state t) i -
      C.run.refCoordinate ω (.inr (.inl i)) t| ≤ C.run.control.error := by
    change |(ownGlobal C.experiment ω).state t (.inr (.inl i)) - _| ≤ _
    rw [he]
    exact h
  constructor <;> intro hb <;> have hh := abs_le.mp hd <;> linarith

def terminalAwareness (C : StateLearning Ω N n T Λ J) (i : Fin N) (α : ℝ) : Set Ω :=
  {ω | α ≤ mindActivity ((ownGlobal C.experiment ω).state C.horizon) i}

theorem terminal_majority (C : StateLearning Ω N n T Λ J)
    (hC : C.Contained) (hu : C.control.εu = 0) (i : Fin N) (α : ℝ)
    (small : C.run.control.failure < 1/2) :
    ((∀ ω ∈ C.run.good, α+C.run.control.error ≤
        C.run.refCoordinate ω (.inr (.inl i)) C.horizon) →
      1/2 < C.run.data.μ.real (terminalAwareness C i α)) ∧
    ((∀ ω ∈ C.run.good, C.run.refCoordinate ω (.inr (.inl i)) C.horizon <
        α-C.run.control.error) →
      C.run.data.μ.real (terminalAwareness C i α) < 1/2) := by
  have htrans := own_terminal_transfer C hC hu
  constructor
  · intro hm
    have hsub : ∀ᵐ ω ∂C.run.data.μ, ω ∈ C.run.good → ω ∈ terminalAwareness C i α := by
      filter_upwards [htrans] with ω hω hg
      exact (hω hg C.horizon ⟨C.horizon.coe_nonneg,le_rfl⟩ i α).1 (hm ω hg)
    have hb := (learningRun_good_spec C.run).2.1.trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub))
    change 1-C.run.control.failure ≤ C.run.data.μ.real (terminalAwareness C i α) at hb
    linarith
  · intro hm
    have hsub : ∀ᵐ ω ∂C.run.data.μ, ω ∈ terminalAwareness C i α → ω ∈ C.run.goodᶜ := by
      filter_upwards [htrans] with ω hω ha hg
      have hb := (hω hg C.horizon ⟨C.horizon.coe_nonneg,le_rfl⟩ i α).2 (hm ω hg)
      exact (not_le.mpr hb) ha
    have hb := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
      (learningRun_good_spec C.run).2.2
    exact hb.trans_lt small

theorem own_activity_lower (E : StateExperiment Ω N n T Λ J) (i : Fin N) (ω : Ω)
    {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (t : HorizonTime (E.horizon : ℝ))
    (target_floor : ∀ s : HorizonTime (E.horizon : ℝ), s ≤ t →
      θ ≤ actualTarget E.own.data.toPhysicalNoiseData i ω s)
    (innovation_bound : ∀ s, s ≤ t →
      |actualScalarDriver E.own.data.toPhysicalNoiseData E.horizon i ω s -
        actualScalarDriver E.own.data.toPhysicalNoiseData E.horizon i ω
          ⟨0, le_rfl, E.horizon.coe_nonneg⟩| ≤ δ) :
    Real.exp (-E.mind.activity.ν*t) * mindActivity (E.start.state ω).val i +
      θ*(1-Real.exp (-E.mind.activity.ν*t))-2*δ ≤
        actualScalarPath E.own.data.toPhysicalNoiseData E.horizon i ω t :=
  activity_lower_comparison _ _ _ _ hθ hδ t target_floor innovation_bound

theorem own_activity_upper (E : StateExperiment Ω N n T Λ J) (i : Fin N) (ω : Ω)
    {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (t : HorizonTime (E.horizon : ℝ))
    (target_ceiling : ∀ s : HorizonTime (E.horizon : ℝ), s ≤ t →
      actualTarget E.own.data.toPhysicalNoiseData i ω s ≤ θ)
    (innovation_bound : ∀ s, s ≤ t →
      |actualScalarDriver E.own.data.toPhysicalNoiseData E.horizon i ω s -
        actualScalarDriver E.own.data.toPhysicalNoiseData E.horizon i ω
          ⟨0, le_rfl, E.horizon.coe_nonneg⟩| ≤ δ) :
    actualScalarPath E.own.data.toPhysicalNoiseData E.horizon i ω t ≤
      max (mindActivity (E.start.state ω).val i) θ+2*δ :=
  activity_upper_comparison _ _ _ _ hθ hδ t target_ceiling innovation_bound

theorem own_inactive_writer (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : Icc (0:ℝ) (E.horizon:ℝ)) (i j : Fin N)
    (inactive : mindActivity ((ownGlobal E ω).state t) i = 0) :
    assembledDrift E.mind.drift ((ownGlobal E ω).input t)
      ((ownGlobal E ω).pulse t) ((ownGlobal E ω).state t) (.inl (i,j)) =
    currentGain E.mind.drift ((ownGlobal E ω).input t) ((ownGlobal E ω).state t) *
      (1-E.mind.β) * E.mind.presence (mindTrace ((ownGlobal E ω).state t) j) *
      (E.mind.drive ((ownGlobal E ω).input t i) ((ownGlobal E ω).pulse t i)
        (mindValue ((ownGlobal E ω).state t) i) -
        ∑ l, mindRelation ((ownGlobal E ω).state t) i l *
          mindActivity ((ownGlobal E ω).state t) l) :=
  inactive_writer _ _ _ _ _ _ inactive

end
end MindFormal.Logic
