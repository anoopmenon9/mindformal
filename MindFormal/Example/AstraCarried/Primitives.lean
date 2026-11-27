import MindFormal.Example.Coholding.Primitives
import MindFormal.Run.SupportRecords
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false

/-! L610's independent finite carried family. The primitive input contains
no acquired bank, path, native event or successful read. All relation and
value coordinates have their own strictly positive original innovation.
The source's quiet-attention corner is obtained by the native read Y = 0,
with positive qualification threshold, rather than by prescribing q. -/

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Sources (N n : ℕ) := AccessibleOutcome.Noisy N n Unit

structure Parameters extends CoholdingExample.Parameters where
  awareness : ℚ
  awareness_nonneg : 0 ≤ awareness

def loading {N n : ℕ} : CoordinateIndex (Fin N) n Unit Unit → Sources N n → ℚ
  | .inl ij, j => if j = .inl ij then 1 else 0
  | .inr (.inl i), j => if j = .inr (.inl i) then 1 else 0
  | .inr (.inr (.inl iba)), j => if j = .inr (.inr iba) then 1 else 0
  | .inr (.inr (.inr _)), _ => 0

def data (N n : ℕ) (P : Parameters) : RationalMind N n Unit Unit (Sources N n) where
  horizons := [()]
  rates := [()]
  ν := P.ν
  σ := 17 / 1000
  g := 1 / 10
  β := 9 / 10
  η := fun _ ↦ 1
  τ := fun _ ↦ 1
  rate := fun _ ↦ P.rate
  driveInput := 1
  driveFocus := 1 / 8
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 0
  response := fun _ _ ↦ 1
  gainFloor := P.m
  gainWeight := fun _ _ ↦ 0
  gainCap := 0
  sensed := Finset.univ
  primary := ∅
  attentionActivity := 0
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := P.awareness
  attentionBar := 2
  actionBar := 3
  pause := fun _ ↦ 1
  loading := loading
  start := fun _ ↦ 0
  schedule := [⟨1, fun _ ↦ [], fun _ ↦ 0⟩]

theorem data_admissible (N n : ℕ) (hn : 1 ≤ n) (P : Parameters) :
    (data N n P).Admissible := by
  refine {
    horizons_nodup := by simp [data]
    horizons_complete := fun t ↦ by cases t; simp [data]
    rates_nodup := by simp [data]
    rates_complete := fun l ↦ by cases l; simp [data]
    ν_pos := P.ν_pos
    σ_pos := by norm_num [data]
    g_pos := by norm_num [data]
    g_lt_one := by norm_num [data]
    β_pos := by norm_num [data]
    β_lt_one := by norm_num [data]
    value_dimension := hn
    η_pos := fun _ ↦ by norm_num [data]
    τ_pos := fun _ ↦ by norm_num [data]
    τ_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    rate_pos := fun _ ↦ P.rate_pos
    rate_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    driveInput_nonneg := by norm_num [data]
    driveFocus_pos := by norm_num [data]
    presence_nonneg := fun _ ↦ by norm_num [data]
    delivery_nonneg := fun _ _ ↦ by norm_num [data]
    gainFloor_pos := P.m_pos
    gainWeight_nonneg := fun _ _ ↦ by norm_num [data]
    gainCap_nonneg := le_rfl
    primary_sensed := by simp [data]
    attention_nonneg := by norm_num [data]
    output_nonneg := by norm_num [data]
    awareness_nonneg := P.awareness_nonneg
    pause_pos := fun _ ↦ by norm_num [data]
    activity_noise := fun i ↦ ⟨.inr (.inl i), by simp [data, loading]⟩
    relation_noise := fun i j ↦ ⟨.inl (i, j), by simp [data, loading]⟩
    value_noise := fun i t ↦ ⟨⟨0, by omega⟩, .inr (.inr (i, ⟨0, by omega⟩, t)), by
      simp [data, loading]⟩
    trace_noise := fun _ _ _ ↦ rfl }

def mind (N n : ℕ) (hn : 1 ≤ n) (P : Parameters) (e : ℝ) :
    EquationInstance N n Unit Unit (Sources N n) :=
  (data N n P).toInstance (data_admissible N n hn P) e

theorem admission (N n : ℕ) (hn : 1 ≤ n) (P : Parameters) {e : ℝ} (he : 0 < e) :
    InstanceAdmission (mind N n hn P e) :=
  (data N n P).admission (data_admissible N n hn P) he

def constantNoise (N n : ℕ) (hn : 1 ≤ n) (P : Parameters) (e : ℝ) :
    ConstantInstanceNoise (mind N n hn P e) :=
  ⟨fun c j ↦ e * (loading c j : ℝ), fun _ ↦ rfl⟩

def plain (N n : ℕ) : PhysicalState N n Unit Unit :=
  ⟨0, ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩⟩

theorem attention_zero (N n : ℕ) (hn : 1 ≤ n) (P : Parameters) (e : ℝ)
    (z : NativeReadState n Unit) : (mind N n hn P e).reads.attention z = 0 := by
  simp [mind, data, RationalMind.toInstance, RationalMind.readMap, linearRead_apply]

theorem focus_guard_negative (N n : ℕ) (hn : 1 ≤ n) (P : Parameters) (e : ℝ)
    (z : PhysicalState N n Unit Unit) (i : Fin N) :
    (mind N n hn P e).reads.guards true z i < 0 := by
  change min (mindActivity z.val i - (P.awareness : ℝ))
    ((mind N n hn P e).reads.attention (physicalReadState i z) - 2) < 0
  rw [attention_zero]
  exact (min_le_right _ _).trans_lt (by norm_num)

end
end MindFormal.AstraCarried
