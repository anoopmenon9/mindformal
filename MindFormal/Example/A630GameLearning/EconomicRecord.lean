import MindFormal.Example.A630GameLearning.ReturnedInput
import MindFormal.Tools.A630GameLearning.RecordLearning

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The entire economic information before the second mark: both timed
action histories, initial marks, the game/menu, and both return-rate streams.
The sensory reminders are outside this economic record. -/
@[ext] structure EconomicRecord where
  game : Fin 4→Fin 4→ℝ
  first : Fin 2→ActionSlot (Fin 4)
  past : Ioc (0:ℝ) 1→Game.RawHist
  benefit : Ioc (0:ℝ) 1→Fin 2→ℝ
  cost : Ioc (0:ℝ) 1→Fin 2→ℝ

def singleHistory : FiniteActionHistory (Fin 4) :=
  ⟨fun k ↦ if k=0 then (0,Sum.inl 0) else emptyActionSlot (Fin 4),
    ⟨1,fun k hk ↦ by simp only [ite_eq_right (by omega : ¬k=0)]⟩⟩

def commonRecord : EconomicRecord where
  game := Game.stage
  first := fun _ ↦ (0,Sum.inl 0)
  past := fun _ _ ↦ singleHistory
  benefit := fun _ _ ↦ 1
  cost := fun _ _ ↦ 1/8

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {epsilon z : ℝ} {he : 0<epsilon} {hz : z∈Icc (-(1/10):ℝ) (1/10)}
    {B : GroupSources→ℝ≥0→Ω→ℝ} {hB : BrownianFiltration μ ℱ B}
    {r : PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) he hz) hB}
    (L : r.Regulator)

def economicRecord (ω : Ω) : EconomicRecord where
  game := Game.stage
  first := fun a ↦ (r.records 1 ω a false).val.val 0
  past := fun t a ↦ actionPast t.val (r.records 1 ω a false).val
  benefit := fun t a ↦ 8*(complete L).observed.input t.val.toNNReal ω a 2
  cost := fun t a ↦ (complete L).observed.input t.val.toNNReal ω a 3

theorem economicRecord_common (ω : Ω)
    (h0 : ∀ a,(r.records 1 ω a false).val.val 0=(0,Sum.inl 0)) :
    economicRecord L ω=commonRecord := by
  have hp (t : Ioc (0:ℝ) 1) (a : Fin 2) (k : ℕ) :
      (actionPast t.val (r.records 1 ω a false).val).val k=
        if k=0 then (0,Sum.inl 0) else emptyActionSlot (Fin 4) :=
    past_initial L ω h0 t.property a k
  have hret (t : Ioc (0:ℝ) 1) :
      (∀ a,8*r.rawInput t.val.toNNReal ω a 2=1) ∧
      (∀ a,r.rawInput t.val.toNNReal ω a 3=1/8) := by
    have ht0 : (t.val.toNNReal:ℝ)=t.val := Real.coe_toNNReal _ t.property.1.le
    have hstream := actual_stream (r:=r) t.val.toNNReal 1
      (by exact_mod_cast (show (t.val.toNNReal:ℝ)≤(1:ℝ) by rw [ht0];exact t.property.2)) ω
    rw [hstream]
    change (∀ a,8*(Game.returned
      (fun b ↦ actionPast (t.val.toNNReal:ℝ) (r.records 1 ω b false).val) a/8)=1) ∧
      (∀ a,(if Game.completed
        (fun b ↦ actionPast (t.val.toNNReal:ℝ) (r.records 1 ω b false).val)=0 then 0 else (1/8:ℝ))=1/8)
    rw [ht0]
    norm_num [returned_one _ (hp t),completed_one _ (hp t)]
  apply EconomicRecord.ext
  · rfl
  · funext a;exact h0 a
  · funext t a
    apply Subtype.ext
    funext k
    exact hp t a k
  · funext t a;exact (hret t).1 a
  · funext t a;exact (hret t).2 a

theorem economicRecord_ae (he' : epsilon≤1/10000000) :
    ∀ᵐ ω ∂μ,economicRecord L ω=commonRecord := by
  filter_upwards [initial_marks L he'] with ω h0
  exact economicRecord_common L ω h0

end
end MindFormal.A630GameLearning.Source
