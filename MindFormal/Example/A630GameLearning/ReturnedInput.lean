import MindFormal.Example.A630GameLearning.InitialMarks

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem completed_one (h : Game.RawHist)
    (hp : ∀ a k,(h a).val k=if k=0 then (0,Sum.inl 0) else emptyActionSlot (Fin 4)) :
    Game.completed h=1 := by
  have h1 : Game.missing h 1 := by simp [Game.missing,hp,emptyActionSlot]
  have h0 : ¬Game.missing h 0 := by simp [Game.missing,hp]
  have hle : Game.completed h≤1 := Nat.find_min' (Game.missing_exists h) h1
  apply le_antisymm hle
  have hs := Nat.find_spec (Game.missing_exists h)
  change Game.missing h (Game.completed h) at hs
  apply Nat.one_le_iff_ne_zero.mpr
  intro hz
  exact h0 (hz ▸ hs)

theorem returned_one (h : Game.RawHist)
    (hp : ∀ a k,(h a).val k=if k=0 then (0,Sum.inl 0) else emptyActionSlot (Fin 4))
    (a : Fin 2) : Game.returned h a=1 := by
  rw [Game.returned,completed_one h hp]
  norm_num [Game.returnAt,hp,Game.benefit,Game.stage]

theorem word_held (z : ℝ) (t : ℝ≥0) (ht : (t:ℝ)<1) (h : Game.RawHist)
    (hp : ∀ a k,(h a).val k=if k=0 then (0,Sum.inl 0) else emptyActionSlot (Fin 4))
    (a : Fin 2) : Game.word z t h a=heldInput z := by
  funext i
  fin_cases i <;> norm_num [Game.word,ht,returned_one h hp,completed_one h hp,heldInput]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {epsilon z : ℝ} {he : 0<epsilon} {hz : z∈Icc (-(1/10):ℝ) (1/10)}
    {B : GroupSources→ℝ≥0→Ω→ℝ} {hB : BrownianFiltration μ ℱ B}
    {r : PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) he hz) hB}
    (L : r.Regulator)

include L in
theorem received_held (ω : Ω)
    (h0 : ∀ a,(r.records 1 ω a false).val.val 0=(0,Sum.inl 0))
    {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) (a : Fin 2) :
    r.rawInput t.toNNReal ω a=heldInput z := by
  rw [actual_stream t.toNNReal 1 (by exact_mod_cast
    (show (t.toNNReal:ℝ)≤(1:ℝ) by rw [Real.coe_toNNReal _ ht.1.le];exact ht.2.le)) ω]
  apply word_held
  · simpa only [Real.coe_toNNReal _ ht.1.le] using ht.2
  · intro b k
    simpa only [Real.coe_toNNReal _ ht.1.le] using past_initial L ω h0 ⟨ht.1,ht.2.le⟩ b k

end
end MindFormal.A630GameLearning.Source
