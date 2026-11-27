import MindFormal.Example.A595Carried.CycleSafeAlgebra
import MindFormal.Example.A595Carried.CycleBox
import MindFormal.Tools.A595Carried.NoisyIntegralBarrier

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Cycle
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable (G : PhysicalGlobalData 2 2 Unit Unit) (hd : G.data=reference.data)
  (hi : G.state 0=initial.val)
  (hu : ∀ t i,100≤ G.input t i ∧ G.input t i≤ 101)
  {H : ℝ≥0} {b : ℝ} (hb : 0≤ b) (hbsmall : b≤ 1/1000)
  (hn : ∀ s∈Icc (0:ℝ) H,∀ c : Coord,|G.driver s.toNNReal c|≤ b)

include hd hi hn in
theorem noisy_activity_upper {t : ℝ} (ht : t∈Icc (0:ℝ) H) (i : Fin 2) :
    mindActivity (G.state t) i≤ 9/10+2*b := by
  have he := G.activity_near_targetConv i (ϖ := b)
    (fun s hs ↦ hn s hs (.inr (.inl i))) t ht
  have hc := G.targetConv_le i ht.1
  have hg : G.data.activity.g=1/10 := by rw [hd]; exact (activity_eq 1).2.2.1
  rw [hg,hi] at hc
  have his : mindActivity initial.val i≤ 1-1/10 := by
    fin_cases i <;> norm_num [initial,mindActivity]
  rw [max_eq_right his] at hc
  norm_num at hc
  linarith [(abs_le.mp he).2]

include hd hi hu hb hbsmall hn in
theorem noisy_prefix_lower {t : ℝ} (ht : t∈Icc (0:ℝ) H)
    (hW : ∀ s∈Icc 0 t,∀ i j,|mindRelation (G.state s) i j|≤ 3) :
    (∀ s∈Icc 0 t,∀ i,2/25-2*b≤ mindActivity (G.state s) i) ∧
    (∀ s∈Icc 0 t,∀ i,2/25-2*b≤ mindTrace (G.state s) i ()) := by
  have hxU (s : ℝ) (hs : s∈Icc 0 t) (i : Fin 2) :
      0≤ mindActivity (G.state s) i ∧ mindActivity (G.state s) i≤ 1 := by
    refine ⟨(G.realPath s).property.1 i,?_⟩
    linarith [noisy_activity_upper G hd hi hn ⟨hs.1,hs.2.trans ht.2⟩ i]
  have hx (s : ℝ) (hs : s∈Icc 0 t) (i : Fin 2) :
      2/25-2*b≤ mindActivity (G.state s) i := by
    have hc : 2/25≤ G.targetConv i s := by
      apply expConv_lower G.data.activity.ν_pos hs.1
      · rw [hi]
        fin_cases i <;> norm_num [initial,mindActivity]
      · exact G.target_integrable i hs.1
      · intro a ha
        have haT : a∈Icc 0 t := ⟨ha.1,ha.2.trans hs.2⟩
        have hg := safe_target (G.state a) (G.input a) (G.pulse a) (hu a)
          (G.pulse_mem a) (hxU a haT) (hW a haT) i
        change 2/25≤ normalizedTarget G.data.activity.σ G.data.activity.g
          (assembledInputs G.data (G.input a) (G.pulse a) (G.state a)) i
        rw [hd]
        exact hg
    have he := G.activity_near_targetConv i (ϖ := b)
      (fun a ha ↦ hn a ha (.inr (.inl i))) s ⟨hs.1,hs.2.trans ht.2⟩
    linarith [(abs_le.mp he).1]
  refine ⟨hx,fun s hs i ↦ ?_⟩
  apply actual_trace_lower G i () (by rw [hd]; exact by change 0<(mind 1).drift.rate (); rw [rate_eq]; norm_num) hs.1
  · rw [hi]
    norm_num [initial,mindTrace]
    linarith
  · intro a ha
    exact hx a ⟨ha.1,ha.2.trans hs.2⟩ i

include hd hi hu hb hbsmall hn in
theorem noisy_prefix_presence {t : ℝ} (ht : t∈Icc (0:ℝ) H)
    (hW : ∀ s∈Icc 0 t,∀ i j,|mindRelation (G.state s) i j|≤ 3)
    (s : ℝ) (hs : s∈Icc 0 t) (i : Fin 2) : actualPresence G i s=1/10 := by
  change G.data.presence (mindTrace (G.state s) i)=1/10
  rw [hd]
  change cap (mindTrace (G.state s) i ())=1/10
  exact ValueWitnesses.NeutralFocus.cap_plateau
    (by linarith [(noisy_prefix_lower G hd hi hu hb hbsmall hn ht hW).2 s hs i])

include hd hi hu hb hbsmall hn in
theorem noisy_prefix_weight {t : ℝ} (ht : t∈Icc (0:ℝ) H)
    (hW : ∀ s∈Icc 0 t,∀ i j,|mindRelation (G.state s) i j|≤ 3)
    (i j : Fin 2) : -2*b≤ mindRelation (G.state t) i j ∧
      mindRelation (G.state t) i j≤ 1+2*b := by
  let w := fun s ↦ mindRelation (G.state s) i j
  let D := fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i,j))
  let M := fun s : ℝ ↦ G.driver s.toNNReal (.inl (i,j))
  have wc : Continuous w := (continuous_apply _).comp G.state.continuous
  have Di : IntervalIntegrable D volume 0 t :=
    physicalGlobal_drift_coordinate_integrable G _ le_rfl ht.1
  have inc (a : ℝ) (ha : a∈Icc 0 t) : w t-w a=(∫ s in a..t,D s)+(M t-M a) :=
    physicalGlobal_increment G (.inl (i,j)) rfl ha.1 ha.2
  have start : w 0=0 := by change mindRelation (G.state 0) i j=0; rw [hi]; rfl
  have hg (s : ℝ) : 0≤ actualGain G s := by
    change 0≤ G.data.gain _
    rw [hd]
    exact ((admitted (by norm_num : (0:ℝ)<1)).gain_positive _
      (fun _ _ ↦ abs_nonneg _)).le
  have herr (s : ℝ) (hs : s∈Icc 0 t) : 94≤ actualError G i s ∧ actualError G i s≤ 208 := by
    have hx (l : Fin 2) : 0≤ mindActivity (G.state s) l ∧ mindActivity (G.state s) l≤ 1 := by
      refine ⟨(G.realPath s).property.1 l,?_⟩
      linarith [noisy_activity_upper G hd hi hn ⟨hs.1,hs.2.trans ht.2⟩ l]
    have hp := abs_le.mp ((safe_inputs (G.state s) (G.input s) (G.pulse s) (hu s)
      (G.pulse_mem s) hx (hW s hs)).1 i)
    have he := Source.drive_bounds (by norm_num : (0:ℝ)≤ 100)
      (by norm_num : (0:ℝ)≤ 1/2) (by norm_num : (0:ℝ)≤ 1/100)
      (by norm_num : (0:ℝ)≤ 1) (by linarith [(hu s i).1] : 0≤ G.input s i)
      (G.pulse_mem s i) (mindValue (G.state s) i)
    change 94≤ G.data.drive _ _ _-_ ∧ G.data.drive _ _ _-_≤ 208
    rw [hd]
    change 94≤ Source.drive 100 (1/2) (1/100) 1 (G.input s i) (G.pulse s i)
      (mindValue (G.state s) i)-(∑ l,mindRelation (G.state s) i l*mindActivity (G.state s) l) ∧
      Source.drive 100 (1/2) (1/100) 1 (G.input s i) (G.pulse s i)
        (mindValue (G.state s) i)-(∑ l,mindRelation (G.state s) i l*mindActivity (G.state s) l)≤ 208
    constructor <;> linarith [(hu s i).1,(hu s i).2]
  have form (s : ℝ) (hs : s∈Icc 0 t) : D s=actualGain G s*
      writerFactor (9999/10000) (1/10) (mindActivity (G.state s) i)
        (actualError G i s) (w s) := by
    rw [show D s=assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i,j)) from rfl,
      actual_writer_drift,noisy_prefix_presence G hd hi hu hb hbsmall hn ht hW s hs j]
    have hβ : G.data.β=9999/10000 := by rw [hd]; exact (activity_eq 1).2.2.2
    rw [hβ]
  have noise (s : ℝ) (hs : s∈Icc 0 t) : |M s|≤ b := hn s ⟨hs.1,hs.2.trans ht.2⟩ _
  constructor
  · have h := noisy_integral_lower (K := 0) ht.1 w D M wc Di inc (by rw [start])
      (fun s hs hw ↦ by
        rw [form s hs]
        apply mul_nonneg (hg s)
        unfold writerFactor
        have hx := (G.realPath s).property.1 i
        have he := (herr s hs).1
        have hp : 0≤ 1/10-w s := by linarith
        positivity) noise
    simpa using h
  · apply noisy_integral_upper ht.1 w D M wc Di inc (by rw [start]; norm_num) _ noise
    intro s hs hw
    rw [form s hs]
    apply mul_nonpos_of_nonneg_of_nonpos (hg s)
    unfold writerFactor
    have hx : 3/50≤ mindActivity (G.state s) i := by
      linarith [(noisy_prefix_lower G hd hi hu hb hbsmall hn ht hW).1 s hs i]
    have he := (herr s hs).2
    have hm := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hw.le)
    nlinarith

include hd hi hu hb hbsmall hn in
/-- Every original coordinate is retained. A bounded-driver event closes
the physical reference enclosure for any finite horizon without adding a cap. -/
theorem noisy_box : ∀ t∈Icc (0:ℝ) H,
    (∀ i j,-2*b≤ mindRelation (G.state t) i j ∧ mindRelation (G.state t) i j≤ 1+2*b) ∧
    (∀ i,2/25-2*b≤ mindActivity (G.state t) i ∧ mindActivity (G.state t) i≤ 9/10+2*b) ∧
    (∀ i,2/25-2*b≤ mindTrace (G.state t) i ()) := by
  have hW := continuous_prefix_barrier (T := H)
    (fun s : ℝ≥0 ↦ fun ij : Fin 2 × Fin 2 ↦ |mindRelation (G.state s) ij.1 ij.2|)
    (fun _ ↦ 3)
    (fun ij ↦ (((continuous_apply _).comp G.state.continuous).comp continuous_subtype_val).abs)
    (fun ij ↦ by rw [show ((0:ℝ≥0):ℝ)=0 from rfl,hi]; norm_num [initial,mindRelation])
    (fun T hTH hp s hs ij ↦ by
      have hw (a : ℝ) (ha : a∈Icc (0:ℝ) (s:ℝ)) (i j : Fin 2) :
          |mindRelation (G.state a) i j|≤ 3 :=
        hp ⟨a,ha.1⟩ (show (⟨a,ha.1⟩:ℝ≥0)≤ T from ha.2.trans (show (s:ℝ)≤ T from hs)) (i,j)
      have h := noisy_prefix_weight G hd hi hu hb hbsmall hn
        ⟨s.coe_nonneg,show (s:ℝ)≤ H from (show (s:ℝ)≤ T from hs).trans hTH⟩ hw ij.1 ij.2
      rw [abs_lt]
      constructor <;> linarith [h.1,h.2])
  intro t ht
  have allW (a : ℝ) (ha : a∈Icc 0 t) (i j : Fin 2) : |mindRelation (G.state a) i j|≤ 3 :=
    (hW ⟨a,ha.1⟩ (ha.2.trans ht.2) (i,j)).le
  exact ⟨fun i j ↦ noisy_prefix_weight G hd hi hu hb hbsmall hn ht allW i j,
    fun i ↦ ⟨(noisy_prefix_lower G hd hi hu hb hbsmall hn ht allW).1 t ⟨ht.1,le_rfl⟩ i,
      noisy_activity_upper G hd hi hn ht i⟩,
    fun i ↦ (noisy_prefix_lower G hd hi hu hb hbsmall hn ht allW).2 t ⟨ht.1,le_rfl⟩ i⟩

end
end MindFormal.A595Carried.Cycle
