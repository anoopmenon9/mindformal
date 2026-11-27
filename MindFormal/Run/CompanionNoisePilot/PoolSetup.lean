import MindFormal.Run.CompanionNoisePilot.OneSetup
import MindFormal.Equations.CompanionNoisePilot.Calendar
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

def poolReads : PhysicalNativeReads 2 2 Unit where
  attention := ⟨fun z ↦ z.val.1, by fun_prop⟩
  output := pilotScore
  outputs _ := true
  awarenessBar := 1 / 20
  attentionBar := 1 / 2
  actionBar := 3 / 5

def poolStart : PhysicalState 2 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl (i,j) => if i = 1 ∧ j = 0 then 1 else 0
    | .inr (.inl i) => if i = 0 then 3 / 4 else 0
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr (i,_))) => if i = 0 then 3 / 4 else 0,
    by
      constructor
      · intro i; simp only [mindActivity]; split_ifs <;> norm_num
      · intro i l; simp only [mindTrace]; split_ifs <;> norm_num⟩

/-- The declared fixed-gain, zero-world two-content protocol. No actual
target, event, successful seed, pulse or box bound is supplied. -/
structure PoolSetup (G : PhysicalGlobalData 2 2 Unit Unit) (a : ℝ) : Prop where
  gain : 9 ≤ a
  data : G.data = pilotData 0 a (1 / 1000000) (1 / 1000) (1 / 10)
    (by norm_num) (by norm_num)
  input : ∀ t, G.input t = 0
  start : G.state 0 = poolStart.val
  reads : G.reads = poolReads
  focus_pause : G.pause true = 1 / 4
  action_pause : G.pause false = 1 / 5

def PoolTube (G : PhysicalGlobalData 2 2 Unit Unit) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ i, |G.driver t.toNNReal (.inr (.inl i))| ≤ 1 / 1000) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, |G.driver t.toNNReal (.inl (i,j))| ≤ 1 / 1000) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, ∀ i h,
    |G.driver t.toNNReal (.inr (.inr (.inl (i,h,()))))| ≤ 1 / 1000)

variable {G : PhysicalGlobalData 2 2 Unit Unit} {a : ℝ}

theorem PoolSetup.activity_upper (P : PoolSetup G a) (hξ : PoolTube G)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 2) :
    0 ≤ mindActivity (G.state t) i ∧ mindActivity (G.state t) i ≤ 451 / 500 := by
  have h1 := G.activity_near_targetConv i (fun s hs ↦ hξ.1 s hs i) t ht
  have hx0 : mindActivity (G.state 0) i ≤ 3 / 4 := by
    rw [P.start]
    fin_cases i <;> norm_num [poolStart, mindActivity]
  have hm : max (mindActivity (G.state 0) i) (1 - G.data.activity.g) ≤ 9 / 10 := by
    rw [P.data]
    exact max_le (hx0.trans (by norm_num)) (by norm_num [pilotData, pilotActivity])
  have h2 := (G.targetConv_le i ht.1).trans hm
  exact ⟨(G.realPath t).property.1 _, by linarith [(abs_le.mp h1).2]⟩

theorem PoolSetup.trace_upper (P : PoolSetup G a) (hξ : PoolTube G)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 2) :
    0 ≤ mindTrace (G.state t) i () ∧ mindTrace (G.state t) i () ≤ 451 / 500 := by
  refine ⟨(G.realPath t).property.2 i (), G.trace_le ht.1 le_rfl ?_ ?_ i ()⟩
  · intro j l
    rw [P.start]
    fin_cases j <;> norm_num [poolStart, mindTrace]
  · intro s hs j
    exact (P.activity_upper hξ ⟨hs.1, hs.2.trans ht.2⟩ j).2

theorem PoolSetup.trace_coordinate_upper (P : PoolSetup G a) {t X : ℝ} (ht : 0 ≤ t)
    (i : Fin 2) (h0 : mindTrace (G.state 0) i () ≤ X)
    (hx : ∀ s ∈ Icc (0 : ℝ) t, mindActivity (G.state s) i ≤ X) :
    mindTrace (G.state t) i () ≤ X := by
  have he : mindTrace (G.state t) i () =
      expConv 1 (mindTrace (G.state 0) i ()) (fun s ↦ mindActivity (G.state s) i) t := by
    rw [A595Carried.actual_trace_convolution G i () ht, P.data]
    simp only [pilotData]
    rw [expConv_eq]
  rw [he]
  have hb := expConv_bounds (by norm_num : (0 : ℝ) < 1) ht
    ((G.realPath 0).property.2 i ())
    (((continuous_apply _).comp G.state.continuous).intervalIntegrable 0 t)
    (fun s _ ↦ (G.realPath s).property.1 i) hx
  exact hb.2.trans (max_le h0 le_rfl)

theorem PoolSetup.focus_guard (P : PoolSetup G a) (t : ℝ) (i : Fin 2) :
    G.reads.guards true (G.realPath t) i =
      min (mindActivity (G.state t) i - 1 / 20) (mindActivity (G.state t) i - 1 / 2) := by
  rw [P.reads]; rfl

theorem PoolSetup.focus_prefix (P : PoolSetup G a) {T : ℝ} (hT : T ≤ 1)
    (hx : ∀ s ∈ Icc (0 : ℝ) T, 7 / 10 ≤ mindActivity (G.state s) 0)
    (hj : ∀ s ∈ Icc (0 : ℝ) T, mindActivity (G.state s) 1 ≤ 3 / 1000) :
    ∀ s ∈ Icc (0 : ℝ) T, G.pulse s 0 = 1 ∧ G.pulse s 1 = 0 := by
  intro s hs
  have hq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      0 ≤ G.reads.guards true (G.realPath t) 0 := by
    rw [P.focus_guard]
    exact le_min (by linarith [hx t ht]) (by linarith [hx t ht])
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (j : Fin 2) (hne : j ≠ 0) :
      G.reads.guards true (G.realPath t) j < 0 := by
    have he : j = 1 := by fin_cases j <;> simp_all
    rw [he, P.focus_guard]
    exact (min_le_left _ _).trans_lt (by linarith [hj t ht])
  have hp := native_calendar_pulse (G.native 1 true) hT 0 hq hr hs
  rw [physicalGlobal_native_focus_field G 1 s ⟨hs.1, hs.2.trans hT⟩ 0,
    physicalGlobal_native_focus_field G 1 s ⟨hs.1, hs.2.trans hT⟩ 1]
  exact ⟨hp.1, hp.2 1 (by decide)⟩

end
end MindFormal.CompanionNoisePilot
