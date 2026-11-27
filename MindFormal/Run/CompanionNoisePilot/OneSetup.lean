import MindFormal.Run.CompanionNoisePilot.OneValues
import MindFormal.Equations.CompanionNoisePilot.OneClock
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

def pilotScore : C(NativeReadState 2 Unit, ℝ) :=
  ⟨fun z ↦ z.val.1 + z.val.2 0 () - z.val.2 1 (), by fun_prop⟩

def pilotReads (N : ℕ) (α ι ω : ℝ) : PhysicalNativeReads N 2 Unit where
  attention := pilotScore
  output := pilotScore
  outputs _ := true
  awarenessBar := α
  attentionBar := ι
  actionBar := ω

/-- Primitive one-content pilot parameters. G is the native path
constructed from PhysicalGlobalData; this structure supplies no target,
margin, equality of paired paths, pulse or event record. -/
structure OneSetup (G : PhysicalGlobalData 1 2 Unit Unit) (a m γ : ℝ) : Prop where
  a_pos : 0 < a
  a_le : a ≤ 1 / 100
  m_pos : 0 < m
  m_le : m ≤ 1 / 100
  γ_pos : 0 < γ
  γ_le : γ ≤ 1 / 1000
  data : G.data = pilotData 0 a m γ (1 / 5) (by norm_num) (by norm_num)
  input : ∀ t, G.input t = 0
  activity : mindActivity (G.state 0) 0 = 3 / 5
  trace : mindTrace (G.state 0) 0 () = 3 / 5
  relation : mindRelation (G.state 0) 0 0 = 0
  reads : G.reads = pilotReads 1 (1 / 20) (1 / 2) (11 / 20)
  focus_pause : G.pause true = 1
  action_pause : G.pause false = 3 / 10

def OneTube (G : PhysicalGlobalData 1 2 Unit Unit) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 2, |G.driver t.toNNReal (.inr (.inl 0))| ≤ 1 / 1000) ∧
  (∀ t ∈ Icc (0 : ℝ) 2, |G.driver t.toNNReal (.inl (0, 0))| ≤ 1 / 1000) ∧
  (∀ t ∈ Icc (0 : ℝ) 2, ∀ h : Fin 2,
    |G.driver t.toNNReal (.inr (.inr (.inl (0, h, ()))))| ≤ 1 / 1000)

def oneScore (G : PhysicalGlobalData 1 2 Unit Unit) (t : ℝ) : ℝ :=
  mindActivity (G.state t) 0 + mindValue (G.state t) 0 0 () - mindValue (G.state t) 0 1 ()

variable {G : PhysicalGlobalData 1 2 Unit Unit} {a m γ : ℝ}

theorem OneSetup.zero_target (P : OneSetup G a m γ) (hξ : OneTube G) :
    ∀ t ∈ Icc (0 : ℝ) 2, G.target 0 t = 0 :=
  (one_native_zero_target G P.a_pos P.a_le P.m_pos P.m_le P.γ_pos P.γ_le
    P.data P.input P.activity P.trace P.relation hξ.1 hξ.2.1).2

theorem OneSetup.filters (P : OneSetup G a m γ) (hξ : OneTube G) :
    (∀ t ∈ Icc (0 : ℝ) 2,
      |mindActivity (G.state t) 0 - 3 / 5 * Real.exp (-t)| ≤ 1 / 500) ∧
    (∀ t ∈ Icc (0 : ℝ) 2,
      |mindTrace (G.state t) 0 () - 3 / 5 * (1 + t) * Real.exp (-t)| ≤ 1 / 500) :=
  one_zero_filter G (by rw [P.data]; rfl) (by rw [P.data]; rfl)
    P.activity P.trace hξ.1 (P.zero_target hξ)

theorem OneSetup.positive (P : OneSetup G a m γ) (hξ : OneTube G)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
    0 < mindActivity (G.state t) 0 ∧ 0 < mindTrace (G.state t) 0 () := by
  have hb := one_damping_bounds ht ((P.filters hξ).1 t ht) ((P.filters hξ).2 t ht)
  exact ⟨hb.1, hb.2.1⟩

theorem OneSetup.value_filter (P : OneSetup G a m γ) (hξ : OneTube G) :
    ∀ t ∈ Icc (0 : ℝ) 2, ∀ h : Fin 2,
      |mindValue (G.state t) 0 h () -
        doseRetention (oneValueLoss G) t * mindValue (G.state 0) 0 h ()| ≤ 1 / 500 :=
  one_native_value_filter G P.data P.input (P.filters hξ).1 (P.filters hξ).2 hξ.2.2

theorem OneSetup.retention (P : OneSetup G a m γ) (hξ : OneTube G) :
    ∀ t ∈ Icc (0 : ℝ) 2,
      Real.exp (-(11 / 10) * t) ≤ doseRetention (oneValueLoss G) t ∧
        doseRetention (oneValueLoss G) t ≤ 1 :=
  one_native_value_retention G (P.filters hξ).1 (P.filters hξ).2

theorem OneSetup.guards_focus (P : OneSetup G a m γ) (t : ℝ) :
    G.reads.guards true (G.realPath t) 0 =
      min (mindActivity (G.state t) 0 - 1 / 20) (oneScore G t - 1 / 2) := by
  rw [P.reads]
  rfl

theorem OneSetup.guards_action (P : OneSetup G a m γ) (t : ℝ) :
    G.reads.guards false (G.realPath t) 0 = oneScore G t - 11 / 20 := by
  rw [P.reads]
  rfl

end
end MindFormal.CompanionNoisePilot
