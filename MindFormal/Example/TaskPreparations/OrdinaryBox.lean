import MindFormal.Example.TaskPreparations.OrdinaryBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

/-! A constructed OwnBox for MT18.1's ordinary queries. The full state caps
are consequences of OwnBox.event; only primitive preparation and stream data
enter the constructor. The fast learner is treated separately. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def innovationLoading {N : ℕ} : Coord N → ℝ
  | .inr (.inr (.inr _)) => 0
  | _ => tiny^2

theorem corridor_caps {N : ℕ} (s0 : PhysicalState N 2 Unit Unit)
    (hW0 : ∀ i j, |mindRelation s0.val i j| ≤ 200)
    (hv0 : ∀ i b, mindValue s0.val i b () = 0)
    (s : MindState (Fin N) 2 Unit Unit)
    (hs : InCorridorBox s0.val 2 2 (200000 * tiny) (2001 * tiny) s) :
    (∀ i j, |mindRelation s i j| ≤ 300) ∧
      (∀ i b, |mindValue s i b ()| ≤ 2) := by
  refine ⟨?_, ?_⟩
  · intro i j
    have he : mindRelation s i j = (mindRelation s i j-mindRelation s0.val i j)+
        mindRelation s0.val i j := by ring
    rw [he]
    have ha := (abs_add_le _ _).trans (add_le_add (hs.2.2.1 i j) (hW0 i j))
    have hb : 200000*tiny < 100 := by norm_num [tiny]
    linarith
  · intro i b
    have hv := hs.2.2.2 i b ()
    rw [hv0, sub_zero] at hv
    have he : 2001*tiny < 2 := by norm_num [tiny]
    linarith

/-- Reuses the original OwnBox with all histories and all binary focus modes.
The explicit instance/start equalities are primitive preparation data. -/
def ordinaryBox {core : ℕ} (hN : core + 2 ≤ 10)
    (W : Fin (core + 2) → Fin (core + 2) → ℚ)
    (x r : Fin (core + 2) → ℚ) (bar pause : ℚ) (outputs : Fin (core + 2) → Bool)
    (hD : (data core W 0 x r tinyQ (2 * tinyQ) bar pause outputs).Admissible)
    (hW0 : ∀ i j, |(W i j : ℝ)| ≤ 200)
    (hx0 : ∀ i, (x i : ℝ) ≤ 1) (hr0 : ∀ i, (r i : ℝ) ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω]
    (E : StateExperiment Ω (core + 2) 2 Unit Unit (Coord (core + 2)))
    (hmind : E.mind = mind (data core W 0 x r tinyQ (2 * tinyQ) bar pause outputs) hD)
    (hstart : ∀ ω, (E.start.state ω).val =
      fun c ↦ ((data core W 0 x r tinyQ (2 * tinyQ) bar pause outputs).start c : ℝ))
    (hinput : ∀ ω h, ChronologicalHistory h → ∀ t ∈ Icc (0 : ℝ) 10,
      (∀ i, strictPastInput E.world.world t h ω i ∈ Icc (0 : ℝ) 100) ∧
      (∀ b, |E.mind.drift.reward (strictPastInput E.world.world t h ω) b| ≤ 2)) :
    OwnBox E 10 := by
  have htiny := tiny_pos
  let D := data core W 0 x r tinyQ (2*tinyQ) bar pause outputs
  have hc (s0 : PhysicalState (core+2) 2 Unit Unit)
      (hs0 : s0.val = fun c ↦ (D.start c : ℝ))
      (s : MindState (Fin (core+2)) 2 Unit Unit)
      (hs : InCorridorBox s0.val 2 2 (200000*tiny) (2001*tiny) s)
      (u q : Fin (core+2) → ℝ)
      (hu : (∀ i, u i ∈ Icc (0:ℝ) 100) ∧ (∀ b, |E.mind.drift.reward u b| ≤ 2))
      (hq : ∀ i, q i ∈ ({0,1}:Set ℝ)) :
      (∀ i j, |assembledDrift E.mind.drift u q s (.inl (i,j))| ≤ 13000*tiny) ∧
      (∀ i b, |assembledDrift E.mind.drift u q s (.inr (.inr (.inl (i,b,()))))| ≤ 180*tiny) := by
    have hw : ∀ i j, |mindRelation s0.val i j| ≤ 200 := by
      intro i j
      rw [hs0]
      exact hW0 i j
    have hv : ∀ i b, mindValue s0.val i b () = 0 := by
      intro i b
      rw [hs0]
      norm_num [mindValue, D, data]
    obtain ⟨hw',hv'⟩ := corridor_caps s0 hw hv s hs
    rw [hmind]
    exact ordinary_coefficients hN W x r bar pause outputs hD s u q hs.1
      (fun i ↦ hs.2.1 i ()) hw' hv' hu.1 hq (by simpa only [hmind] using hu.2)
  refine {
    starts := {s0 | s0.val = fun c ↦ (D.start c : ℝ)}
    inputs := {u | (∀ i, u i ∈ Icc (0:ℝ) 100) ∧ (∀ b, |E.mind.drift.reward u b| ≤ 2)}
    X := 2
    Xr := 2
    ρW := 200000*tiny
    ρv := 2001*tiny
    KW := 13000*tiny
    Kv := 180*tiny
    ϖx := tiny
    ϖW := tiny
    ϖv := tiny
    lam := tiny
    allowance := fun _ ↦ tiny
    loading := innovationLoading
    allowance_pos := fun _ ↦ tiny_pos
    allowance_x := fun _ ↦ le_rfl
    allowance_W := fun _ _ ↦ le_rfl
    allowance_v := fun _ _ _ ↦ le_rfl
    trace_cap := le_rfl
    trace_start := ?_
    rate_cap := ?_
    KW_nonneg := by positivity
    Kv_nonneg := by positivity
    relation_cap := fun s0 hs0 s hs u q _ hu hq ↦ (hc s0 hs0 s hs u q hu hq).1
    value_cap := fun s0 hs0 s hs u q _ hu hq i b τ ↦ by
      cases τ
      exact (hc s0 hs0 s hs u q hu hq).2 i b
    loading_cap := ?_
    close_W := ?_
    close_v := ?_
    close_x := ?_
    stream := univ
    stream_measurable := MeasurableSet.univ
    failure := 0
    stream_mass := by let := E.ground.probability; simp
    start_mem := fun ω _ ↦ hstart ω
    world_mem := fun ω _ h hh t ht ↦ hinput ω h hh t ht }
  · intro s0 hs0 i l
    rw [show s0.val = fun c ↦ (D.start c : ℝ) from hs0]
    change (r i : ℝ) ≤ 2
    linarith [hr0 i]
  · intro l
    cases l
    rw [hmind]
    exact tinyQ_cast.le
  · intro s0 hs0 s hphys hs u q hu hmem hq c
    rw [hmind]
    rcases c with c | (c | (c | c))
    · exact table_amplitude W 0 x r tinyQ (2*tinyQ) bar pause outputs hD _ _
    · exact table_amplitude W 0 x r tinyQ (2*tinyQ) bar pause outputs hD _ _
    · exact table_amplitude W 0 x r tinyQ (2*tinyQ) bar pause outputs hD _ _
    · simp [innovationLoading, mind, RationalMind.toInstance, data]
  · norm_num
    nlinarith [tiny_pos]
  · norm_num
    nlinarith [tiny_pos]
  · intro s0 hs0 i
    rw [show s0.val = fun c ↦ (D.start c : ℝ) from hs0, hmind]
    have hg : (mind (data core W 0 x r tinyQ (2*tinyQ) bar pause outputs) hD).drift.activity.g =
        (1/100 : ℝ) := by
      norm_num [mind, EquationInstance.drift, RationalMind.toInstance, data]
    rw [hg]
    change max (x i : ℝ) (1-(1/100)) + 2*tiny ≤ 2
    have he : 2*tiny < 1 := by norm_num [tiny]
    have hm : max (x i : ℝ) (1-(1/100)) ≤ 1 := max_le (hx0 i) (by norm_num)
    linarith

end
end MindFormal.TaskPreparations
