import MindFormal.Example.PageReductions.FlatRun
import MindFormal.Example.PageReductions.FlatBounds
import MindFormal.Tools.StepConvolution
import MindFormal.Run.NativeHeldFocus
set_option linter.style.header false

/-! Native quietness and original coefficient perturbations, for the old
flat-gain scalar family. -/
namespace MindFormal.PageReductions.Flat
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters N) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

/-- The ceiling comes from the bounded normalized target and actual noise. -/
theorem activity_trace_caps {t b X : ℝ} (hb : 0 ≤ b)
    (hX : 1 - P.activity.g + 2 * b ≤ X)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ s ∈ Icc 0 t, ∀ i,
      (0 ≤ mindActivity ((G).state s) i ∧ mindActivity ((G).state s) i ≤ X) ∧
      (0 ≤ mindTrace ((G).state s) i () ∧ mindTrace ((G).state s) i () ≤ X) := by
  have hstart : (G).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hx : ∀ s ∈ Icc 0 t, ∀ i, mindActivity ((G).state s) i ≤ X := by
    intro s hs i
    have hn := (G).activity_near_targetConv i (fun r hr ↦ hnoise r hr i) s hs
    have hc := (G).targetConv_le i hs.1
    change (G).targetConv i s ≤ max (mindActivity ((G).state 0) i) (1-P.activity.g) at hc
    rw [hstart, show mindActivity (0 : MindState (Fin N) 1 Unit Unit) i = 0 from rfl,
      max_eq_right (by linarith [P.activity.g_lt_one] : (0 : ℝ) ≤ 1-P.activity.g)] at hc
    linarith [(abs_le.mp hn).2]
  intro s hs i
  exact ⟨⟨((G).realPath s).property.1 i, hx s hs i⟩,
    ⟨((G).realPath s).property.2 i (), (G).trace_le hs.1 le_rfl
      (fun j l ↦ by rw [hstart]; exact hX0)
      (fun r hr ↦ hx r ⟨hr.1, hr.2.trans hs.2⟩) i ()⟩⟩

/-- The native focus race is quiet on the derived activity tube. -/
theorem quiet_pulse {t b X : ℝ} (hb : 0 ≤ b)
    (hX : 1 - P.activity.g + 2 * b ≤ X) (hbar : X < P.attention)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ s ∈ Icc 0 t, (G).pulse s = 0 := by
  have hcaps := activity_trace_caps P B hB H W ω hb hX hnoise
  intro s hs
  have he : ∀ k, (((G).native s true).search k).event = none := by
    intro k
    cases hh : (((G).native s true).search k).event with
    | none => rfl
    | some p =>
      have ha := (((G).native s true).search k).attained p.1 p.2 hh
      have h0 := native_event_time_lower ((G).native s true) k p.1 p.2 hh
      have ht0 : 0 ≤ p.1 := (mul_nonneg (Nat.cast_nonneg _) ((G).pause_pos true).le).trans h0
      have hc := (hcaps p.1 ⟨ht0, ha.2.1.trans hs.2⟩ p.2).1.2
      have hg : (mind P).reads.guards true ((G).realPath p.1) p.2 < 0 := by
        change min (_ - P.awareness) (mindActivity ((G).state p.1) p.2 - P.attention) < 0
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      exact False.elim (not_lt_of_ge ha.2.2 hg)
  exact native_schedule_quiet_pulse ((G).native s true) he s

/-- Both native races are silent below their respective original read bars. -/
theorem quiet_events {t b X : ℝ} (hb : 0 ≤ b)
    (hX : 1 - P.activity.g + 2 * b ≤ X) (hatt : X < P.attention) (hact : X < P.action)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ s ∈ Icc 0 t, ∀ mode k, (((G).native s mode).search k).event = none := by
  have hc := activity_trace_caps P B hB H W ω hb hX hnoise
  intro s hs mode
  apply native_schedule_quiet
  intro r hr _ i
  have hx := (hc r ⟨hr.1, hr.2.trans hs.2⟩ i).1.2
  cases mode with
  | false =>
    change (if P.outputs i then mindActivity ((G).state r) i-P.action else -1) < 0
    split_ifs <;> linarith
  | true =>
    change min (_-P.awareness) (mindActivity ((G).state r) i-P.attention) < 0
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

/-- Exact old TR target perturbation: the residue and actual pulse are zero. -/
theorem quiet_target_bound (P : Parameters N) (hres : P.residue = 0)
    (z : MindState (Fin N) 1 Unit Unit) (u : Fin N → ℝ) {Kw X : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ X)
    (hW : ∀ i j, |mindRelation z i j| ≤ Kw) (hu : 0 ≤ u) (i : Fin N) :
    |normalizedTarget P.activity.σ P.activity.g
        (assembledInputs (canonicalPresenceData (mind P).drift) u 0 z) i -
      normalizedTarget P.activity.σ P.activity.g u i| ≤
        (N+1)*N*Kw*X/P.activity.σ := by
  let J := assembledInputs (canonicalPresenceData (mind P).drift) u 0 z
  have hp (j : Fin N) : |J j-u j| ≤ N*Kw*X := by
    have hh := abs_max_sub_max_le_abs
      (corridorRaw (canonicalPresenceData (mind P).drift) u 0 z j) (u j) 0
    rw [max_eq_left (show (0 : ℝ) ≤ u j from hu j)] at hh
    refine hh.trans ?_
    change |u j+P.focus*0+P.residue*mindTrace z j ()+
      ∑ k, mindRelation z j k*mindActivity z k-u j| ≤ _
    simp only [hres, mul_zero, zero_mul, add_zero, add_sub_cancel_left]
    exact prediction_bound z (fun k ↦ by rw [abs_of_nonneg (hz.1 k)]; exact hx k) j (hW j)
  have hraw : 0 ≤ N*Kw*X := (abs_nonneg _).trans (hp i)
  have hl := normalizedTarget_lipschitz (g := P.activity.g) P.activity.σ_pos J u
    (fun j ↦ le_max_right _ _) hu i
  have hsum : (∑ j, |J j-u j|) ≤ N*(N*Kw*X) := by
    simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hp j)
  have hs := P.activity.σ_pos
  refine hl.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_)
  calc
    _ = (N / P.activity.σ) * (N*Kw*X) := by ring
    _ ≤ ((N+1) / P.activity.σ) * (N*Kw*X) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) hs.le) hraw
    _ = _ := by ring

end
end MindFormal.PageReductions.Flat
