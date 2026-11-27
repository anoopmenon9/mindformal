import MindFormal.Run.CountableContinuationRepair.SharpGauge
import MindFormal.Run.CountableContinuationRepair.ZeroRows
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableContinuationRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration CountableScopeRepair
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

structure SharpRealization (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (ω : Ω) where
  path : SharpPath (N a) (n a) (V a) (Λ a)
  data : path.data = (E.observed.member a).drift
  state : ∀ t, path.state t = E.observed.path a t.toNNReal ω
  input : ∀ t, path.input t = E.observed.input t.toNNReal ω a
  mode : ∀ t, path.pulse t = E.observed.rawMode t.toNNReal ω a
  innovation : ∀ t c, path.driver t c = CompleteProjection.coordinateInnovation E a c t ω

theorem sharp_realization (C : SharpControl E a H) : ∀ᵐ ω ∂μ, Nonempty (SharpRealization E a ω) := by
  filter_upwards [sharp_native E a C.floor] with ω ⟨P, hd, hs, hi, hm, hn⟩
  exact ⟨⟨P, hd, hs, hi, hm, hn⟩⟩

namespace SharpControl
variable (C : SharpControl E a H) {ω : Ω} (R : SharpRealization E a ω)

include R in
theorem initial_gauge (hω : ω ∈ C.enclosure) : ‖C.gauge 0 ω‖ < 1 := by
  have hstart : R.path.state 0 = E.observed.path a 0 ω := by simpa only [Real.toNNReal_zero] using R.state 0
  apply sharpGauge_lt C.X_pos C.ρW_pos C.ρv_pos _ _
    (by simpa only [hstart] using R.path.physical 0)
  · intro i
    have hb := C.bx_nonneg
    have hh := C.activity_close ω hω i
    linarith [le_max_left (mindActivity (E.observed.path a 0 ω) i) (1-(E.observed.member a).activity.g)]
  · intro i j
    simpa only [sub_self, abs_zero] using C.ρW_pos
  · intro i b t
    simpa only [sub_self, abs_zero] using C.ρv_pos

include R in
/-- Before the artificial exit, D4 supplies the trace bound needed by the
local row hypothesis. The trace face may be touched without stopping. -/
theorem prefix_box (hω : ω ∈ C.enclosure) (t : ℝ≥0)
    (ht : (t : WithTop ℝ≥0) ≤ exitTime C.gauge 1 ω) :
    InCorridorBox (E.observed.path a 0 ω) C.X C.Xr C.ρW C.ρv (E.observed.path a t ω) := by
  have hstart : R.path.state 0 = E.observed.path a 0 ω := by simpa only [Real.toNNReal_zero] using R.state 0
  have hprefix (s : ℝ≥0) (hs : s ≤ t) : ‖C.gauge s ω‖ ≤ 1 := by
    by_cases hz : s = 0
    · simpa only [hz] using (C.initial_gauge R hω).le
    · exact norm_le_of_le_exitTime (C.gauge_continuous ω) (pos_iff_ne_zero.mpr hz)
        ((WithTop.coe_le_coe.mpr hs).trans ht)
  have hb := sharpGauge_le C.X_pos C.ρW_pos C.ρv_pos _ _ (hprefix t le_rfl)
  have htr := R.path.trace_le t.coe_nonneg C.trace_box
    (by simpa only [hstart] using C.trace_start ω hω) (by
      intro s hs i
      rw [R.state s]
      exact (sharpGauge_le C.X_pos C.ρW_pos C.ρv_pos _ _
        (hprefix s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2))).1 i)
  have hp : PhysicalMindState (E.observed.path a t ω) := by
    simpa only [R.state, Real.toNNReal_coe] using R.path.physical t
  refine ⟨fun i ↦ ⟨hp.1 i, hb.1 i⟩, fun i l ↦ ⟨hp.2 i l, ?_⟩, hb.2.1, hb.2.2⟩
  simpa only [R.state, Real.toNNReal_coe] using htr i l

include R in
/-- The original stopped innovations and full II/III bounds exclude a
first exit; activity uses RP5's constant two, traces use D4. -/
theorem close_on_noise (hω : ω ∈ C.enclosure)
    (noise : ∀ c (t : ℝ≥0), t ≤ H →
      |CompleteProjection.coordinateInnovation E a c
        (stopTime (exitTime C.gauge 1 ω) t) ω| ≤ C.allowance c) :
    (H : WithTop ℝ≥0) < exitTime C.gauge 1 ω ∧
    (∀ c (t : ℝ≥0), t ≤ H →
      |CompleteProjection.coordinateInnovation E a c t ω| ≤ C.allowance c) := by
  let τ := exitTime C.gauge 1 ω
  have hstart : R.path.state 0 = E.observed.path a 0 ω := by simpa only [Real.toNNReal_zero] using R.state 0
  have hbounded (T : ℝ≥0) (hTH : T ≤ H) (hT : (T : WithTop ℝ≥0) ≤ τ) :
      ‖C.gauge T ω‖ < 1 := by
    have hn (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) (c) :
        |R.path.driver s.toNNReal c| ≤ C.allowance c := by
      rw [R.innovation]
      have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
      have hh := noise c s.toNNReal (hsT.trans hTH)
      have htau := (WithTop.coe_le_coe.mpr hsT).trans hT
      change (s.toNNReal : WithTop ℝ≥0) ≤ exitTime C.gauge 1 ω at htau
      rw [stopTime_of_le htau] at hh
      exact hh
    have hb := R.path.box_closure (H := (H : ℝ)) (t1 := (T : ℝ)) (by exact_mod_cast hTH)
      C.trace_box (by simpa only [hstart] using C.trace_start ω hω)
      (by rw [R.data]; exact C.rate) C.KW_nonneg C.Kv_nonneg
      (by
        intro s hs
        rw [R.input]
        exact C.input ω hω _ ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hTH))
      (by simpa only [R.data, hstart] using C.relation_writer ω hω)
      (by simpa only [R.data, hstart] using C.value_writer ω hω)
      (fun s hs i ↦ (hn s hs _).trans (C.activity_allowance i))
      (fun s hs i j ↦ (hn s hs _).trans (C.relation_allowance i j))
      (fun s hs i b v ↦ (hn s hs _).trans (C.value_allowance i b v))
      C.relation_close C.value_close
      (by rw [R.data, hstart]; exact fun i ↦ (C.activity_close ω hω i).le)
    have hbt := hb T ⟨T.coe_nonneg, le_rfl⟩
    have hstate : R.path.state T = E.observed.path a T ω := by
      simpa only [Real.toNNReal_coe] using R.state T
    apply sharpGauge_lt C.X_pos C.ρW_pos C.ρv_pos _ _
      (by simpa only [hstate] using R.path.physical T)
    · intro i
      have hhi := hbt.2.1 i
      rw [hstart, R.data, hstate] at hhi
      exact hhi.trans_lt (C.activity_close ω hω i)
    · intro i j
      have hhi := hbt.2.2.1 i j
      rw [hstart, hstate] at hhi
      exact hhi.trans_lt ((add_le_add (mul_le_mul_of_nonneg_left
        (show (T : ℝ) ≤ H by exact_mod_cast hTH) C.KW_nonneg) (le_refl _)).trans_lt C.relation_close)
    · intro i b v
      have hhi := hbt.2.2.2.1 i b v
      rw [hstart, hstate] at hhi
      exact hhi.trans_lt ((add_le_add (mul_le_mul_of_nonneg_left
        (show (T : ℝ) ≤ H by exact_mod_cast hTH) C.Kv_nonneg) (le_refl _)).trans_lt C.value_close)
  have hex : (H : WithTop ℝ≥0) < τ := by
    apply lt_of_not_ge
    intro hτH
    cases hτ : τ with
    | top => exact (WithTop.coe_lt_top H).not_ge (hτ ▸ hτH)
    | coe u =>
      have huH : u ≤ H := WithTop.coe_le_coe.mp (by simpa only [hτ] using hτH)
      obtain ⟨s, hsu, hs⟩ := (exitTime_le_iff (C.gauge_continuous ω) u).mp
        (show τ ≤ (u : WithTop ℝ≥0) by rw [hτ])
      have hus : u ≤ s := by
        have hh := (exitTime_le_iff (C.gauge_continuous ω) s).mpr ⟨s, le_rfl, hs⟩
        change τ ≤ (s : WithTop ℝ≥0) at hh
        exact WithTop.coe_le_coe.mp (by simpa only [hτ] using hh)
      have heq := le_antisymm hsu hus
      subst s
      exact (not_lt_of_ge hs) (hbounded u huH (by rw [hτ]))
  refine ⟨hex, ?_⟩
  intro c t ht
  have hh := noise c t ht
  have htt := (WithTop.coe_le_coe.mpr ht).trans hex.le
  rw [stopTime_of_le htt] at hh
  exact hh


def failure : ℝ := min 1 (C.ε + ∑ c, rowPrice (C.allowance c) (C.rowBound c ^ 2 * (H : ℝ)))

/-- RP6–7's native event. Bounds are local on the coefficient box; both
the original bracket cap and removal of the box stop are conclusions. -/
theorem certificate [Countable J] : ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ C.enclosure ∧
    1 - C.failure ≤ μ.real good ∧ ∀ ω ∈ good,
      ∃ _R : SharpRealization E a ω,
        (H : WithTop ℝ≥0) < exitTime C.gauge 1 ω ∧
        (∀ t ≤ H, InCorridorBox (E.observed.path a 0 ω) C.X C.Xr C.ρW C.ρv (E.observed.path a t ω)) ∧
        ∀ c (t : ℝ≥0), t ≤ H →
          |CompleteProjection.coordinateInnovation E a c t ω| ≤ C.allowance c := by
  obtain ⟨cap, hcm, hce, hcq, hcp⟩ := finite_certificate_event μ C.enclosure C.measurable C.mass
    (I := Fin 0) (fun _ ↦ ∅) (fun _ ↦ (0 : ℝ)) (fun i ↦ Fin.elim0 i) (sharp_realization C)
  have hcap : 1 - C.ε ≤ μ.real cap := by
    have hh : 1 - min 1 C.ε ≤ μ.real cap := by simpa using hcp
    exact (sub_le_sub_left (min_le_right 1 C.ε) 1).trans hh
  let τ := exitTime C.gauge 1
  have hτ := isStoppingTime_exitTime C.gauge_adapted C.gauge_continuous 1
  obtain ⟨good, hgm, hgc, hmass, hg⟩ := battery_before_closed E a H τ hτ C.allowance C.rowBound
    C.allowance_nonneg C.allowance_zero cap hcm hcap (by
      intro ω hω t ht hstop c
      let R := Classical.choice (hcq ω hω).1
      exact C.row ω (hce hω) t ht (C.prefix_box R (hce hω) t hstop) c)
    (Q := fun _ ↦ True) (Filter.Eventually.of_forall fun _ ↦ trivial)
  refine ⟨good, hgm, hgc.trans hce, hmass, ?_⟩
  intro ω hω
  let R := Classical.choice (hcq ω (hgc hω)).1
  obtain ⟨he, hn⟩ := C.close_on_noise R (hce (hgc hω)) (hg ω hω).2
  refine ⟨R, he, ?_, hn⟩
  intro t ht
  exact C.prefix_box R (hce (hgc hω)) t ((WithTop.coe_le_coe.mpr ht).trans he.le)

end SharpControl
end
end MindFormal.CountableContinuationRepair
