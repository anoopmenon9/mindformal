import MindFormal.Run.A595Finite.Template
import MindFormal.Tools.NativeTimes
set_option linter.style.header false

/-! F1's finite-event construction localized to a stopping-time prefix.
The stream is constrained only before that time. It can change arbitrarily
at subsequent native action returns. Original source rows and coordinate
prices are reused; no replacement experiment or noise is introduced. -/
namespace MindFormal.A630TwoRaces.Prefix
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A595Finite
open CountableContinuationRepair CountableScopeRepair
open scoped NNReal ENNReal Topology BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- J12's centered box and full, coordinate-specific writer bounds. The
strict inequalities include the entire entering bank. The activity constant
two is the installed sharper floor estimate and hence also accepts the
printed four-excursion margin. Input envelopes are on the actual causal stream;
the history retains the program that produces it from its strict past. -/
structure Parameters (a : A) (H : ℝ≥0) where
  endTime : Ω → WithTop ℝ≥0
  endTime_stopping : IsStoppingTime ℱ endTime
  floor : OrdinaryFloor E a
  center : MindState (Fin (N a)) (n a) (V a) (Λ a)
  (X Xr W v : ℝ)
  X_pos : 0 < X
  W_pos : 0 < W
  v_pos : 0 < v
  trace_cap : X ≤ Xr
  FW : Fin (N a) → Fin (N a) → ℝ
  Fv : Fin (N a) → Fin (n a) → V a → ℝ
  FW_nonneg : ∀ i j, 0 ≤ FW i j
  Fv_nonneg : ∀ i b t, 0 ≤ Fv i b t
  allowance : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ
  allowance_nonneg : ∀ c, 0 ≤ allowance c
  stream : Set Ω
  measurable : MeasurableSet stream
  failure : ℝ
  mass : 1 - failure ≤ μ.real stream
  inputs : Set (Fin (N a) → ℝ)
  input : ∀ ω ∈ stream, ∀ t ≤ H, (t : WithTop ℝ≥0) ≤ endTime ω →
    E.observed.input t ω a ∈ inputs
  trace_start : ∀ ω ∈ stream, ∀ i l, mindTrace (E.observed.path a 0 ω) i l ≤ Xr
  relation : ∀ s, InCorridorBox center X Xr W v s →
    ∀ u q : Fin (N a) → ℝ, 0 ≤ u → u ∈ inputs →
    (∀ i, q i ∈ ({0, 1} : Set ℝ)) → ∀ i j,
      |assembledDrift (E.observed.member a).drift u q s (.inl (i, j))| ≤ FW i j
  value : ∀ s, InCorridorBox center X Xr W v s →
    ∀ u q : Fin (N a) → ℝ, 0 ≤ u → u ∈ inputs →
    (∀ i, q i ∈ ({0, 1} : Set ℝ)) → ∀ i b t,
      |assembledDrift (E.observed.member a).drift u q s
        (.inr (.inr (.inl (i, b, t))))| ≤ Fv i b t
  activity_close : ∀ ω ∈ stream, ∀ i,
    max (mindActivity (E.observed.path a 0 ω) i)
      (1 - (E.observed.member a).activity.g) +
      2 * allowance (.inr (.inl i)) < X
  relation_close : ∀ ω ∈ stream, ∀ i j,
    |mindRelation (E.observed.path a 0 ω) i j - mindRelation center i j| + H * FW i j +
      allowance (.inl (i, j)) < W
  value_close : ∀ ω ∈ stream, ∀ i b t,
    |mindValue (E.observed.path a 0 ω) i b t - mindValue center i b t| + H * Fv i b t +
      allowance (.inr (.inr (.inl (i, b, t)))) < v

variable {E} {a : A} {H : ℝ≥0}

namespace Parameters
variable (P : Parameters E a H)

def gauge (t : ℝ≥0) (ω : Ω) :=
  sharpGauge P.X P.W P.v P.center (E.observed.path a t ω)

theorem gauge_continuous (ω : Ω) : Continuous fun t ↦ P.gauge t ω := by
  have hcoord (c) := (continuous_apply c).comp (E.observed.continuous a ω)
  apply continuous_pi
  intro c
  rcases c with ij | (i | (ibt | il)) <;>
    dsimp only [gauge, sharpGauge] <;> fun_prop

theorem gauge_adapted : StronglyAdapted ℱ P.gauge := by
  intro t
  have ht := E.observed.adapted a t
  let : MeasurableSpace Ω := ℱ t
  apply Measurable.stronglyMeasurable
  apply measurable_pi_iff.mpr
  intro c
  rcases c with ij | (i | (ibt | il))
  · exact (((measurable_pi_apply _).comp ht.measurable).sub measurable_const).div_const _
  · exact ((measurable_pi_apply _).comp ht.measurable).div_const _
  · exact (((measurable_pi_apply _).comp ht.measurable).sub measurable_const).div_const _
  · exact measurable_const

def boxStop : Ω → WithTop ℝ≥0 := exitTime P.gauge 1

theorem boxStop_isStoppingTime : IsStoppingTime ℱ P.boxStop :=
  isStoppingTime_exitTime P.gauge_adapted P.gauge_continuous 1

def stop : Ω → WithTop ℝ≥0 := fun ω ↦ min (P.endTime ω) (P.boxStop ω)

theorem stop_isStoppingTime : IsStoppingTime ℱ P.stop :=
  P.endTime_stopping.min P.boxStop_isStoppingTime

/-- This is the finite source's original coordinate bracket at the artificial
first box exit. It is not the bracket of a replacement scalar Brownian motion. -/
def bracket (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (ω : Ω) : ℝ≥0∞ :=
  CompleteProjection.stoppedBracket E a (coordinateWeight c) H P.stop ω

end Parameters

/-- The stopped bracket cap is exactly the printed noise hypothesis. Zero
allowances and zero brackets are admitted independently; a zero allowance
with positive bracket pays the printed price two (hence a vacuous total
bound). Deterministic D4 trace rows incur no probability charge. -/
structure Noise (P : Parameters E a H) where
  cap : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ
  cap_nonneg : ∀ c, 0 ≤ cap c
  bounded : ∀ ω ∈ P.stream, ∀ c, P.bracket c ω ≤ ENNReal.ofReal (cap c)

def Noise.failure {P : Parameters E a H} (Q : Noise P) : ℝ :=
  min 1 (P.failure + ∑ k : Innovation (N a) (n a) (V a),
    rowPrice (P.allowance (innovationCoordinate k)) (Q.cap (innovationCoordinate k)))


variable {E : CompleteExperiment (A := A) (N := N) (n := n)
  (V := V) (Λ := Λ) hB} {a : A} {H : ℝ≥0}

namespace Parameters
variable (P : Parameters E a H) {ω : Ω} (R : SharpRealization E a ω)

include R in
theorem initial_gauge (hω : ω ∈ P.stream) : ‖P.gauge 0 ω‖ < 1 := by
  apply sharpGauge_lt P.X_pos P.W_pos P.v_pos _ _
    (by simpa only [R.state, Real.toNNReal_zero] using R.path.physical 0)
  · intro i
    have hh := P.activity_close ω hω i
    have hb := P.allowance_nonneg (.inr (.inl i))
    linarith [le_max_left (mindActivity (E.observed.path a 0 ω) i)
      (1 - (E.observed.member a).activity.g)]
  · intro i j
    have hh := P.relation_close ω hω i j
    have hF := mul_nonneg H.coe_nonneg (P.FW_nonneg i j)
    have hb := P.allowance_nonneg (.inl (i, j))
    simpa only [mindRelation, Pi.zero_apply, sub_zero] using
      (show |mindRelation (E.observed.path a 0 ω) i j -
        mindRelation P.center i j| < P.W by linarith)
  · intro i b t
    have hh := P.value_close ω hω i b t
    have hF := mul_nonneg H.coe_nonneg (P.Fv_nonneg i b t)
    have hb := P.allowance_nonneg (.inr (.inr (.inl (i, b, t))))
    simpa only [mindValue, Pi.zero_apply, sub_zero] using
      (show |mindValue (E.observed.path a 0 ω) i b t - mindValue P.center i b t| < P.v by linarith)

include R in
/-- D4 supplies the trace face from the activity prefix. The box uses
relation/value displacements from the supplied deterministic center. -/
theorem prefix_box (hω : ω ∈ P.stream) (t : ℝ≥0)
    (ht : (t : WithTop ℝ≥0) ≤ P.boxStop ω) :
    InCorridorBox P.center P.X P.Xr P.W P.v (E.observed.path a t ω) := by
  have hprefix (s : ℝ≥0) (hs : s ≤ t) : ‖P.gauge s ω‖ ≤ 1 := by
    by_cases hz : s = 0
    · simpa only [hz] using (P.initial_gauge R hω).le
    · exact norm_le_of_le_exitTime (P.gauge_continuous ω)
        (pos_iff_ne_zero.mpr hz) ((WithTop.coe_le_coe.mpr hs).trans ht)
  have hb := sharpGauge_le P.X_pos P.W_pos P.v_pos _ _ (hprefix t le_rfl)
  have htr := R.path.trace_le t.coe_nonneg P.trace_cap
    (by simpa only [R.state, Real.toNNReal_zero] using P.trace_start ω hω) (by
      intro s hs i
      rw [R.state s]
      exact (sharpGauge_le P.X_pos P.W_pos P.v_pos _ _
        (hprefix s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2))).1 i)
  have hp : PhysicalMindState (E.observed.path a t ω) := by
    simpa only [R.state, Real.toNNReal_coe] using R.path.physical t
  refine ⟨fun i ↦ ⟨hp.1 i, hb.1 i⟩, fun i l ↦ ⟨hp.2 i l, ?_⟩, hb.2.1, hb.2.2⟩
  simpa only [R.state, Real.toNNReal_coe] using htr i l

include R in
/-- The closed stopped innovations exclude the first artificial exit.
Only the ordinary zero-floor push is used; links and values stay unbounded
as state variables. Every writer is integrated with its own coordinate cap. -/
theorem close (hω : ω ∈ P.stream)
    (noise : ∀ c (t : ℝ≥0), t ≤ H →
      |CompleteProjection.coordinateInnovation E a c (stopTime (P.stop ω) t) ω| ≤
        P.allowance c) :
    (stopTime (P.endTime ω) H : WithTop ℝ≥0) < P.boxStop ω ∧
    ∀ c (t : ℝ≥0), t ≤ H → (t : WithTop ℝ≥0) ≤ P.endTime ω →
      |CompleteProjection.coordinateInnovation E a c t ω| ≤ P.allowance c := by
  have hbounded (T : ℝ≥0) (hTH : T ≤ H) (hT : (T : WithTop ℝ≥0) ≤ P.boxStop ω)
      (hTU : (T : WithTop ℝ≥0) ≤ P.endTime ω) : ‖P.gauge T ω‖ < 1 := by
    have hn (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) (c) :
        |R.path.driver s.toNNReal c| ≤ P.allowance c := by
      rw [R.innovation]
      have hsT := Real.toNNReal_le_iff_le_coe.mpr hs.2
      have hh := noise c s.toNNReal (hsT.trans hTH)
      rw [Parameters.stop] at hh
      rw [stopTime_of_le (le_min ((WithTop.coe_le_coe.mpr hsT).trans hTU)
        ((WithTop.coe_le_coe.mpr hsT).trans hT))] at hh
      exact hh
    have hbox (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) :
        InCorridorBox P.center P.X P.Xr P.W P.v (R.path.state s) := by
      rw [R.state]
      exact P.prefix_box R hω s.toNNReal
        ((WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans hT)
    have hu (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) : R.path.input s ∈ P.inputs := by
      rw [R.input]
      exact P.input ω hω _ ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hTH)
        ((WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans hTU)
    apply sharpGauge_lt P.X_pos P.W_pos P.v_pos _ _
      (by simpa only [R.state, Real.toNNReal_coe] using R.path.physical T)
    · intro i
      have he := R.path.activity_near_targetConv i
        (fun s hs ↦ hn s hs (.inr (.inl i))) (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
      have hc := R.path.targetConv_le i T.coe_nonneg
      have hh := P.activity_close ω hω i
      rw [R.state, Real.toNNReal_coe] at he
      rw [R.state, Real.toNNReal_zero, R.data] at hc
      change R.path.targetConv i T ≤
        max (mindActivity (E.observed.path a 0 ω) i)
          (1 - (E.observed.member a).activity.g) at hc
      have ha := le_abs_self
        (mindActivity (E.observed.path a T ω) i - R.path.targetConv i T)
      linarith
    · intro i j
      have hw := R.path.coord_bound (.inl (i, j)) rfl T.coe_nonneg (by
        intro s hs
        rw [R.data]
        exact P.relation _ (hbox s ⟨hs.1.le, hs.2.le⟩) _ _
          (R.path.input_nonneg s) (hu s ⟨hs.1.le, hs.2.le⟩) (R.path.pulse_mem s) i j)
      have hnT := hn T ⟨T.coe_nonneg, le_rfl⟩ (.inl (i, j))
      simp only [Real.toNNReal_coe] at hnT
      rw [R.state, R.state, Real.toNNReal_coe, Real.toNNReal_zero] at hw
      have hh := P.relation_close ω hω i j
      have hFH := mul_le_mul_of_nonneg_left
        (show (T : ℝ) ≤ H from hTH) (P.FW_nonneg i j)
      have htri := abs_sub_le (mindRelation (E.observed.path a T ω) i j)
        (mindRelation (E.observed.path a 0 ω) i j) (mindRelation P.center i j)
      simp only [mindRelation] at hh htri ⊢
      linarith
    · intro i b t
      have hv := R.path.coord_bound (.inr (.inr (.inl (i, b, t)))) rfl T.coe_nonneg (by
        intro s hs
        rw [R.data]
        exact P.value _ (hbox s ⟨hs.1.le, hs.2.le⟩) _ _
          (R.path.input_nonneg s) (hu s ⟨hs.1.le, hs.2.le⟩) (R.path.pulse_mem s) i b t)
      have hnT := hn T ⟨T.coe_nonneg, le_rfl⟩ (.inr (.inr (.inl (i, b, t))))
      simp only [Real.toNNReal_coe] at hnT
      rw [R.state, R.state, Real.toNNReal_coe, Real.toNNReal_zero] at hv
      have hh := P.value_close ω hω i b t
      have hFH := mul_le_mul_of_nonneg_left
        (show (T : ℝ) ≤ H from hTH) (P.Fv_nonneg i b t)
      have htri := abs_sub_le (mindValue (E.observed.path a T ω) i b t)
        (mindValue (E.observed.path a 0 ω) i b t) (mindValue P.center i b t)
      simp only [mindValue] at hh htri ⊢
      linarith
  let L := stopTime (P.endTime ω) H
  have hLH : L ≤ H := stopTime_le _ _
  have hLU : (L : WithTop ℝ≥0) ≤ P.endTime ω := by
    rw [coe_stopTime]
    exact min_le_right _ _
  have hex : (L : WithTop ℝ≥0) < P.boxStop ω := by
    apply lt_of_not_ge
    intro hτL
    cases hτ : P.boxStop ω with
    | top => exact (WithTop.coe_lt_top L).not_ge (hτ ▸ hτL)
    | coe u =>
      have huL : u ≤ L := WithTop.coe_le_coe.mp (by simpa only [hτ] using hτL)
      obtain ⟨s, hsu, hs⟩ := (exitTime_le_iff (P.gauge_continuous ω) u).mp
        (show P.boxStop ω ≤ (u : WithTop ℝ≥0) by rw [hτ])
      have hus : u ≤ s := by
        have hh := (exitTime_le_iff (P.gauge_continuous ω) s).mpr ⟨s, le_rfl, hs⟩
        change P.boxStop ω ≤ (s : WithTop ℝ≥0) at hh
        exact WithTop.coe_le_coe.mp (by simpa only [hτ] using hh)
      have heq := le_antisymm hsu hus
      subst s
      exact (not_lt_of_ge hs) (hbounded u (huL.trans hLH) (by rw [hτ])
        ((WithTop.coe_le_coe.mpr huL).trans hLU))
  refine ⟨hex, ?_⟩
  intro c t ht htu
  have htL : t ≤ L := by
    apply WithTop.coe_le_coe.mp
    rw [coe_stopTime]
    exact le_min (WithTop.coe_le_coe.mpr ht) htu
  have hh := noise c t ht
  rw [Parameters.stop] at hh
  rw [stopTime_of_le (le_min htu ((WithTop.coe_le_coe.mpr htL).trans hex.le))] at hh
  exact hh

end Parameters

variable [Finite J]

/-- J12 on one measurable event. The full history and its original stopped
bracket are given; the event, its probability, the no-exit result and the
entire native box/innovation enclosure are proved. Zero brackets cost zero.
The source's activity margin four is stronger than the margin two used here. -/
theorem Noise.event {P : Parameters E a H} (Q : Noise P) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ P.stream ∧
      1 - Q.failure ≤ μ.real good ∧ ∀ ω ∈ good,
        ∃ R : SharpRealization E a ω,
          (stopTime (P.endTime ω) H : WithTop ℝ≥0) < P.boxStop ω ∧
          (∀ t ≤ H, (t : WithTop ℝ≥0) ≤ P.endTime ω →
            InCorridorBox P.center P.X P.Xr P.W P.v (E.observed.path a t ω)) ∧
          ∀ c (t : ℝ≥0), t ≤ H → (t : WithTop ℝ≥0) ≤ P.endTime ω →
            |R.path.driver t c| ≤ P.allowance c := by
  let bad (k : Innovation (N a) (n a) (V a)) := {ω |
    (∃ t ≤ H, P.allowance (innovationCoordinate k) <
      |CompleteProjection.stoppedInnovation E a
        (coordinateWeight (innovationCoordinate k)) P.stop t ω|) ∧
    P.bracket (innovationCoordinate k) ω ≤ ENNReal.ofReal (Q.cap (innovationCoordinate k))}
  have hp (k) : μ.real (bad k) ≤
      rowPrice (P.allowance (innovationCoordinate k)) (Q.cap (innovationCoordinate k)) := by
    let c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) := innovationCoordinate k
    by_cases hz : P.allowance c = 0
    · by_cases hq : Q.cap c = 0
      · change P.allowance (innovationCoordinate k) = 0 at hz
        change Q.cap (innovationCoordinate k) = 0 at hq
        simpa [bad, Parameters.bracket, c, hz, hq, rowPrice] using
          (zero_bracket_crossing E a (coordinateWeight c) H P.stop P.stop_isStoppingTime).le
      · change μ.real (bad k) ≤ rowPrice (P.allowance c) (Q.cap c)
        simpa [rowPrice, hz, hq] using
          (measureReal_le_one (μ := μ) (s := bad k)).trans (show (1 : ℝ) ≤ 2 by norm_num)
    · have hc : 0 < P.allowance c := lt_of_le_of_ne (P.allowance_nonneg c) (Ne.symm hz)
      refine (measureReal_mono ?_).trans (CompleteProjection.stopped_tail E a
        (coordinateWeight c) H P.stop P.stop_isStoppingTime (Q.cap_nonneg c) hc)
      rintro ω ⟨⟨t, ht, hh⟩, hv⟩
      exact ⟨⟨t, ht, hh.le⟩, hv⟩
  have hR : ∀ᵐ ω ∂μ, Nonempty (SharpRealization E a ω) := by
    filter_upwards [sharp_native E a P.floor] with ω ⟨R, hd, hs, hi, hm, hn⟩
    exact ⟨⟨R, hd, hs, hi, hm, hn⟩⟩
  obtain ⟨good, hm, he, hg, hmass⟩ := finite_certificate_event μ P.stream P.measurable
    P.mass bad (fun k ↦ rowPrice (P.allowance (innovationCoordinate k))
      (Q.cap (innovationCoordinate k))) hp hR
  refine ⟨good, hm, he, hmass, ?_⟩
  intro ω hω
  let R := Classical.choice (hg ω hω).1
  have hn' (k) (t : ℝ≥0) (ht : t ≤ H) :
      |CompleteProjection.coordinateInnovation E a (innovationCoordinate k)
        (stopTime (P.stop ω) t) ω| ≤ P.allowance (innovationCoordinate k) := by
    by_contra h
    apply (hg ω hω).2 k
    refine ⟨⟨t, ht, ?_⟩, Q.bounded ω (he hω) (innovationCoordinate k)⟩
    simpa only [CompleteProjection.stoppedInnovation, coordinate_innovation] using lt_of_not_ge h
  have hn (c) (t : ℝ≥0) (ht : t ≤ H) :
      |CompleteProjection.coordinateInnovation E a c (stopTime (P.stop ω) t) ω| ≤
        P.allowance c := by
    rcases c with ij | (i | (ibt | il))
    · exact hn' (.inl ij) t ht
    · exact hn' (.inr (.inl i)) t ht
    · exact hn' (.inr (.inr ibt)) t ht
    · rw [← R.innovation]
      have hz := R.path.driver_trace (stopTime (P.stop ω) t) il.1 il.2
      change R.path.driver (stopTime (P.stop ω) t) (.inr (.inr (.inr il))) = 0 at hz
      rw [hz, abs_zero]
      exact P.allowance_nonneg _
  obtain ⟨hex, hnoise⟩ := P.close R (he hω) hn
  refine ⟨R, hex, ?_, ?_⟩
  · intro t ht htu
    have htL : t ≤ stopTime (P.endTime ω) H := by
      apply WithTop.coe_le_coe.mp
      rw [coe_stopTime]
      exact le_min (WithTop.coe_le_coe.mpr ht) htu
    exact P.prefix_box R (he hω) t ((WithTop.coe_le_coe.mpr htL).trans hex.le)
  · intro c t ht htu
    rw [R.innovation]
    exact hnoise c t ht htu


end
end MindFormal.A630TwoRaces.Prefix
