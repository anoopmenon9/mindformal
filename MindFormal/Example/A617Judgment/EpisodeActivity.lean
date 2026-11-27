import MindFormal.Example.A617Judgment.EpisodeFamily
import MindFormal.Example.PageReductions.FlatQuiet
import MindFormal.Run.A617Judgment.PoolBounds
import MindFormal.Run.A617Judgment.TraceConvolution
import MindFormal.Tools.A617Judgment.EpisodeFilters
import MindFormal.Example.PageReductions.ScalarConvolution
set_option linter.style.header false

/-! Activity/trace bounds and the sharper NC1 baseline comparison on the
original native path. The relation cap is a temporary stopping hypothesis. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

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
    change (G).targetConv i s ≤ max (mindActivity ((G).state 0) i) (1 - P.activity.g) at hc
    rw [hstart, show mindActivity (0 : MindState (Fin N) 1 Unit Unit) i = 0 from rfl,
      max_eq_right (by linarith [P.activity.g_lt_one] : (0 : ℝ) ≤ 1 - P.activity.g)] at hc
    linarith [(abs_le.mp hn).2]
  intro s hs i
  exact ⟨⟨((G).realPath s).property.1 i, hx s hs i⟩,
    ⟨((G).realPath s).property.2 i (), (G).trace_le hs.1 le_rfl
      (fun j l ↦ by rw [hstart]; exact hX0)
      (fun r hr ↦ hx r ⟨hr.1, hr.2.trans hs.2⟩) i ()⟩⟩

theorem quiet_events {t b X : ℝ} (hb : 0 ≤ b)
    (hX : 1 - P.activity.g + 2 * b ≤ X) (hatt : X < (2 : ℝ))
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ s ∈ Icc 0 t, ∀ mode k, (((G).native s mode).search k).event = none := by
  have hc := activity_trace_caps P B hB H W ω hb hX hnoise
  intro s hs mode
  apply native_schedule_quiet
  intro r hr _ i
  have hx := (hc r ⟨hr.1, hr.2.trans hs.2⟩ i).1.2
  cases mode with
  | false =>
    change (if true then mindActivity ((G).state r) i-(3 : ℝ) else -1) < 0
    split_ifs <;> linarith
  | true =>
    change min (_ - 0) (mindActivity ((G).state r) i-(2 : ℝ)) < 0
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)


theorem quiet_pulse {t b X : ℝ} (hb : 0 ≤ b)
    (hX : 1 - P.activity.g + 2 * b ≤ X) (hbar : X < 2)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ s ∈ Icc 0 t, (G).pulse s = 0 := by
  have he := quiet_events P B hB H W ω hb hX hbar hnoise
  intro s hs
  exact native_schedule_quiet_pulse ((G).native s true) (he s hs true) s

omit B hB H W ω in
theorem one_port_target {U : ℝ} (hA : 0 < U / (P.activity.σ + U) - P.activity.g)
    (e i : Fin N) : normalizedTarget P.activity.σ P.activity.g (Pi.single e U) i =
      if e=i then U / (P.activity.σ + U) - P.activity.g else 0 := by
  have hp : pool P.activity.σ (Pi.single e U) = P.activity.σ + U := by simp [pool]
  by_cases he : e=i
  · subst i
    simp only [normalizedTarget,Pi.single_eq_same,hp,ite_true,max_eq_left hA.le]
  · have hie : i ≠ e := Ne.symm he
    simp only [normalizedTarget,Pi.single_eq_of_ne hie,zero_div,zero_sub,ite_eq_right he,
      max_eq_right (by linarith [P.activity.g_pos] : -P.activity.g ≤ 0)]

omit B hB H W ω in
theorem one_port_target_error {U Kw X : ℝ} (hU : 0 < U) (hK : 0 ≤ Kw) (hX : 0 ≤ X)
    (hv : N * Kw * X < U) (z : MindState (Fin N) 1 Unit Unit)
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ X)
    (hW : ∀ i j, |mindRelation z i j| ≤ Kw) (e i : Fin N) :
    |normalizedTarget P.activity.σ P.activity.g
        (assembledInputs (canonicalPresenceData (mind P).drift) (Pi.single e U) 0 z) i -
      normalizedTarget P.activity.σ P.activity.g (Pi.single e U) i| ≤
        (N+1)*(N * Kw * X)/(P.activity.σ + U-N * Kw * X) := by
  let u : Fin N → ℝ := Pi.single e U
  let J := assembledInputs (canonicalPresenceData (mind P).drift) u 0 z
  have hu (j : Fin N) : 0 ≤ u j := by
    by_cases hj : j=e
    · subst j
      simpa only [u, Pi.single_eq_same] using hU.le
    · simp only [u,Pi.single_eq_of_ne hj]
      exact le_rfl
  have hp (j : Fin N) : |J j-u j| ≤ N * Kw * X := by
    have hh := abs_max_sub_max_le_abs
      (corridorRaw (canonicalPresenceData (mind P).drift) u 0 z j) (u j) 0
    rw [max_eq_left (hu j)] at hh
    refine hh.trans ?_
    change |u j+(1/8)*0+0*mindTrace z j ()+
      ∑ k,mindRelation z j k*mindActivity z k-u j| ≤ _
    simp only [mul_zero,zero_mul,add_zero,add_sub_cancel_left]
    exact PageReductions.Flat.prediction_bound z (fun k ↦ by
      rw [abs_of_nonneg (hz.1 k)]; exact hx k) j (hW j)
  have hδ : 0 ≤ (N : ℝ)*Kw*X := by positivity
  simpa only [Fintype.card_fin] using
    (target_lower_pool_bound (g := P.activity.g) P.activity.σ_pos
      (by linarith [P.activity.σ_pos]) hδ J u
      (fun j ↦ le_max_right _ _) hu hp (one_port_comparison_floor e) i)

/-- The two baseline errors are derived from I's reflected convolution and
D4's unreflected convolution; neither error is an input. -/
theorem baseline_errors {t U Kw X b : ℝ} (hU : 0 < U)
    (hK : 0 ≤ Kw) (hX0 : 0 ≤ X) (hb : 0 ≤ b)
    (hX : 1 - P.activity.g + 2 * b ≤ X) (hbar : X < 2) (hv : N * Kw * X < U)
    (hA : 0 < U / (P.activity.σ + U) - P.activity.g)
    (world : ℝ → Fin N) (hm : ∀ i, MeasurableSet {s | world s=i})
    (hin : ∀ s ∈ Icc 0 t, (G).input s = Pi.single (world s) U)
    (hW : ∀ s ∈ Icc 0 t, ∀ i j, |mindRelation ((G).state s) i j| ≤ Kw)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ s ∈ Icc 0 t, ∀ i,
      |mindActivity ((G).state s) i-
        baselineX P.activity.ν (U / (P.activity.σ + U) - P.activity.g) world i s| ≤
          (N+1)*(N * Kw * X)/(P.activity.σ + U-N * Kw * X)+2 * b ∧
      |mindTrace ((G).state s) i ()-
        baselineR P.activity.ν P.rate (U / (P.activity.σ + U) - P.activity.g) world i s| ≤
          (N+1)*(N * Kw * X)/(P.activity.σ + U-N * Kw * X)+2 * b := by
  let A := U / (P.activity.σ + U) - P.activity.g
  let δ := (N+1)*(N * Kw * X)/(P.activity.σ + U-N * Kw * X)
  have hD : 0 < P.activity.σ + U-(N : ℝ)*Kw*X := by linarith [P.activity.σ_pos]
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hstart : (G).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  have hc := activity_trace_caps P B hB H W ω hb hX hnoise
  have hp := quiet_pulse P B hB H W ω hb hX hbar hnoise
  have htarget (s : ℝ) (hs : s ∈ Icc 0 t) (i : Fin N) :
      |(G).target i s-portSignal A world i s| ≤ δ := by
    rw [PhysicalGlobalData.target,hp s hs,hin s hs]
    have he : normalizedTarget P.activity.σ P.activity.g (Pi.single (world s) U) i =
        portSignal A world i s := by
      by_cases hh : world s = i
      · simpa only [portSignal, A, hh, ite_true] using one_port_target P hA (world s) i
      · simpa only [portSignal, A, hh, ite_false] using one_port_target P hA (world s) i
    rw [← he]
    exact one_port_target_error P hU hK hX0 hv _ ((G).realPath s).property
      (fun j ↦ (hc s hs j).1.2) (hW s hs) (world s) i
  have hx (s : ℝ) (hs : s ∈ Icc 0 t) (i : Fin N) :
      |mindActivity ((G).state s) i-baselineX P.activity.ν A world i s| ≤ δ+2 * b := by
    have hn := (G).activity_near_targetConv i (fun a ha ↦ hnoise a ha i) s hs
    have hbnd := PageReductions.convolution_uniform_le P.activity.ν_pos hs.1 hδ
      ((G).target_integrable i hs.1) (portSignal_integrable A world hm i 0 s)
      (Filter.Eventually.of_forall fun a ha ↦ htarget a ⟨ha.1,ha.2.trans hs.2⟩ i)
    change |expConv P.activity.ν 0 ((G).target i) s-baselineX P.activity.ν A world i s| ≤ δ at hbnd
    have hconv : (G).targetConv i s = expConv P.activity.ν 0 ((G).target i) s := by
      simp only [PhysicalGlobalData.targetConv,hstart,mindActivity,Pi.zero_apply]
      rfl
    rw [← hconv] at hbnd
    exact (abs_sub_le _ _ _).trans (by linarith)
  intro s hs i
  refine ⟨hx s hs i,?_⟩
  have hbnd := PageReductions.convolution_uniform_le P.rate_pos hs.1 (by positivity : 0 ≤ δ+2 * b)
    (((continuous_apply _).comp (G).state.continuous).intervalIntegrable 0 s)
    (baselineX_integral hs.1 world hm i).1.continuousOn.intervalIntegrable
    (Filter.Eventually.of_forall fun a ha ↦ hx a ⟨ha.1,ha.2.trans hs.2⟩ i)
  have hrate : (G).data.rate () = P.rate := rfl
  rw [native_trace_convolution (G) i () hs.1, hrate]
  simpa only [hstart,mindTrace,mindActivity,Pi.zero_apply,baselineR,
    Function.comp_def,A,δ] using hbnd

end
end MindFormal.A617Judgment.EpisodeFamily
