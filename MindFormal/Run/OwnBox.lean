import MindFormal.Run.OwnCorridor
import MindFormal.Run.OwnLoading
import MindFormal.Run.SupportHistory
import MindFormal.Run.WorldProcess
set_option linter.style.header false

/-! Closing a coefficient box directly on the global own-noise run. Starts may
range over an enclosure; every focus mode and every chronological action history
is included. No reference solution or assumed path enclosure enters the data. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- J12's certificate data. The inequalities concern primitive coefficients on
the proposed box, starts, and world inputs for every chronological history.
There is no field asserting that a solution stays in the box. -/
structure OwnBox (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) where
  starts : Set (PhysicalState N n T Λ)
  inputs : Set (Fin N → ℝ)
  (X Xr ρW ρv KW Kv ϖx ϖW ϖv lam : ℝ)
  (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
  allowance_pos : ∀ c, 0 < allowance c
  allowance_x : ∀ i, allowance (.inr (.inl i)) ≤ ϖx
  allowance_W : ∀ i j, allowance (.inl (i,j)) ≤ ϖW
  allowance_v : ∀ i b τ, allowance (.inr (.inr (.inl (i,b,τ)))) ≤ ϖv
  trace_cap : X ≤ Xr
  trace_start : ∀ s0 ∈ starts, ∀ i l, mindTrace s0.val i l ≤ Xr
  rate_cap : ∀ l, E.mind.drift.rate l ≤ lam
  KW_nonneg : 0 ≤ KW
  Kv_nonneg : 0 ≤ Kv
  relation_cap : ∀ s0 ∈ starts, ∀ s, InCorridorBox s0.val X Xr ρW ρv s →
    ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ inputs → (∀ i, q i ∈ ({0,1} : Set ℝ)) →
    ∀ i j, |assembledDrift E.mind.drift u q s (.inl (i,j))| ≤ KW
  value_cap : ∀ s0 ∈ starts, ∀ s, InCorridorBox s0.val X Xr ρW ρv s →
    ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ inputs → (∀ i, q i ∈ ({0,1} : Set ℝ)) →
    ∀ i b τ, |assembledDrift E.mind.drift u q s (.inr (.inr (.inl (i,b,τ))))| ≤ Kv
  loading_cap : ∀ s0 ∈ starts, ∀ s, PhysicalMindState s → InCorridorBox s0.val X Xr ρW ρv s →
    ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ inputs → (∀ i, q i ∈ ({0,1} : Set ℝ)) →
    ∀ c, ∑ j, (E.mind.amplitude (s,u,q) c j)^2 ≤ loading c ^ 2
  close_W : KW * H + ϖW < ρW
  close_v : Kv * H + ϖv < ρv
  close_x : ∀ s0 ∈ starts, ∀ i,
    max (mindActivity s0.val i) (1-E.mind.drift.activity.g) + 2*ϖx ≤ X
  stream : Set Ω
  stream_measurable : MeasurableSet stream
  failure : ℝ
  stream_mass : 1-failure ≤ E.ground.μ.real stream
  start_mem : ∀ ω ∈ stream, E.start.state ω ∈ starts
  world_mem : ∀ ω ∈ stream, ∀ h, ChronologicalHistory h → ∀ t ∈ Icc (0 : ℝ) H,
    strictPastInput E.world.world t h ω ∈ inputs

namespace OwnBox
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} (B : OwnBox E H)

/-- One common failure bill; zero-loading coordinates contribute nothing. -/
def errorProbability : ℝ :=
  min 1 (B.failure + ∑ c ∈ Finset.univ.filter (fun c ↦ B.loading c ≠ 0),
    2 * Real.exp (-(B.allowance c ^ 2 / (2 * B.loading c ^ 2 * H))))

/-- The world envelope reaches the constructed run through its actual strict past. -/
theorem input_mem {ω : Ω} (hω : E.own.data.toPhysicalNoiseData.Good ω)
    (hstream : ω ∈ B.stream) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    (E.supportHistory ω).input t ∈ B.inputs := by
  have he := constructed_input_formula E.own.data.toPhysicalNoiseData t.toNNReal ω
  rw [ite_eq_left hω] at he
  change (E.supportHistory ω).input t.toNNReal = strictPastInput E.world.world t.toNNReal
    (((E.supportHistory ω).toFinite t.toNNReal).coupledHistory false).val ω at he
  have hu := B.world_mem ω hstream _
    (((E.supportHistory ω).toFinite t.toNNReal).coupledHistory false).property t.toNNReal
    ⟨t.toNNReal.coe_nonneg, by simpa only [Real.coe_toNNReal t ht.1] using ht.2⟩
  rw [← he] at hu
  simpa only [Real.coe_toNNReal t ht.1] using hu

/-- J12: the primitive box closes on the actual global own-noise run. The
probability is common to every coordinate and time. Initial uncertainty and all
native histories remain; neither global loading bounds nor a truncation margin
are required. The ordinary activity floor is the existing run's declared scope. -/
theorem event (hH : H ≤ E.horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0 : ℝ) H,
          InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv ((E.supportHistory ω).state t) ∧
          ∀ c, |(E.supportHistory ω).driver t.toNNReal c| < B.allowance c := by
  obtain ⟨good, hgm, hsub, hg, hmass, hnoise⟩ := E.own_allowance_event hH
    B.allowance B.loading B.allowance_pos B.stream B.stream_measurable B.stream_mass
  refine ⟨good, hgm, hsub, hmass, fun ω hω ↦ ⟨hg ω hω, ?_⟩⟩
  let G := E.supportHistory ω
  have hstart : G.state 0 = (E.start.state ω).val := physicalGlobal_state_zero G
  have hs0 := B.start_mem ω (hsub hω)
  have hinput : ∀ t ∈ Icc (0 : ℝ) H, G.input t ∈ B.inputs :=
    fun t ht ↦ B.input_mem (hg ω hω) (hsub hω) ht
  let P : ℝ≥0 → Prop := fun t ↦ ∀ s ≤ t, ∀ c, |G.driver s c| ≤ B.allowance c
  have hbox : ∀ t ≤ H, P t → ∀ s ∈ Icc (0 : ℝ) t,
      InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv (G.state s) := by
    intro t ht hP s hs
    have hc := G.box_closure (H := H) (t1 := t) (Ureg := B.inputs)
      (by exact_mod_cast ht) B.trace_cap
      (by rw [hstart]; exact B.trace_start _ hs0) B.rate_cap B.KW_nonneg B.Kv_nonneg
      (fun r hr ↦ hinput r ⟨hr.1, hr.2.trans (by exact_mod_cast ht)⟩)
      (by rw [hstart]; exact B.relation_cap _ hs0)
      (by rw [hstart]; exact B.value_cap _ hs0)
      (fun r hr i ↦ (hP r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) _).trans
        (B.allowance_x i))
      (fun r hr i j ↦ (hP r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) _).trans
        (B.allowance_W i j))
      (fun r hr i b τ ↦ (hP r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) _).trans
        (B.allowance_v i b τ))
      B.close_W B.close_v (by rw [hstart]; exact B.close_x _ hs0)
    rw [hstart] at hc
    exact (hc s hs).1
  have hstrict : ∀ t ≤ H, P t → ∀ s ≤ t, ∀ c, |G.driver s c| < B.allowance c := by
    intro t ht hP
    apply hnoise ω hω t ht
    exact Eventually.of_forall fun s hs c ↦ B.loading_cap _ hs0 _
      (G.realPath s).property (hbox t ht hP s ⟨s.coe_nonneg, by exact_mod_cast hs.2⟩)
      _ _ (G.input_nonneg s) (hinput s ⟨s.coe_nonneg, by exact_mod_cast hs.2.trans ht⟩)
      (G.pulse_mem s) c
  have hPH : P H := by
    have h := continuous_prefix_barrier (fun s c ↦ |G.driver s c|) B.allowance
      (fun c ↦ ((continuous_apply c).comp G.driver.continuous).abs)
      (fun c ↦ by rw [G.driver_zero]; exact abs_zero.le.trans (B.allowance_pos c).le)
      hstrict
    exact fun s hs c ↦ (h s hs c).le
  intro t ht
  exact ⟨hbox H le_rfl hPH t ht,
    hstrict H le_rfl hPH t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)⟩

end OwnBox
end
end MindFormal
