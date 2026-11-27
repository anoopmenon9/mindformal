import MindFormal.Chapters.Ch05.RetellingFinite
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Retelling
noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal BigOperators
open ItoFiltration
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- F1.11--12's source certificate. Primitive drift bounds cover every
native focus mode and every chronological action history. The noise premise
is the actual integrated stopped bracket, with no loading cap. -/
structure RetellingBox (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) where
  starts : Set (PhysicalState N n T Λ)
  inputs : Set (Fin N → ℝ)
  (X Xr ρW ρv KW Kv ϖx ϖW ϖv lam : ℝ)
  (allowance Q : CoordinateIndex (Fin N) n T Λ → ℝ)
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

  Q_nonneg : ∀ c, 0 ≤ Q c
  bracket_cap : ∀ ω ∈ stream, ∀ c,
    stoppedEnergy E (Pi.single c 1) (noiseExit E allowance) H ω ≤ ENNReal.ofReal (Q c)

namespace RetellingBox
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} (B : RetellingBox E H)
def errorProbability : ℝ := min 1 (B.failure + ∑ c, bracketPrice (B.allowance c) (B.Q c))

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

/-- The primitive strict faces close the complete native state domain on
one event priced by the integrated stopped variances. Both the innovation
stop and the artificial localization levels are removed. -/
theorem event (hH : H ≤ E.horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (H : WithTop ℝ≥0) < noiseExit E B.allowance ω ∧
        ∀ t ∈ Icc (0 : ℝ) H,
          InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv ((E.supportHistory ω).state t) ∧
          ∀ c, |(E.supportHistory ω).driver t.toNNReal c| < B.allowance c := by
  have := E.ground.probability
  let bad (c : CoordinateIndex (Fin N) n T Λ) : Set Ω :=
    {ω | (∃ t ≤ H, B.allowance c ≤
      |stoppedProcess (E.linearNoise (Pi.single c 1)) (noiseExit E B.allowance) t ω|) ∧
      stoppedEnergy E (Pi.single c 1) (noiseExit E B.allowance) H ω ≤ ENNReal.ofReal (B.Q c)}
  obtain ⟨good,hgm,hsub,hg,hmass⟩ := finite_certificate_event E.ground.μ
    B.stream B.stream_measurable B.stream_mass bad
    (fun c ↦ bracketPrice (B.allowance c) (B.Q c))
    (fun c ↦ own_stopped_bracket_tail E (Pi.single c 1) (noiseExit_stopping E B.allowance)
      hH (B.allowance_pos c) (B.Q_nonneg c))
    (physicalBrownian_good_ae E.own.data.toPhysicalNoiseData)
  refine ⟨good,hgm,hsub,hmass,?_⟩
  intro ω hω
  have hgood := (hg ω hω).1
  have hnoise : ∀ c t, t ≤ H →
      |stoppedProcess (E.linearNoise (Pi.single c 1)) (noiseExit E B.allowance) t ω| < B.allowance c := by
    intro c t ht
    by_contra hn
    exact (hg ω hω).2 c ⟨⟨t,ht,le_of_not_gt hn⟩,B.bracket_cap ω (hsub hω) c⟩
  obtain ⟨hexit,hfree⟩ := remove_noiseExit E B.allowance B.allowance_pos hgood hnoise
  refine ⟨hgood,hexit,?_⟩
  let G := E.supportHistory ω
  have hstart : G.state 0 = (E.start.state ω).val := physicalGlobal_state_zero G
  have hs0 := B.start_mem ω (hsub hω)
  have hinput : ∀ t ∈ Icc (0 : ℝ) H, G.input t ∈ B.inputs :=
    fun t ht ↦ B.input_mem hgood (hsub hω) ht
  have hc := G.box_closure (H := H) (t1 := H) (Ureg := B.inputs)
    le_rfl B.trace_cap
    (by rw [hstart]; exact B.trace_start _ hs0) B.rate_cap B.KW_nonneg B.Kv_nonneg
    hinput
    (by rw [hstart]; exact B.relation_cap _ hs0)
    (by rw [hstart]; exact B.value_cap _ hs0)
    (fun r hr i ↦ (hfree r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) _).le.trans
      (B.allowance_x i))
    (fun r hr i j ↦ (hfree r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) _).le.trans
      (B.allowance_W i j))
    (fun r hr i b τ ↦ (hfree r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) _).le.trans
      (B.allowance_v i b τ))
    B.close_W B.close_v (by rw [hstart]; exact B.close_x _ hs0)
  rw [hstart] at hc
  intro t ht
  exact ⟨(hc t ht).1,hfree t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)⟩

end RetellingBox
end
end MindFormal.Retelling
