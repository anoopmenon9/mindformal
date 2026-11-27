import MindFormal.Chapters.Ch05.RetellingBox
import MindFormal.Chapters.Ch05.RetellingBounds
import MindFormal.Chapters.Ch05.RetellingSource
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Retelling
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Full statewise F2.4 residual, before evaluating the native history. -/
def detailResidualAt (D : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (d b c : Fin N) (γ w : ℝ) :=
  assembledDrift D u q s (.inl (d,c))-assembledDrift D u q s (.inl (b,c))-
    γ*(w-(mindRelation s d c-mindRelation s b c))

theorem detailResidualAt_ident (G : PhysicalGlobalData N n T Λ)
    (d b c : Fin N) (γ w t : ℝ) :
    detailResidual G d b c γ w t = detailResidualAt G.data (G.input t) (G.pulse t) (G.state t) d b c γ w := by
  unfold detailResidual detailResidualAt
  rw [detail_drift_loss]
  rfl

/-- Source-specific F1.9--12 application. Primitive complete-box bounds
and the actual integrated stopped brackets produce the common finite event
and both F2.4/F2.6 bounds on original native contrasts. No desired event,
pointwise loading bound, frozen state or future-factor expectation is a premise. -/
theorem finite_native_application (E : StateExperiment Ω N n T Λ J) {H : ℝ≥0}
    (B : RetellingBox E H) (hH : H ≤ E.horizon) (d b c i j l : Fin N)
    {γ w start e0 ε : ℝ} (hγ : 0 < γ)
    (hstart : ∀ s0 ∈ B.starts, |mindRelation s0.val d c-mindRelation s0.val b c-start| ≤ e0)
    (hr : ∀ s0 ∈ B.starts, ∀ s, InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s →
      ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ B.inputs → (∀ k, q k ∈ ({0,1} : Set ℝ)) →
      |detailResidualAt E.mind.drift u q s d b c γ w| ≤ ε) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) H,
        |detail (E.supportHistory ω) d b c t-(w+(start-w)*Real.exp (-γ*t))| ≤
          e0*Real.exp (-γ*t)+(ε/γ)*(1-Real.exp (-γ*t))+
            2*(B.allowance (.inl (d,c))+B.allowance (.inl (b,c))) ∧
        |source (E.supportHistory ω) i j l t-
          doseRetention (ProjectedHistory.loss (E.supportHistory ω) i) t*source (E.supportHistory ω) i j l 0| ≤
          (∫ s in (0 : ℝ)..t, doseKernel (ProjectedHistory.loss (E.supportHistory ω) i) t s*
            sourceMajorant (E.supportHistory ω) i j l s)+
              2*(B.allowance (.inl (i,j))+B.allowance (.inl (i,l))) := by
  obtain ⟨good,hm,hs,hp,hgood⟩ := B.event hH
  refine ⟨good,hm,hs,hp,?_⟩
  intro ω hω t ht
  let G := E.supportHistory ω
  have h0 : |detail G d b c 0-start| ≤ e0 := by
    have hz : G.state 0 = (E.start.state ω).val := physicalGlobal_state_zero G
    simpa only [detail,PhysicalGlobalData.W,hz] using hstart _ (B.start_mem ω (hs hω))
  have hres : ∀ s ∈ Icc 0 t, |detailResidual G d b c γ w s| ≤ ε := by
    intro s hst
    have hsH : s ∈ Icc (0 : ℝ) H := ⟨hst.1,hst.2.trans ht.2⟩
    rw [detailResidualAt_ident]
    exact hr _ (B.start_mem ω (hs hω)) _ ((hgood ω hω).2.2 s hsH).1
      _ _ (G.input_nonneg s) (B.input_mem (hgood ω hω).1 (hs hω) hsH) (G.pulse_mem s)
  have hn (r v : Fin N) : ∀ s ∈ Icc 0 t,
      |G.driver s.toNNReal (.inl (r,c))-G.driver s.toNNReal (.inl (v,c))| ≤
        B.allowance (.inl (r,c))+B.allowance (.inl (v,c)) := by
    intro s hst
    have hsH : s ∈ Icc (0 : ℝ) H := ⟨hst.1,hst.2.trans ht.2⟩
    exact (abs_sub _ _).trans (add_le_add
      (((hgood ω hω).2.2 s hsH).2 (.inl (r,c))).le
      (((hgood ω hω).2.2 s hsH).2 (.inl (v,c))).le)
  refine ⟨detail_comparison G d b c hγ ht.1 h0 hres (hn d b),?_⟩
  apply source_comparison E ω i j l ht.1
  intro s hst
  have hsH : s ∈ Icc (0 : ℝ) H := ⟨hst.1,hst.2.trans ht.2⟩
  exact (abs_sub _ _).trans (add_le_add
    (((hgood ω hω).2.2 s hsH).2 (.inl (i,j))).le
    (((hgood ω hω).2.2 s hsH).2 (.inl (i,l))).le)
end
end MindFormal.Retelling
