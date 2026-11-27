import MindFormal.Example.PageRun
import MindFormal.Run.ActualWriting
set_option linter.style.header false

/-! The complete value correction makes the actual page gain vary at initial input. -/
namespace MindFormal.PageFamily
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal BigOperators

def valueCorrection {N : ℕ} (P : Parameters N) (z : MindState (Fin N) 2 Unit Unit)
    (b : Fin 2) : ℝ :=
  ∑ j, (P.rate * (mindActivity z j - mindTrace z j ()) -
    mindTrace z j ()) * mindValue z j b ()

theorem residual_eq {N : ℕ} (P : Parameters N) (hsat : P.saturated = false) (u : Fin N → ℝ)
    (z : MindState (Fin N) 2 Unit Unit) (hz : PhysicalMindState z) (b : Fin 2) :
    assembledResidual (canonicalPresenceData (mind P).drift) u z () b =
      P.κ u b + valueCorrection P z b := by
  have hg (j : Fin N) : canonicalPresenceGradient (presence false) (mindTrace z j) () = 1 := by
    unfold canonicalPresenceGradient
    rw [presence_fderiv false (mindTrace z j) (hz.2 j)]
    simp
  change P.κ u b + _ = _
  unfold valueCorrection
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change ((∑ l : Unit, canonicalPresenceGradient (presence P.saturated) (mindTrace z j) l *
      P.rate * (mindActivity z j - mindTrace z j l)) -
      presence P.saturated (mindTrace z j) / 1) * mindValue z j b () = _
  rw [hsat]
  simp [hg, presence]

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters N) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)

/-- An auxiliary received-input statement. Its initial input conditions are
proved from each finite display world in the delivered theorems. No value
coordinate bound is needed: the complete correction is continuous from zero. -/
theorem gain_nonconstant_of_input (hsat : P.saturated = false)
    (hκ : P.κ = PageDelivery.roleDelivery) {d : ℝ} (hd : 0 < d)
    (hi0 : ((experimentWorld P B hB H W).supportHistory ω).input 0 = 0)
    (hinput : ∀ t ∈ Ioc (0 : ℝ) d,
      1 ≤ ∑ j, ((experimentWorld P B hB H W).supportHistory ω).input t j) :
    actualGain ((experimentWorld P B hB H W).supportHistory ω) 0 = P.m ∧
      ∃ t ∈ Ioc (0 : ℝ) d,
        P.m < actualGain ((experimentWorld P B hB H W).supportHistory ω) t := by
  let G := (experimentWorld P B hB H W).supportHistory ω
  have hz : G.state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  have hg0 : actualGain G 0 = (P).m := by
    change gain (P).m (fun a b ↦ |assembledResidual
      (canonicalPresenceData (mind P).drift) (G.input 0) (G.state 0) a b|) = _
    have hr (b : Fin 2) : assembledResidual (canonicalPresenceData (mind P).drift)
        (G.input 0) (G.state 0) () b = 0 := by
      rw [residual_eq P hsat (G.input 0) (G.state 0) (G.realPath 0).property, hi0, hz, hκ]
      simp [valueCorrection, mindActivity, mindTrace, mindValue, PageDelivery.roleDelivery]
    simp [gain, hr, Saturation.ratio]
  refine ⟨hg0, ?_⟩
  let C := fun t : ℝ ↦ valueCorrection P (G.state t) 0
  have hC : Continuous C := by
    unfold C valueCorrection mindActivity mindTrace mindValue
    fun_prop
  have hC0 : C 0 = 0 := by simp [C, valueCorrection, hz, mindActivity, mindTrace, mindValue]
  have he : {t : ℝ | -(1 / 2) < C t} ∈ 𝓝 0 :=
    (isOpen_lt continuous_const hC).mem_nhds (by change -(1 / 2) < C 0; rw [hC0]; norm_num)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp he
  let t := min (δ / 2) (d / 2)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  have htδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have ht1 : t ≤ d := (min_le_right _ _).trans (by linarith)
  have hCt : -(1 / 2) < C t := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact htδ)
  have hsum : 1 ≤ ∑ j, G.input t j := hinput t ⟨ht, ht1⟩
  have hr : 0 < assembledResidual (canonicalPresenceData (mind P).drift)
      (G.input t) (G.state t) () 0 := by
    rw [residual_eq P hsat (G.input t) (G.state t) (G.realPath t).property, hκ]
    change 0 < ((0 : Fin 2).val + 1 : ℝ) * (∑ j, G.input t j) + C t
    norm_num only [Fin.val_zero, Nat.cast_zero, zero_add, one_mul]
    linarith
  refine ⟨t,⟨ht,ht1⟩,?_⟩
  change (P).m < gain (P).m (fun a b ↦ |assembledResidual
    (canonicalPresenceData (mind P).drift) (G.input t) (G.state t) a b|)
  have hs : 0 < |assembledResidual (canonicalPresenceData (mind P).drift)
      (G.input t) (G.state t) () 0| +
      |assembledResidual (canonicalPresenceData (mind P).drift) (G.input t) (G.state t) () 1| :=
    add_pos_of_pos_of_nonneg (abs_pos.mpr hr.ne') (abs_nonneg _)
  unfold gain Saturation.ratio
  have hp := div_pos hs (show 0 < 1 +
    (|assembledResidual (canonicalPresenceData (mind P).drift) (G.input t) (G.state t) () 0| +
      |assembledResidual (canonicalPresenceData (mind P).drift) (G.input t) (G.state t) () 1|) by
        linarith)
  nlinarith [(P).m_pos]

end
end MindFormal.PageFamily
