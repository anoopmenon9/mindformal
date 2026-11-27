import MindFormal.Chapters.Ch02.MatchedSaving.IntegratedExit
import MindFormal.Tools.OwnNoiseToolkit.StrictExits
import MindFormal.Run.OwnNoiseToolkit.PhysicalState
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.MatchedSaving
noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal BigOperators
open ItoFiltration
attribute [local instance] Classical.propDecidable Classical.decEq
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
namespace IntegratedBox
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} (B : IntegratedBox E H)

theorem initial_gauge {ω : Ω} (hω : ω ∈ B.stream) :
    ‖physicalGauge B.X B.W B.V (E.start.state ω).val‖ < 1 := by
  apply (pi_norm_lt_iff zero_lt_one).mpr
  intro c
  rcases c with ⟨i,j⟩ | i | ⟨i,b,τ⟩ | il
  · simp only [physicalGauge,Real.norm_eq_abs,abs_div,abs_of_pos B.W_pos]
    apply (div_lt_one B.W_pos).mpr
    have h := B.close_W ω hω i j
    have hn := mul_nonneg B.KW_nonneg H.coe_nonneg
    linarith [B.allowance_pos (.inl (i,j))]
  · simp only [physicalGauge,Real.norm_eq_abs,abs_div,abs_of_pos B.X_pos]
    apply (div_lt_one B.X_pos).mpr
    rw [abs_of_nonneg ((E.start.state ω).property.1 i)]
    have h := B.close_x ω hω i
    have hm := le_max_left (mindActivity (E.start.state ω).val i) (1-E.mind.activity.g)
    linarith [B.bx_nonneg]
  · simp only [physicalGauge,Real.norm_eq_abs,abs_div,abs_of_pos B.V_pos]
    apply (div_lt_one B.V_pos).mpr
    have h := B.close_v ω hω i b τ
    have hn := mul_nonneg B.Kv_nonneg H.coe_nonneg
    linarith [B.allowance_pos (.inr (.inr (.inl (i,b,τ))))]
  · simp [physicalGauge]

/-- Up to the state boundary the complete physical box follows from its
coordinate gauge and D4. Initial and trace bounds are proved at zero too. -/
theorem box_before {ω : Ω} (hω : ω ∈ B.stream) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) H)
    (hstop : (t.toNNReal : WithTop ℝ≥0) ≤ stateExit E B.X B.W B.V ω) :
    InIntegratedBox B.X B.Xr B.W B.V ((E.supportHistory ω).state t) := by
  let G := E.supportHistory ω
  have gauge (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖physicalGauge B.X B.W B.V (G.state s)‖ ≤ 1 := by
    by_cases hz : s = 0
    · subst s
      rw [physicalGlobal_state_zero G]
      exact (B.initial_gauge hω).le
    · have hp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hz)
      have he := E.norm_le_of_le_ownRangeExit (physicalGauge_continuous B.X B.W B.V)
        ω (Real.toNNReal_pos.mpr hp) ((WithTop.coe_le_coe.mpr
          (Real.toNNReal_le_toNNReal hs.2)).trans hstop)
      exact he
  have coords (s : ℝ) (hs : s ∈ Icc 0 t) :
      (∀ i, mindActivity (G.state s) i ≤ B.X) ∧
      (∀ i j, |mindRelation (G.state s) i j| ≤ B.W) ∧
      (∀ i b τ, |mindValue (G.state s) i b τ| ≤ B.V) := by
    have hn := fun c ↦ (norm_le_pi_norm (physicalGauge B.X B.W B.V (G.state s)) c).trans (gauge s hs)
    refine ⟨fun i ↦ ?_,fun i j ↦ ?_,fun i b τ ↦ ?_⟩
    · have he := hn (.inr (.inl i))
      simp only [physicalGauge,Real.norm_eq_abs,abs_div,abs_of_pos B.X_pos] at he
      exact (le_abs_self _).trans ((div_le_one B.X_pos).mp he)
    · have he := hn (.inl (i,j))
      simp only [physicalGauge,Real.norm_eq_abs,abs_div,abs_of_pos B.W_pos] at he
      exact (div_le_one B.W_pos).mp he
    · have he := hn (.inr (.inr (.inl (i,b,τ))))
      simp only [physicalGauge,Real.norm_eq_abs,abs_div,abs_of_pos B.V_pos] at he
      exact (div_le_one B.V_pos).mp he
  have hc := coords t ⟨ht.1,le_rfl⟩
  refine ⟨fun i ↦ ⟨(G.realPath t).property.1 i,hc.1 i⟩,fun i l ↦ ⟨(G.realPath t).property.2 i l,?_⟩,hc.2⟩
  exact G.trace_le ht.1 B.trace_cap (by rw [physicalGlobal_state_zero G]; exact B.trace_start ω hω)
    (fun s hs i ↦ (coords s hs).1 i) i l

/-- The strict physical faces close before either exit, from the original
stopped innovations. This pays actual entering W/v and full II/III. -/
theorem strict_faces {ω : Ω} (hgood : E.own.data.toPhysicalNoiseData.Good ω)
    (hω : ω ∈ B.stream)
    (hnoise : ∀ c t, t ≤ H →
      |stoppedProcess (E.linearNoise (Pi.single c 1)) B.jointExit t ω| < B.allowance c)
    {t : ℝ≥0} (ht : t ≤ H) (hs : (t : WithTop ℝ≥0) ≤ B.jointExit ω) :
    ‖physicalGauge B.X B.W B.V ((E.supportHistory ω).path t).val‖ < 1 ∧
      ‖scaledInnovation E B.allowance t ω‖ < 1 := by
  classical
  let G := E.supportHistory ω
  have noise (s : ℝ≥0) (hst : s ≤ t) (c : CoordinateIndex (Fin N) n T Λ) :
      |G.driver s c| < B.allowance c := by
    have hn := hnoise c s (hst.trans ht)
    rw [coordinate_linear,stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hst).trans hs)] at hn
    rwa [E.own_driver_eq hgood]
  have box (s : ℝ) (hst : s ∈ Icc (0 : ℝ) (t : ℝ)) : InIntegratedBox B.X B.Xr B.W B.V (G.state s) :=
    B.box_before hω ⟨hst.1,hst.2.trans (by exact_mod_cast ht)⟩
      ((WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hst.2)).trans
        (hs.trans (min_le_left _ _)))
  have ax (i : Fin N) : mindActivity (G.state t) i < B.X := by
    have ha := G.activity_near_targetConv i (t1 := (t : ℝ))
      (fun s hst ↦ (noise s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hst.2) _).le.trans
        (B.allowance_x i)) t ⟨t.coe_nonneg,le_rfl⟩
    have hc := G.targetConv_le i t.coe_nonneg
    rw [physicalGlobal_state_zero G] at hc
    change G.targetConv i t ≤ max (mindActivity (E.start.state ω).val i) (1-E.mind.activity.g) at hc
    have hm := B.close_x ω hω i
    linarith [(abs_le.mp ha).2,B.bx_nonneg]
  have rel (i j : Fin N) : |mindRelation (G.state t) i j| < B.W := by
    have hc := G.coord_bound (.inl (i,j)) rfl t.coe_nonneg (K := B.KW) (fun s hst ↦
      B.relation_cap (G.realPath s) (box s ⟨hst.1.le,hst.2.le⟩) _ _ (G.input_nonneg s)
        (B.input_mem hgood hω ⟨hst.1.le,hst.2.le.trans (by exact_mod_cast ht)⟩) (G.pulse_mem s) i j)
    rw [physicalGlobal_state_zero G] at hc
    have hn := noise t le_rfl (.inl (i,j))
    have hbill := B.close_W ω hω i j
    have hm := mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ H by exact_mod_cast ht) B.KW_nonneg
    have hab : |mindRelation (G.state t) i j| ≤
        |mindRelation (G.state t) i j-mindRelation (E.start.state ω).val i j|+
          |mindRelation (E.start.state ω).val i j| := by
      simpa only [sub_add_cancel] using abs_add_le
        (mindRelation (G.state t) i j-mindRelation (E.start.state ω).val i j)
        (mindRelation (E.start.state ω).val i j)
    change |mindRelation (G.state t) i j - mindRelation (E.start.state ω).val i j| ≤ _ at hc
    simp only [Real.toNNReal_coe] at hc
    linarith
  have val (i : Fin N) (b : Fin n) (τ : T) : |mindValue (G.state t) i b τ| < B.V := by
    have hc := G.coord_bound (.inr (.inr (.inl (i,b,τ)))) rfl t.coe_nonneg (K := B.Kv) (fun s hst ↦
      B.value_cap (G.realPath s) (box s ⟨hst.1.le,hst.2.le⟩) _ _ (G.input_nonneg s)
        (B.input_mem hgood hω ⟨hst.1.le,hst.2.le.trans (by exact_mod_cast ht)⟩) (G.pulse_mem s) i b τ)
    rw [physicalGlobal_state_zero G] at hc
    have hn := noise t le_rfl (.inr (.inr (.inl (i,b,τ))))
    have hbill := B.close_v ω hω i b τ
    have hm := mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ H by exact_mod_cast ht) B.Kv_nonneg
    have hab : |mindValue (G.state t) i b τ| ≤
        |mindValue (G.state t) i b τ-mindValue (E.start.state ω).val i b τ|+
          |mindValue (E.start.state ω).val i b τ| := by
      simpa only [sub_add_cancel] using abs_add_le
        (mindValue (G.state t) i b τ-mindValue (E.start.state ω).val i b τ)
        (mindValue (E.start.state ω).val i b τ)
    change |mindValue (G.state t) i b τ - mindValue (E.start.state ω).val i b τ| ≤ _ at hc
    simp only [Real.toNNReal_coe] at hc
    linarith
  constructor
  · suffices hh : ‖physicalGauge B.X B.W B.V (G.state (t : ℝ))‖ < 1 by
      simpa only [G,PhysicalGlobalData.state,PhysicalGlobalData.realPath,ContinuousMap.coe_mk,
        Real.toNNReal_coe] using hh
    apply (pi_norm_lt_iff zero_lt_one).mpr
    intro c
    rcases c with ⟨i,j⟩ | i | ⟨i,b,τ⟩ | il
    · simpa only [physicalGauge,Real.norm_eq_abs,abs_div,abs_of_pos B.W_pos,
        div_lt_one B.W_pos] using rel i j
    · simp only [physicalGauge,Real.norm_eq_abs,abs_div,abs_of_pos B.X_pos]
      apply (div_lt_one B.X_pos).mpr
      rw [abs_of_nonneg (OwnNoiseToolkit.state_activity_nonneg G t i)]
      exact ax i
    · simpa only [physicalGauge,Real.norm_eq_abs,abs_div,abs_of_pos B.V_pos,
        div_lt_one B.V_pos] using val i b τ
    · simp [physicalGauge]
  · apply (pi_norm_lt_iff zero_lt_one).mpr
    intro c
    simp only [scaledInnovation,Real.norm_eq_abs,abs_div,abs_of_pos (B.allowance_pos c)]
    exact (div_lt_one (B.allowance_pos c)).mpr (noise t le_rfl c)

/-- Neither physical boundary nor innovation boundary can be reached when
their common stopped coordinates satisfy the strict primitive allowances. -/
theorem remove_jointExit {ω : Ω} (hgood : E.own.data.toPhysicalNoiseData.Good ω)
    (hω : ω ∈ B.stream)
    (hnoise : ∀ c t, t ≤ H →
      |stoppedProcess (E.linearNoise (Pi.single c 1)) B.jointExit t ω| < B.allowance c) :
    (H : WithTop ℝ≥0) < B.jointExit ω := by
  simp only [jointExit, stateExit, StateExperiment.ownRangeExit, innovationExit]
  apply OwnNoiseToolkit.horizon_lt_jointExit
    (X := fun t ω ↦ physicalGauge B.X B.W B.V ((E.supportHistory ω).path t).val)
    (Y := scaledInnovation E B.allowance) (R := 1) (S := 1) (H := H) (ω := ω)
  · exact (physicalGauge_continuous B.X B.W B.V).comp
      (continuous_subtype_val.comp (E.supportHistory ω).path.continuous)
  · exact scaledInnovation_continuous E B.allowance ω
  · intro t ht hs
    exact B.strict_faces hgood hω hnoise ht hs

def errorProbability : ℝ :=
  min 1 (B.failure + ∑ c, scalarBracketPrice (B.allowance c) (B.Q c))

/-- M8's original state-stopped integrated event, including zero brackets,
the full II/III/D4 faces, and removal of both stops. No independence. -/
theorem event (hH : H ≤ E.horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (H : WithTop ℝ≥0) < B.jointExit ω ∧
        ∀ t ∈ Icc (0 : ℝ) H,
          InIntegratedBox B.X B.Xr B.W B.V ((E.supportHistory ω).state t) ∧
          ∀ c, |(E.supportHistory ω).driver t.toNNReal c| < B.allowance c := by
  classical
  have := E.ground.probability
  let bad (c : CoordinateIndex (Fin N) n T Λ) : Set Ω :=
    {ω | (∃ t ≤ H, B.allowance c ≤
      |stoppedProcess (E.linearNoise (Pi.single c 1)) B.jointExit t ω|) ∧
      stoppedEnergy E (Pi.single c 1) B.jointExit H ω ≤ ENNReal.ofReal (B.Q c)}
  obtain ⟨good,hgm,hsub,hg,hmass⟩ := finite_certificate_event E.ground.μ
    B.stream B.stream_measurable B.stream_mass bad
    (fun c ↦ scalarBracketPrice (B.allowance c) (B.Q c))
    (fun c ↦ own_stopped_bracket_tail E (Pi.single c 1) B.jointExit_stopping
      hH (B.allowance_pos c) (B.Q_nonneg c))
    (physicalBrownian_good_ae E.own.data.toPhysicalNoiseData)
  refine ⟨good,hgm,hsub,hmass,?_⟩
  intro ω hω
  have hgood := (hg ω hω).1
  have hnoise : ∀ c t, t ≤ H →
      |stoppedProcess (E.linearNoise (Pi.single c 1)) B.jointExit t ω| < B.allowance c := by
    intro c t ht
    by_contra hn
    exact (hg ω hω).2 c ⟨⟨t,ht,le_of_not_gt hn⟩,B.jointEnergy ω (hsub hω) c⟩
  have hexit := B.remove_jointExit hgood (hsub hω) hnoise
  refine ⟨hgood,hexit,fun t ht ↦ ⟨?_,fun c ↦ ?_⟩⟩
  · apply B.box_before (hsub hω) ht
    exact ((show (t.toNNReal : WithTop ℝ≥0) ≤ H from
      WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr ht.2)).trans hexit.le).trans (min_le_left _ _)
  · have hn := hnoise c t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)
    rw [coordinate_linear,stoppedProcess_eq_of_le
      ((show (t.toNNReal : WithTop ℝ≥0) ≤ H from WithTop.coe_le_coe.mpr
        (Real.toNNReal_le_iff_le_coe.mpr ht.2)).trans hexit.le)] at hn
    rwa [E.own_driver_eq hgood]

end IntegratedBox
end
end MindFormal.MatchedSaving
