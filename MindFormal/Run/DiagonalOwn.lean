import MindFormal.Run.OwnIntegral
import MindFormal.Run.SupportRecords
import MindFormal.Tools.DiagonalReflection
set_option linter.style.header false

/-! One comparison of diagonal changes of units on the existing experiment.
The concrete transports prove the coefficient and native-test identities used
here. The compared objects are the original StateExperiment and its ordinary
constructor with the image start, on the same ground and world. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace DiagonalOwn
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Fixing activities and traces preserves the physical orthant. -/
theorem physical (b : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hx : ∀ i, b (.inr (.inl i)) = 1)
    (hr : ∀ i l, b (.inr (.inr (.inr (i, l)))) = 1)
    (s : MindState (Fin N) n T Λ) :
    PhysicalMindState (diagonalMap b s) ↔ PhysicalMindState s := by
  simp only [PhysicalMindState, mindActivity, mindTrace, diagonalMap_apply, hx, hr, one_mul]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- The same fixed coordinates make the physical retraction commute with
any diagonal change of the signed coordinates. -/
theorem retract (b : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hx : ∀ i, b (.inr (.inl i)) = 1)
    (hr : ∀ i l, b (.inr (.inr (.inr (i, l)))) = 1)
    (s : MindState (Fin N) n T Λ) :
    (physicalRetract (diagonalMap b s)).val = diagonalMap b (physicalRetract s).val := by
  funext c
  rcases c with ij | (i | (iba | il)) <;>
    simp [physicalRetract, diagonalMap_apply, hx, hr]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- The reciprocal diagonal undoes a map whose factors are nonzero. -/
theorem inverse (b : CoordinateIndex (Fin N) n T Λ → ℝ) (hb : ∀ c, b c ≠ 0)
    (s : MindState (Fin N) n T Λ) :
    diagonalMap (fun c ↦ (b c)⁻¹) (diagonalMap b s) = s := by
  ext c
  simp [diagonalMap_apply, hb]

variable (E : StateExperiment Ω N n T Λ J) (I : EquationInstance N n T Λ J)
  (A : InstanceAdmission I) (b : CoordinateIndex (Fin N) n T Λ → ℝ)
  (hb : ∀ c, b c ≠ 0) (hx : ∀ i, b (.inr (.inl i)) = 1)
  (hr : ∀ i l, b (.inr (.inr (.inr (i, l)))) = 1)
  (hs : I.sensed = E.mind.sensed)
  (hA : ∀ z, I.amplitude z = diagonalRows b
    (E.mind.amplitude (diagonalMap (fun c ↦ (b c)⁻¹) z.1, z.2)))

/-- The existing experiment constructor with image start and transported
primitives. Its finite row bounds are derived, retaining the same ground,
world, horizon and clamps. No run or record identity is a constructor field. -/
def experiment : StateExperiment Ω N n T Λ J where
  mind := I
  admission := A
  ground := E.ground
  completed := E.completed
  world := {
    world := E.world.world
    causal := E.world.causal
    nonnegative := E.world.nonnegative
    off_sensed := by simpa only [hs] using E.world.off_sensed }
  start := {
    state := fun ω ↦ ⟨diagonalMap b (E.start.state ω).val,
      (physical b hx hr _).mpr (E.start.state ω).property⟩
    measurable := (diagonalMap b).continuous.measurable.comp E.start.measurable }
  start_sq := (diagonalMap b).comp_memLp' E.start_sq
  horizon := E.horizon
  radius := E.radius
  radius_pos := E.radius_pos
  inputBound := E.inputBound
  allow := E.allow
  allow_pos := E.allow_pos
  bound c := |b c| * E.levelBound
    (‖diagonalMap (fun c ↦ (b c)⁻¹)‖₊ * E.radius) E.inputBound c
  bound_pos c := mul_pos (abs_pos.mpr (hb c)) (E.levelBound_pos _ _ c)
  amp_bound c z hz hzR hzU := by
    have hphys : PhysicalMindState (diagonalMap (fun c ↦ (b c)⁻¹) z.1) :=
      (physical (fun c ↦ (b c)⁻¹) (by simp [hx]) (by simp [hr]) _).mpr hz.1
    have hnorm : ‖diagonalMap (fun c ↦ (b c)⁻¹) z.1‖ ≤
        (‖diagonalMap (fun c ↦ (b c)⁻¹)‖₊ * E.radius : ℝ≥0) :=
      ((diagonalMap (fun c ↦ (b c)⁻¹)).le_opNorm z.1).trans
        (mul_le_mul_of_nonneg_left hzR (norm_nonneg _))
    have hbound := E.levelBound_spec _ E.inputBound c
      (diagonalMap (fun c ↦ (b c)⁻¹) z.1, z.2) ⟨hphys, hz.2⟩ hnorm hzU
    rw [hA z]
    simp only [diagonalRows_apply, mul_pow, ← Finset.mul_sum, sq_abs]
    exact mul_le_mul_of_nonneg_left hbound (sq_nonneg _)

local notation "E'" => experiment E I A b hb hx hr hs hA

include hb hx hr hA in
/-- The primitive amplitude map survives physical retraction and all focus
interpolation branches, at every real argument. -/
theorem extendedAmplitude (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
    I.extendedAmplitude (u, q, diagonalMap b s) =
      diagonalRows b (E.mind.extendedAmplitude (u, q, s)) := by
  funext c j
  simp only [EquationInstance.extendedAmplitude, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, diagonalRows_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  simp only [instanceArgs, hA, retract b hx hr, inverse b hb, diagonalRows_apply]
  ring

variable (hpause : I.pause = E.mind.pause)
  (hg : ∀ c s i, 0 ≤ E.mind.reads.guards c (physicalRetract s) i ↔
    0 ≤ I.reads.guards c (physicalRetract (diagonalMap b s)) i)
  (hv : ∀ c s i j, E.mind.reads.scores c (physicalRetract s) i ≤
      E.mind.reads.scores c (physicalRetract s) j ↔
    I.reads.scores c (physicalRetract (diagonalMap b s)) i ≤
      I.reads.scores c (physicalRetract (diagonalMap b s)) j)
  (hD : ∀ u q s, assembledDrift (extendMindData I.drift) u q (diagonalMap b s) =
    diagonalMap b (assembledDrift (extendMindData E.mind.drift) u q s))
include A hb hx hr hs hA hpause hg hv hD

/-- The actual levels compare through the diagonal up to the first exit
of the original state from either its own box or the inverse image box. -/
theorem level_state_map (k : ℕ) :
    ∀ᵐ ω ∂E.ground.μ,
      (∀ j, StateMindData.StagesAgree (E.bridge.level k) ((E').bridge.level k)
        j ω (StateMindData.imageExit (E.bridge.level k) ((E').bridge.level k) b ω)) ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤
          StateMindData.imageExit (E.bridge.level k) ((E').bridge.level k) b ω →
        ((E').bridge.level k).finalStage.state t ω =
          diagonalMap b ((E.bridge.level k).finalStage.state t ω) := by
  apply StateMindData.state_box_map (M := E.bridge.level k) ((E').bridge.level k) b hb
    rfl rfl rfl rfl hpause rfl rfl rfl rfl
  · intro p hp t
    change reflectPath floorRanges.pathReflection E.horizon
        (fun s ↦ diagonalMap b (p s)) t =
      diagonalMap b (reflectPath floorRanges.pathReflection E.horizon p t)
    rw [floorRanges_pathReflection]
    apply reflectPath_diagonal b mindFloor _ E.horizon hp t
    intro c hc
    rcases c with ij | (i | (iba | il)) <;> simp [mindFloor] at hc
    exact hx i
  · exact hg
  · exact hv
  · exact hD
  · exact extendedAmplitude E I b hb hx hr hA

/-- The two independently constructed own states are images almost surely,
throughout the horizon. Both level families are allowed their different
state clamp boxes; continuity and nonexplosion remove both clamps. -/
theorem own_state :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      (((E').supportHistory ω).path t).val =
        diagonalMap b (((E.supportHistory ω).path t).val) := by
  filter_upwards [E.own_ident, (E').own_ident,
    E.eventually_level_survives, (E').eventually_level_survives,
    ae_all_iff.mpr (fun k ↦ level_state_map E I A b hb hx hr hs hA hpause hg hv hD k)] 
    with ω hown hown' hsurv hsurv' hmap
  have hc : Continuous (fun t ↦ diagonalMap b (((E.supportHistory ω).path t).val)) :=
    (diagonalMap b).continuous.comp (continuous_subtype_val.comp
      (E.supportHistory ω).path.continuous)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := E.horizon)).exists_bound_of_continuousOn
    hc.continuousOn
  obtain ⟨m, hm⟩ := exists_nat_gt C
  obtain ⟨k, hk, hk', hmk⟩ := (hsurv.and (hsurv'.and (eventually_ge_atTop m))).exists
  have hst : ∀ s : ℝ≥0, s ≤ E.horizon →
      (((E.supportHistory ω).path s).val) = (E.bridge.level k).finalStage.state s ω :=
    fun s hs ↦ ((hown.2 k).1 s hs ((WithTop.coe_le_coe.mpr hs).trans hk)).2.1
  have hexit : (E.horizon : WithTop ℝ≥0) ≤ StateMindData.imageExit
      (E.bridge.level k) ((E').bridge.level k) b ω := by
    change _ ≤ min _ _
    apply le_min
    · exact hk.trans (min_le_left _ _)
    · apply le_of_lt
      apply not_le.mp
      intro he
      obtain ⟨s, hs, hb⟩ := (exitTime_le_iff
        (Z := fun t ω ↦ diagonalMap b ((E.bridge.level k).finalStage.state t ω))
        (R := ((E').bridge.level k).radius) (ω := ω)
        ((diagonalMap b).continuous.comp ((E.bridge.level k).finalStage.cont ω))
        E.horizon).mp he
      change (((E').bridge.level k).radius : ℝ) ≤
        ‖diagonalMap b ((E.bridge.level k).finalStage.state s ω)‖ at hb
      rw [← hst s hs] at hb
      have hbound := hC s ⟨zero_le, hs⟩
      have hmk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
      change (E.radius : ℝ) + (k : ℝ) ≤
        ‖diagonalMap b (((E.supportHistory ω).path s).val)‖ at hb
      have hrad := E.radius.coe_nonneg
      linarith
  intro t ht
  exact (((hown'.2 k).1 t ht ((WithTop.coe_le_coe.mpr ht).trans hk')).2.1).trans
    ((hmap k).2 t ((WithTop.coe_le_coe.mpr ht).trans hexit)) |>.trans
      (congrArg (diagonalMap b) (hst t ht).symm)


/-- Every native slot of both clocks agrees on every prefix horizon,
including all absence markers. These are the own runs' measured records. -/
theorem own_records :
    ∀ᵐ ω ∂E.ground.μ, ∀ H : ℝ≥0, H ≤ E.horizon → ∀ c k,
      (E').supportRecord H c k ω = E.supportRecord H c k ω := by
  filter_upwards [own_state E I A b hb hx hr hs hA hpause hg hv hD]
    with ω hstate H hH c k
  let G := E.supportHistory ω
  let G' := (E').supportHistory ω
  have hpath (u : ℝ) (hu : u ∈ Icc 0 (H : ℝ)) :
      G'.realPath u = physicalRetract (diagonalMap b (G.realPath u).val) := by
    apply Subtype.ext
    rw [physicalRetract_of_physical ((physical b hx hr _).mpr (G.realPath u).property)]
    exact hstate u.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hu.2).trans hH)
  have hp (u : ℝ) : physicalRetract (G.realPath u).val = G.realPath u :=
    Subtype.ext (physicalRetract_of_physical (G.realPath u).property)
  have he := native_history_order_eq (G.native H c) (G'.native H c)
    (fun u hu i ↦ by
      have h := hg c (G.realPath u).val i
      rw [hp, ← hpath u hu] at h
      exact h)
    (fun u hu i j ↦ by
      have h := hv c (G.realPath u).val i j
      rw [hp, ← hpath u hu] at h
      exact h) (congrFun hpause c)
  rw [StateExperiment.support_record_eq, StateExperiment.support_record_eq]
  have he' := congrArg (fun h : FiniteActionHistory (Fin N) ↦ h.val k) he
  cases h₁ : ((G'.native H c).search k).event <;>
    cases h₂ : ((G.native H c).search k).event <;>
    first | rfl | simpa only [nativeActionHistory, h₁, h₂, Option.elim] using he'

/-- The equal own records return the same strictly causal world input and
produce the same half-open native focus pulse at every horizon time. -/
theorem own_input_focus :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      ((E').supportHistory ω).input t = (E.supportHistory ω).input t ∧
      ((E').supportHistory ω).pulse t = (E.supportHistory ω).pulse t := by
  classical
  filter_upwards [own_records E I A b hb hx hr hs hA hpause hg hv hD,
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    physicalBrownian_good_ae (E').own.data.toPhysicalNoiseData]
    with ω hrec hgood hgood' t ht
  let G := E.supportHistory ω
  let G' := (E').supportHistory ω
  have hh (c : Bool) : ((G'.toFinite t).coupledHistory c).val =
      ((G.toFinite t).coupledHistory c).val := by
    apply Subtype.ext
    funext k
    exact hrec t ht c k
  constructor
  · rw [physicalGlobal_input_eq G' t t ⟨t.coe_nonneg, le_rfl⟩,
      physicalGlobal_input_eq G t t ⟨t.coe_nonneg, le_rfl⟩, hh false]
    change (if (E').own.data.toPhysicalNoiseData.Good ω then _ else 0) =
      (if E.own.data.toPhysicalNoiseData.Good ω then _ else 0)
    simp only [hgood, hgood', ite_true]
    rfl
  · funext i
    rw [physicalGlobal_pulse_eq G' t t ⟨t.coe_nonneg, le_rfl⟩,
      physicalGlobal_pulse_eq G t t ⟨t.coe_nonneg, le_rfl⟩, hh true]
    change historyPulse (I.pause true) _ _ _ = historyPulse (E.mind.pause true) _ _ _
    rw [hpause]

/-- The entire own loading, with every source and cross-loading, is
carried by the same diagonal at every time through the horizon. -/
theorem own_loading :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      (E').ownLoading ω t = diagonalRows b (E.ownLoading ω t) := by
  filter_upwards [own_state E I A b hb hx hr hs hA hpause hg hv hD,
    own_input_focus E I A b hb hx hr hs hA hpause hg hv hD] with ω hst hio t ht
  simp only [StateExperiment.ownLoading, PhysicalGlobalData.state,
    PhysicalGlobalData.realPath, ContinuousMap.coe_mk, Real.toNNReal_coe]
  change I.amplitude (((E').supportHistory ω).path t |>.val,
    ((E').supportHistory ω).input t, ((E').supportHistory ω).pulse t) = _
  rw [hst t ht, (hio t ht).1, (hio t ht).2, hA]
  rw [inverse b hb]

/-- The independently constructed own drivers obey the state map on one
event at every time. The proof uses surviving levels and the actual full
loading rows; relation and value rows need no global amplitude bound. -/
theorem own_driver :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0,
      (E').ownPath t ω = diagonalMap b (E.ownPath t ω) := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  have hi (k : ℕ) (c : CoordinateIndex (Fin N) n T Λ) :=
    ItoFiltration.itoVecCont_scale_of_path hB E.horizon
      ((E').levelRow k c) (E.levelRow k c) (b c)
  have hdr (F : StateExperiment Ω N n T Λ J) (k : ℕ) :
      haveI := F.ground.probability
      ∀ᵐ ω ∂F.ground.μ, ∀ t c, (F.level k).toNoise.noise.driverPath t ω c =
        ItoFiltration.itoVecCont F.ground.brownian F.horizon (F.levelRow k c) t ω := by
    have := F.ground.probability
    have := (F.level k).toNoise.ground.probability
    exact (F.level k).toNoise.noise.driverPath_ae
  filter_upwards [E.ownPath_eq, (E').ownPath_eq,
    E.eventually_level_survives, (E').eventually_level_survives,
    own_loading E I A b hb hx hr hs hA hpause hg hv hD,
    ae_all_iff.mpr fun c ↦ ae_all_iff.mpr fun j ↦ E.levelRow_own_ae c j,
    ae_all_iff.mpr fun c ↦ ae_all_iff.mpr fun j ↦
      (E').levelRow_own_ae c j,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hi k),
    ae_all_iff.mpr (hdr E), ae_all_iff.mpr (hdr (E'))]
    with ω hp hp' hs hs' hl hr hr' hi' hd hd' t
  obtain ⟨k, hk, hk'⟩ := (hs.and hs').exists
  funext c
  change (E').ownPath t ω c = b c * E.ownPath t ω c
  rw [hp k hk, hp' k hk', hd k t c, hd' k t c]
  apply hi' k c t
  filter_upwards [ae_all_iff.mpr fun j ↦ hr c j k hk,
    ae_all_iff.mpr fun j ↦ hr' c j k hk', ae_restrict_mem measurableSet_Ioc]
    with s hrow hrow' hsH _ j
  erw [hrow j, hrow' j, hl s hsH.2]
  rfl

end DiagonalOwn
end
end MindFormal
