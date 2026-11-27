import MindFormal.Example.A617Choice.Family
import MindFormal.Run.A595Carried.FirstReturn
import MindFormal.Run.A617Choice.NativeVariation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.DescriptionFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The two declared primary ports deliver to their respective kind.
All other sensed ports may carry the specified semantic calibrations. -/
def primaryMap (N : ℕ) (hN : 2 ≤ N) : (Fin N → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  { toFun := fun u b ↦ u ⟨b.val, lt_of_lt_of_le b.isLt hN⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

def parameters (N : ℕ) (hN : 2 ≤ N) {e s : ℝ} (he : 0 < e) (hs : 0 < s) :
    Parameters N where
  activity := ⟨1, 1, 1 / 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  a := e
  m := e
  s := s
  rate := 1
  β := 1 / 2
  awareness := 0
  attention := 0
  action := 0
  pause := fun _ ↦ 1
  outputs := fun _ ↦ true
  saturated := false
  κ := primaryMap N hN
  a_pos := he
  m_pos := he
  s_pos := hs
  rate_pos := by norm_num
  β_pos := by norm_num
  β_lt_one := by norm_num
  awareness_nonneg := le_rfl
  attention_nonneg := le_rfl
  action_nonneg := le_rfl
  pause_pos := fun _ ↦ by norm_num
  κ_nonnegative := fun _ hu b ↦ hu _

/-- Only received base input and the strict-past first action are read.
The nonzero increment changes the actual subsequent stream. -/
def returnRead {N : ℕ} (e : ℝ) (u : Fin N → ℝ)
    (h : FiniteActionHistory (Fin N)) (i : Fin N) : ℝ :=
  u i + if (h.val 0).2 = Sum.inl i then e else 0

theorem return_measurable {N : ℕ} (e : ℝ) (u : Fin N → ℝ) :
    Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦
      returnRead e u (actionPast p.1 p.2)) := by
  apply Measurable.of_eval
  intro i
  have hs : Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦ p.2.val 0) :=
    (measurable_pi_apply 0).comp (measurable_subtype_coe.comp measurable_snd)
  have hp : Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦
      (actionPast p.1 p.2).val 0) :=
    hs.ite (measurableSet_lt hs.fst measurable_fst) measurable_const
  have hm : MeasurableSet {p : ℝ × FiniteActionHistory (Fin N) |
      ((actionPast p.1 p.2).val 0).2 = Sum.inl i} := by
    convert hp.snd ((measurableSet_singleton i).inl_image (β := Unit)) using 1
    ext p
    simp
  apply measurable_const.add
  exact measurable_const.ite hm measurable_const

theorem return_bounds {N : ℕ} {e : ℝ} (he : 0 ≤ e) (u : Fin N → ℝ)
    (hu : 0 ≤ u) (h : FiniteActionHistory (Fin N)) :
    (∀ i, 0 ≤ returnRead e u h i) ∧ ‖returnRead e u h‖ ≤ ‖u‖ + e := by
  refine ⟨fun i ↦ ?_, (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_⟩
  · dsimp [returnRead]
    have hui : 0 ≤ u i := hu i
    split_ifs <;> linarith
  · have hb : |u i| ≤ ‖u‖ := norm_le_pi_norm u i
    dsimp [returnRead]
    split_ifs
    · exact (abs_add_le (u i) e).trans (by rw [abs_of_nonneg he]; linarith)
    · simpa only [add_zero] using hb.trans (by linarith)

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

def world (P : Parameters N) (convex activityOnly : Bool) (u : Fin N → ℝ)
    (hu : 0 ≤ u) (G : EquationGround Ω (Coord N)) :
    ConstructedWorld (mind P convex activityOnly) G where
  world := fun _ h _ ↦ returnRead P.a u h
  causal := {
    joint := (return_measurable P.a u).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd))
    history_progressive := fun _ ↦ (return_measurable P.a u).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    common_bound := .of_forall fun _ _ _ _ _ ↦
      ⟨‖u‖ + P.a, add_nonneg (norm_nonneg u) P.a_pos.le, fun _ _ ↦
        (return_bounds P.a_pos.le u hu _).2⟩ }
  nonnegative := fun _ _ _ _ _ i ↦ (return_bounds P.a_pos.le u hu _).1 i
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

/-- No state enclosure, native winner or successful history is constructor
data. The original solver constructs the complete continuing noisy path. -/
def experiment (P : Parameters N) (convex activityOnly : Bool)
    (X : PhysicalState N 2 Unit Unit) (u : Fin N → ℝ) (hu : 0 ≤ u)
    (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G) :
    StateExperiment Ω N 2 Unit Unit (Coord N) where
  mind := mind P convex activityOnly
  admission := admission P convex activityOnly
  ground := G
  completed := hG
  world := world P convex activityOnly u hu G
  start := ⟨fun _ ↦ X, measurable_const⟩
  start_sq := by
    let := G.probability
    change MemLp (fun _ : Ω ↦ X.val) 2 G.μ
    exact memLp_const _
  horizon := 1
  radius := 2
  radius_pos := by norm_num
  inputBound := (‖u‖ + P.a).toNNReal
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ P.s
  bound_pos := fun _ ↦ P.s_pos
  amp_bound := by
    rintro (c | (c | (c | c))) z _ _ _ <;>
      simp [mind, PageFamily.matrix, apply_ite, sq_nonneg]

theorem own_start (P : Parameters N) (convex activityOnly : Bool)
    (X : PhysicalState N 2 Unit Unit) (u : Fin N → ℝ) (hu : 0 ≤ u)
    (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G) (ω : Ω) :
    ((experiment P convex activityOnly X u hu G hG).supportHistory ω).state 0 = X.val := by
  rw [physicalGlobal_state_zero]
  rfl

/-- A finite computed initial guard/score maximum gives the actual native
first record at zero, for either clock. There is no event premise. -/
theorem own_initial_event (P : Parameters N) (convex activityOnly : Bool)
    (X : PhysicalState N 2 Unit Unit) (u : Fin N → ℝ) (hu : 0 ≤ u)
    (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G)
    (c : Bool) (i : Fin N)
    (hw : NativeWinner ((mind P convex activityOnly).reads.guards c X)
      ((mind P convex activityOnly).reads.scores c X) i) (ω : Ω) (H : ℝ≥0) :
    ((((experiment P convex activityOnly X u hu G hG).supportHistory ω).native H c).search
      0).event = some (0, i) := by
  let R := (experiment P convex activityOnly X u hu G hG).supportHistory ω
  let S := R.native H c
  change NativeWinner (R.reads.guards c X) (R.reads.scores c X) i at hw
  have hstart : R.realPath 0 = X := Subtype.ext (own_start P convex activityOnly X u hu G hG ω)
  let Q := (S.search 0).reindex rfl rfl S.initial_release
  have he : Q.event = some (0, i) := by
    apply (native_event_iff Q i).2
    refine ⟨le_rfl, H.coe_nonneg, ?_, ?_, ?_, ?_⟩
    · simpa only [hstart] using hw.1
    · intro t ht hn
      exact False.elim (not_lt_of_ge ht hn)
    · simpa only [hstart] using hw.2.1
    · simpa only [hstart] using hw.2.2
  exact ((S.search 0).reindex_event rfl rfl S.initial_release).symm.trans he

theorem own_read (P : Parameters N) (convex activityOnly : Bool)
    (X : PhysicalState N 2 Unit Unit) (u : Fin N → ℝ) (hu : 0 ≤ u)
    (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (experiment P convex activityOnly X u hu G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (h : FiniteActionHistory (Fin N)) :
    ((experiment P convex activityOnly X u hu G hG).supportHistory ω).read t h =
      returnRead P.a u h := by
  change (if (experiment P convex activityOnly X u hu G hG).own.data.toPhysicalNoiseData.Good ω
    then returnRead P.a u h else 0) = _
  rw [ite_eq_left hg]

/-- The derived initial act changes its own next received input by the
strictly positive epsilon, on the original solver's full-measure set. -/
theorem own_return_changes (P : Parameters N) (convex activityOnly : Bool)
    (X : PhysicalState N 2 Unit Unit) (u : Fin N → ℝ) (hu : 0 ≤ u)
    (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G) (i : Fin N)
    (hw : NativeWinner ((mind P convex activityOnly).reads.guards false X)
      ((mind P convex activityOnly).reads.scores false X) i) :
    ∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 < t → t ≤ 1 → t ≤ P.pause false →
      ((experiment P convex activityOnly X u hu G hG).supportHistory ω).input t i =
        u i + P.a := by
  filter_upwards [physicalBrownian_good_ae
    (experiment P convex activityOnly X u hu G hG).own.data.toPhysicalNoiseData]
    with ω hg t ht hT hp
  have he := own_initial_event P convex activityOnly X u hu G hG false i hw ω 1
  have h := A595Carried.first_return
    ((experiment P convex activityOnly X u hu G hG).supportHistory ω) 1 i he ⟨ht, hT⟩ hp
  rw [h, own_read P convex activityOnly X u hu G hG ω hg]
  simp [returnRead, A595Carried.firstRecord]

theorem return_zero (e : ℝ) (u : Fin N → ℝ) (h : FiniteActionHistory (Fin N))
    (hh : ChronologicalHistory h) : returnRead e u (actionPast 0 h) = u := by
  funext i
  have hn : ¬ ((h.val 0).1 < 0 ∧ (h.val 0).2 = Sum.inl i) := by
    rintro ⟨ht, hi⟩
    exact (not_lt_of_ge (hh.1 0 i hi)) ht
  simp only [returnRead, actionPast]
  split_ifs with ht hi <;> simp_all [emptyActionSlot]

theorem own_input_zero (P : Parameters N) (convex activityOnly : Bool)
    (X : PhysicalState N 2 Unit Unit) (u : Fin N → ℝ) (hu : 0 ≤ u)
    (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G) (ω : Ω)
    (hg : (experiment P convex activityOnly X u hu G hG).own.data.toPhysicalNoiseData.Good ω) :
    ((experiment P convex activityOnly X u hu G hG).supportHistory ω).input 0 = u := by
  let E := experiment P convex activityOnly X u hu G hG
  unfold PhysicalGlobalData.input
  rw [max_self, Real.toNNReal_zero]
  change (if E.own.data.toPhysicalNoiseData.Good ω
    then returnRead P.a u (actionPast 0
      (((E.supportHistory ω).toFinite 0).coupledHistory false).val) else 0) = u
  rw [ite_eq_left hg]
  exact return_zero _ _ _ (((E.supportHistory ω).toFinite 0).coupledHistory false).property

theorem own_initial_pulse (P : Parameters N) (convex activityOnly : Bool)
    (X : PhysicalState N 2 Unit Unit) (u : Fin N → ℝ) (hu : 0 ≤ u)
    (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G) (i : Fin N)
    (hw : NativeWinner ((mind P convex activityOnly).reads.guards true X)
      ((mind P convex activityOnly).reads.scores true X) i) (ω : Ω) :
    ((experiment P convex activityOnly X u hu G hG).supportHistory ω).pulse 0 =
      heldMode (some i) := by
  have he := own_initial_event P convex activityOnly X u hu G hG true i hw ω 0
  exact A595Carried.first_focus
    ((experiment P convex activityOnly X u hu G hG).supportHistory ω) 0 i he
    ⟨le_rfl, le_rfl⟩ (P.pause_pos true)

end
end MindFormal.A617Choice.DescriptionFamily
