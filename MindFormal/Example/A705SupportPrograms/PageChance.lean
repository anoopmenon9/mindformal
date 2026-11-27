import MindFormal.Example.A705SupportPrograms.PageGates
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false
set_option linter.style.longLine false

/-! 25.7 part 5's bill on the lesson world: the preparation certificate is the event that none of
the twelve activity/relation innovations reaches `𝔟` from zero by `1.5`; each gate block's
certificate is the event that none reaches `.001` from the block's start, at block starts read
from the record's own act times. Each costs at most the twelve-row Brownian maximum price. -/
namespace MindFormal.A705SupportPrograms.Page
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The twelve activity/relation rows. -/
abbrev Row := Fin 3 ⊕ (Fin 3 × Fin 3)

def rowCoord : Row → CoordinateIndex (Fin 3) 2 Unit Unit
  | .inl i => .inr (.inl i)
  | .inr ij => .inl ij

theorem card_row : Fintype.card Row = 12 := by simp [Row]

theorem loadNormSq_row (ς : ℝ) (d : Row) : loadNormSq (PageFamily.matrix (N := 3) ς (rowCoord d)) = ς ^ 2 := by
  unfold loadNormSq
  rw [Finset.sum_eq_single (rowCoord d)]
  · rcases d with i | ij <;> simp [rowCoord, PageFamily.matrix]
  · intro j _ hj
    rcases d with i | ij <;> simp only [rowCoord] at hj ⊢ <;> simp [PageFamily.matrix, hj]
  · simp

/-- The twelve-row price at allowance `b` over duration `h`, for the controller's loadings. -/
theorem row_price (ς : ℝ) (hς : 0 < ς) (b : ℝ) (h : ℝ) :
    ∑ d ∈ Finset.univ.filter (fun d : Row ↦
        (PageFamily.constantNoise (PageBank.parameters ς hς)).matrix (rowCoord d) ≠ 0),
        2 * Real.exp (-(b ^ 2 / (2 * loadNormSq
          ((PageFamily.constantNoise (PageBank.parameters ς hς)).matrix (rowCoord d)) * h))) ≤
      24 * Real.exp (-(b ^ 2 / (2 * ς ^ 2 * h))) := by
  have hl (d : Row) : loadNormSq ((PageFamily.constantNoise (PageBank.parameters ς hς)).matrix
      (rowCoord d)) = ς ^ 2 := loadNormSq_row ς d
  simp only [hl]
  calc _ ≤ ∑ _d : Row, 2 * Real.exp (-(b ^ 2 / (2 * ς ^ 2 * h))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_row]; simp; ring

variable {Ω : Type*} [MeasurableSpace Ω] (L : Lesson) (ς : ℝ) (hς : 0 < ς)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)

local notation "E" => experiment L ς hς G hG H

/-- The preparation's failure event. -/
def prepBad : Set Ω := (E).ownExcursion rowCoord (fun _ ↦ bPrep) (fun _ ↦ 0) (3 / 2)

theorem smallNoise_of_good {ω : Ω} (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hb : ω ∉ prepBad L ς hς G hG H) : SmallNoise ((E).supportHistory ω) (3 / 2) bPrep := by
  intro r hr
  have h0 (c : CoordinateIndex (Fin 3) 2 Unit Unit) :
      ((E).supportHistory ω).driver (0 : ℝ≥0) c = 0 := by
    rw [((E).supportHistory ω).driver_zero]; rfl
  have hd (d : Row) := (E).driver_of_no_excursion rowCoord (fun _ ↦ bPrep) hω hb
    (r := r) ⟨by simpa using hr.1, by simpa using hr.2⟩ d
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · have := hd (.inl i); simp only [rowCoord, h0, sub_zero] at this; exact this
  · have := hd (.inr (i, j)); simp only [rowCoord, h0, sub_zero] at this; exact this

theorem prep_price (hH : (3 / 2 : ℝ≥0) ≤ H) :
    G.μ.real (prepBad L ς hς G hG H) ≤ 24 * Real.exp (-(bPrep ^ 2 / (2 * ς ^ 2 * (3 / 2)))) := by
  have hp := (E).ownExcursion_probability (PageFamily.constantNoise (PageBank.parameters ς hς))
    rowCoord (fun _ ↦ bPrep) (fun _ ↦ by unfold bPrep; positivity)
    (isStoppingTime_const _ 0) (3 / 2) (by norm_num)
    (Filter.Eventually.of_forall fun _ ↦ by rw [zero_add]; exact hH)
  refine hp.trans ?_
  have := row_price ς hς bPrep ((3 / 2 : ℝ≥0) : ℝ)
  have e : ((3 / 2 : ℝ≥0) : ℝ) = 3 / 2 := by norm_num
  rw [e] at this
  exact this

/-- Act `j`'s probe-window time: its time if at or after the probe's opening, otherwise never. -/
def windowTime (j : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  if ((tProbe.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ ((E).supportHistory ω).hitTime false j then
    ((E).supportHistory ω).hitTime false j else ⊤

theorem windowTime_stopping (j : ℕ) : IsStoppingTime G.filtration (windowTime L ς hς G hG H j) := by
  have hτ := (physicalBrownian_adapted_stopping (E).own.data.toPhysicalNoiseData).2.2.2.2 false j
  change IsStoppingTime G.filtration (fun ω ↦ ((E).supportHistory ω).hitTime false j) at hτ
  intro s
  have hset : {ω | windowTime L ς hς G hG H j ω ≤ s} =
      {ω | ((E).supportHistory ω).hitTime false j ≤ s} ∩
        {ω | ((tProbe.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ ((E).supportHistory ω).hitTime false j} := by
    ext ω
    simp only [windowTime, mem_ofPred_eq, mem_inter_iff]
    split_ifs with h
    · exact ⟨fun h' ↦ ⟨h', h⟩, fun h' ↦ h'.1⟩
    · simp only [h, and_false, iff_false]
      exact WithTop.not_top_le_coe s
  rw [hset]
  by_cases hs : tProbe.toNNReal ≤ s
  · refine (hτ s).inter ?_
    have hlt := hτ.measurableSet_lt tProbe.toNNReal
    have : {ω | ((tProbe.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ ((E).supportHistory ω).hitTime false j} =
        {ω | ((E).supportHistory ω).hitTime false j < tProbe.toNNReal}ᶜ := by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff]; exact not_lt.symm
    rw [this]
    exact (G.filtration.mono hs _ hlt).compl
  · have : {ω | ((E).supportHistory ω).hitTime false j ≤ s} ∩
        {ω | ((tProbe.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ ((E).supportHistory ω).hitTime false j} = ∅ := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      exact hs (WithTop.coe_le_coe.mp (h2.trans h1))
    rw [this]; exact @MeasurableSet.empty Ω (G.filtration s)

/-- The probe clock: the first recorded act in the probe window among the first `M` slots,
capped at the deadline. -/
def probeClockW (M : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  min ((tDead.toNNReal : ℝ≥0) : WithTop ℝ≥0) ((Finset.range M).inf fun j ↦ windowTime L ς hς G hG H j ω)

theorem probeClockW_stopping (M : ℕ) : IsStoppingTime G.filtration (probeClockW L ς hς G hG H M) := by
  have hinf : ∀ M, IsStoppingTime G.filtration
      (fun ω ↦ (Finset.range M).inf fun j ↦ windowTime L ς hς G hG H j ω) := by
    intro M
    induction M with
    | zero =>
      intro s
      have : {ω : Ω | (Finset.range 0).inf (fun j ↦ windowTime L ς hς G hG H j ω) ≤ (s : WithTop ℝ≥0)} = ∅ := by
        ext ω; simp only [Finset.range_zero, Finset.inf_empty, mem_ofPred_eq, mem_empty_iff_false,
          iff_false]; exact WithTop.not_top_le_coe s
      rw [this]; exact @MeasurableSet.empty Ω (G.filtration s)
    | succ M ih =>
      simp only [Finset.range_add_one, Finset.inf_insert]
      exact (windowTime_stopping L ς hς G hG H M).min ih
  exact (isStoppingTime_const G.filtration _).min (hinf M)

theorem probeClockW_le (M : ℕ) (ω : Ω) :
    probeClockW L ς hς G hG H M ω ≤ ((tDead.toNNReal : ℝ≥0) : WithTop ℝ≥0) := min_le_left _ _

/-- The probe clock as a finite time. -/
def probeClock (M : ℕ) (ω : Ω) : ℝ≥0 := (probeClockW L ς hς G hG H M ω).untopD 0

theorem coe_probeClock (M : ℕ) (ω : Ω) :
    ((probeClock L ς hς G hG H M ω : ℝ≥0) : WithTop ℝ≥0) = probeClockW L ς hς G hG H M ω := by
  unfold probeClock
  have h := probeClockW_le L ς hς G hG H M ω
  generalize probeClockW L ς hς G hG H M ω = x at h ⊢
  induction x using WithTop.recTopCoe with
  | top => exact absurd h (WithTop.not_top_le_coe _)
  | coe x => rfl

theorem probeClock_stopping (M : ℕ) :
    IsStoppingTime G.filtration (fun ω ↦ ((probeClock L ς hς G hG H M ω : ℝ≥0) : WithTop ℝ≥0)) := by
  simp only [coe_probeClock]
  exact probeClockW_stopping L ς hς G hG H M

theorem probeClock_le (M : ℕ) (ω : Ω) : (probeClock L ς hς G hG H M ω : ℝ) ≤ tDead := by
  have h := probeClockW_le L ς hς G hG H M ω
  rw [← coe_probeClock] at h
  have := WithTop.coe_le_coe.mp h
  have h2 : ((tDead.toNNReal : ℝ≥0) : ℝ) = tDead :=
    Real.coe_toNNReal _ (by unfold tDead tProbe dTeach; norm_num)
  rw [← h2]; exact_mod_cast this

/-- Gate block `m` starts `m` releases after the probe clock. -/
def blockClock (M m : ℕ) (ω : Ω) : ℝ≥0 := probeClock L ς hς G hG H M ω + m * (1 / 5)

theorem blockClock_stopping (M m : ℕ) :
    IsStoppingTime G.filtration (fun ω ↦ ((blockClock L ς hς G hG H M m ω : ℝ≥0) : WithTop ℝ≥0)) := by
  simpa only [blockClock, WithTop.coe_add] using
    isStoppingTime_add_const (probeClock_stopping L ς hς G hG H M) (m * (1 / 5))

/-- Gate block `m`'s failure event. -/
def gateBad (M m : ℕ) : Set Ω :=
  (E).ownExcursion rowCoord (fun _ ↦ 1 / 1000) (blockClock L ς hς G hG H M m) (1 / 5)

theorem gate_price (M m : ℕ) (hH : tDead + (m + 1) * (1 / 5) ≤ H) :
    G.μ.real (gateBad L ς hς G hG H M m) ≤
      24 * Real.exp (-((1 / 1000) ^ 2 / (2 * ς ^ 2 * (1 / 5)))) := by
  have hp := (E).ownExcursion_probability (PageFamily.constantNoise (PageBank.parameters ς hς))
    rowCoord (fun _ ↦ 1 / 1000) (fun _ ↦ by norm_num)
    (blockClock_stopping L ς hς G hG H M m) (1 / 5) (by norm_num)
    (Filter.Eventually.of_forall fun ω ↦ by
      have h1 := probeClock_le L ς hς G hG H M ω
      change ((probeClock L ς hς G hG H M ω + m * (1 / 5) + 1 / 5 : ℝ≥0)) ≤ H
      rw [← NNReal.coe_le_coe]
      push_cast
      linarith)
  refine hp.trans ?_
  have := row_price ς hς (1 / 1000) ((1 / 5 : ℝ≥0) : ℝ)
  have e : ((1 / 5 : ℝ≥0) : ℝ) = 1 / 5 := by norm_num
  rw [e] at this
  exact this

theorem gateNoise_of_good {ω : Ω} (M n : ℕ) (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ m < n, ω ∉ gateBad L ς hς G hG H M m) :
    GateNoise ((E).supportHistory ω) (probeClock L ς hς G hG H M ω) n := by
  intro m hm r hr
  have hd (d : Row) := (E).driver_of_no_excursion rowCoord (fun _ ↦ 1 / 1000) hω (hb m hm)
    (r := r) (by
      change r ∈ Icc ((probeClock L ς hς G hG H M ω + m * (1 / 5) : ℝ≥0) : ℝ)
        ((probeClock L ς hς G hG H M ω + m * (1 / 5) + 1 / 5 : ℝ≥0) : ℝ)
      push_cast; exact hr) d
  have he : ((probeClock L ς hς G hG H M ω : ℝ) + m * (1 / 5)).toNNReal =
      blockClock L ς hς G hG H M m ω := by
    unfold blockClock
    rw [show ((probeClock L ς hς G hG H M ω : ℝ) + m * (1 / 5)) =
      ((probeClock L ς hς G hG H M ω + m * (1 / 5) : ℝ≥0) : ℝ) by push_cast; ring,
      Real.toNNReal_coe]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [he]; exact hd (.inl i)
  · rw [he]; exact hd (.inr (i, j))

/-- On the record of a probe act `k0` at `τ0` with every earlier act before the window, and
`k0 < M`, the probe clock is `τ0`. -/
theorem probeClock_eq {ω : Ω} (M : ℕ) (B : ℝ≥0) {k0 : ℕ} {τ0 : ℝ} {c : Fin 3} (hk0 : k0 < M)
    (he : ((((E).supportHistory ω).native B false).search k0).event = some (τ0, c))
    (hτ0 : τ0 ∈ Icc tProbe tDead)
    (hbefore : ∀ j < k0, ∃ τ i, ((((E).supportHistory ω).native B false).search j).event =
      some (τ, i) ∧ τ < tProbe) :
    (probeClock L ς hς G hG H M ω : ℝ) = τ0 := by
  set R := (E).supportHistory ω
  have hτ00 : 0 ≤ τ0 := by have := hτ0.1; unfold tProbe dTeach at this; linarith
  have hglob {j : ℕ} {τ : ℝ} {i : Fin 3} (hj : ((R.native B false).search j).event = some (τ, i)) :
      R.event false j = some (τ, i) := by
    rw [physicalGlobal_native_event, physicalGlobal_event_eq] at hj
    exact ((censorNativeEvent_some _ _ _).mp hj).1
  have hhit {j : ℕ} {τ : ℝ} {i : Fin 3} (hj : ((R.native B false).search j).event = some (τ, i)) :
      R.hitTime false j = ((τ.toNNReal : ℝ≥0) : WithTop ℝ≥0) := by
    rw [PhysicalGlobalData.hitTime, hglob hj]; rfl
  have hB0 : τ0 ≤ B := ((((R.native B false).search k0).attained τ0 c he).2.1)
  have hwin : windowTime L ς hς G hG H k0 ω = ((τ0.toNNReal : ℝ≥0) : WithTop ℝ≥0) := by
    unfold windowTime
    change (if _ ≤ R.hitTime false k0 then R.hitTime false k0 else ⊤) = _
    rw [hhit he]
    exact ite_eq_left_iff.mpr (fun hn ↦ absurd (WithTop.coe_le_coe.mpr (Real.toNNReal_le_toNNReal hτ0.1)) hn)
  have hge : ∀ j ∈ Finset.range M, ((τ0.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ windowTime L ς hς G hG H j ω := by
    intro j _
    rcases lt_trichotomy j k0 with hlt | heq | hgt
    · obtain ⟨τ, i, hej, hτ⟩ := hbefore j hlt
      unfold windowTime
      change _ ≤ (if _ ≤ R.hitTime false j then R.hitTime false j else ⊤)
      rw [hhit hej]
      split_ifs with hle
      · exfalso
        have h1 := WithTop.coe_le_coe.mp hle
        have h2 : τ.toNNReal < tProbe.toNNReal := by
          apply Real.toNNReal_lt_toNNReal_iff_of_nonneg _ |>.mpr hτ
          have h0 := event_time_ge (R.native B false) j τ i hej
          exact le_trans (mul_nonneg (Nat.cast_nonneg _) (R.native B false).positive_pause.le) h0
        exact absurd h1 (not_le.mpr h2)
      · exact le_top
    · subst heq; rw [hwin]
    · unfold windowTime
      change _ ≤ (if _ ≤ R.hitTime false j then R.hitTime false j else ⊤)
      split_ifs with hif
      · cases hj : ((R.native B false).search j).event with
        | some q =>
          have := event_time_mono (R.native B false) hgt he hj
          rw [hhit hj]
          exact WithTop.coe_le_coe.mpr (Real.toNNReal_le_toNNReal (by linarith [(R.native B false).positive_pause]))
        | none =>
          -- the global event is beyond the horizon or absent
          unfold PhysicalGlobalData.hitTime
          cases hg : R.event false j with
          | none => exact le_top
          | some q =>
            have hj' := hj
            rw [physicalGlobal_native_event, physicalGlobal_event_eq, hg] at hj'
            by_cases hq : q.1 ≤ (B : ℝ)
            · simp [censorNativeEvent, hq] at hj'
            · change ((τ0.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ ((q.1.toNNReal : ℝ≥0) : WithTop ℝ≥0)
              exact WithTop.coe_le_coe.mpr (Real.toNNReal_le_toNNReal (by linarith [not_le.mp hq]))
      · exact le_top
  have hinf : (Finset.range M).inf (fun j ↦ windowTime L ς hς G hG H j ω) =
      ((τ0.toNNReal : ℝ≥0) : WithTop ℝ≥0) :=
    le_antisymm (hwin ▸ Finset.inf_le (Finset.mem_range.mpr hk0)) (Finset.le_inf hge)
  have hcw : probeClockW L ς hς G hG H M ω = ((τ0.toNNReal : ℝ≥0) : WithTop ℝ≥0) := by
    unfold probeClockW
    rw [hinf]
    exact min_eq_right (WithTop.coe_le_coe.mpr (Real.toNNReal_le_toNNReal hτ0.2))
  have := coe_probeClock L ς hς G hG H M ω
  rw [hcw] at this
  have h2 := WithTop.coe_injective this
  rw [h2, Real.coe_toNNReal _ hτ00]

end
end MindFormal.A705SupportPrograms.Page
