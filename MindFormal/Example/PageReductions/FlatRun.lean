import MindFormal.Example.PageReductions.FlatFamily
import MindFormal.Example.PageRun
set_option linter.style.header false

/-! Existing StateExperiment and ConstructedWorld constructors for the
original scalar corners. The interfaces themselves are unchanged. -/
namespace MindFormal.PageReductions.Flat
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N K : ℕ}

def world (P : Parameters N) (G : EquationGround Ω (Coord N))
    (menu : Fin K → Fin N → ℝ) (hm : ∀ k, 0 ≤ menu k)
    (select : ℝ → FiniteActionHistory (Fin N) → Fin K)
    (hs : Measurable (Function.uncurry select)) : ConstructedWorld (mind P) G where
  world := fun t h _ ↦ PageFamily.inputRead menu select t h
  causal := {
    joint := (PageFamily.inputRead_measurable menu select hs).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd))
    history_progressive := fun _ ↦ (PageFamily.inputRead_measurable menu select hs).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨∑ k, ‖menu k‖, Finset.sum_nonneg (fun k _ ↦ norm_nonneg (menu k)),
        fun t _ ↦ PageFamily.inputRead_bound menu select t (actionPast t h)⟩ }
  nonnegative := fun _ h _ t _ ↦ hm (select t (actionPast t h))
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

def zeroState : PhysicalState N 1 Unit Unit := ⟨0, by
  constructor <;> intros <;> simp [mindActivity, mindTrace]⟩

def experimentWorld (P : Parameters N) (G : EquationGround Ω (Coord N))
    (hG : CompletedEquationGround G) (H : ℝ≥0)
    (W : ConstructedWorld (mind P) G) :
    StateExperiment Ω N 1 Unit Unit (Coord N) where
  mind := mind P
  admission := admission P
  ground := G
  completed := hG
  world := W
  start := ⟨fun _ ↦ zeroState, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := H
  radius := 1
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := P.noise
  bound_pos := fun _ ↦ P.noise_pos _
  amp_bound := by
    intro c z _ _ _
    have hh (c : Coord N) :
        (∑ j, (if j = P.source c then P.noise c else 0)^2) = (P.noise c)^2 := by
      simp only [ite_pow, zero_pow (by decide : 2 ≠ 0)]
      rw [Finset.sum_eq_single (P.source c)]
      · simp only [ite_true]
      · intro b _ hb
        exact ite_eq_right_iff.mpr (fun he ↦ (hb he).elim)
      · simp
    rcases c with c | (c | (c | c))
    · exact (hh _).le
    · exact (hh _).le
    · exact (hh _).le
    · simpa [mind, matrix] using sq_nonneg (P.noise (.inr (.inr (.inr c))))

/-- The source's scalar sum delivery. -/
def sumDelivery : (Fin N → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) where
  toFun := fun u _ ↦ ∑ i, u i
  map_add' := by intros; ext i; simp [Finset.sum_add_distrib]
  map_smul' := by intros; ext i; simp [Finset.mul_sum]

theorem sumDelivery_nonnegative (u : Fin N → ℝ) (hu : 0 ≤ u) : 0 ≤ sumDelivery u :=
  fun _ ↦ by
    change 0 ≤ ∑ i, u i
    exact Finset.sum_nonneg fun i _ ↦ hu i

/-- On the solver's full-measure set, every larger finite native history
gives the original received input by the world's strict-past read. This is
the common argument used by the bank and learned-role constructions. -/
theorem input_from_native_history (P : Parameters N) (B : EquationGround Ω (Coord N))
    (hB : CompletedEquationGround B) (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)
    (hω : (experimentWorld P B hB H W).own.data.toPhysicalNoiseData.Good ω)
    (R : ℝ≥0) (t : ℝ) (ht : t ∈ Icc 0 (R : ℝ)) :
    ((experimentWorld P B hB H W).supportHistory ω).input t =
      strictPastInput W.world t
        ((((experimentWorld P B hB H W).supportHistory ω).toFinite R).coupledHistory false).val
          ω := by
  let G := (experimentWorld P B hB H W).supportHistory ω
  rw [physicalGlobal_input_eq G R t ht]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1]
  change (if (experimentWorld P B hB H W).own.data.toPhysicalNoiseData.Good ω then
    W.world t (actionPast t ((G.toFinite R).coupledHistory false).val) ω else 0) = _
  rw [ite_eq_left hω]
  rfl


end
end MindFormal.PageReductions.Flat
