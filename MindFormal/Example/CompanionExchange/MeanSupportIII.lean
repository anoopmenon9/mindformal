import MindFormal.Example.CompanionExchange.MeanSupportPresence
import MindFormal.Run.CompanionExchange.ValueFormula

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange.MeanSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld PageReductions
open CountableScopeRepair CountableContinuationRepair DeterministicBrownianShift.Joint
open scoped NNReal
attribute [local instance] Classical.decEq

theorem presence_rate (singular : Bool) (z : State) (hz : PhysicalMindState z) :
    assembledPresenceRate (mind singular).drift z 0 =
      (mindActivity z 0 - mindTrace z 0 ()) / (1 + mindTrace z 0 ()) ^ 2 := by
  change (∑ l : Unit, canonicalPresenceGradient (PageFamily.presence true)
    (mindTrace z 0) l * 1 * (mindActivity z 0 - mindTrace z 0 l)) = _
  simp only [Fintype.sum_unique, canonicalPresenceGradient]
  rw [PageFamily.presence_fderiv true (mindTrace z 0) (hz.2 0)]
  simp
  ring

theorem value_drift (singular : Bool) (q : Fin 1 → ℝ) (z : State)
    (hz : PhysicalMindState z) (d : Fin 2) :
    assembledDrift (mind singular).drift 0 q z (valueIndex d) =
      (mindTrace z 0 () / (1 + mindTrace z 0 ())) *
        ((mindActivity z 0 - mindTrace z 0 ()) / (1 + mindTrace z 0 ()) ^ 2 -
          mindTrace z 0 () / (1 + mindTrace z 0 ())) * z (valueIndex d) := by
  change PageFamily.presence true (mindTrace z 0) * 1 *
    (0 + ∑ j : Fin 1, (assembledPresenceRate (mind singular).drift z j -
      PageFamily.presence true (mindTrace z j) / 1) * mindValue z j d ()) = _
  rw [Fin.sum_univ_one, presence_rate singular z hz]
  simp only [PageFamily.presence, ite_true, Saturation.ratio,
    mul_one, zero_add, div_one]
  exact (mul_assoc _ _ _).symm

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {singular : Bool} {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : PrimitiveGroup.NativeContinuation (group singular) hB}

theorem native_value_innovation (L : r.Regulator) (H : ℝ≥0) : ∀ᵐ ω ∂μ,
    ∀ d : Fin 2, ∀ t : ℝ≥0, t ≤ H →
      CompleteProjection.coordinateInnovation (complete L) () (valueIndex d) t ω =
        continuousSource hB (valueIndex (if singular then 0 else d)) t ω -
          continuousSource hB (valueIndex (if singular then 0 else d)) 0 ω := by
  have hr := ae_all_iff.mpr fun d : Fin 2 ↦
    A640SharedReports.coordinate_constant_innovation (complete L) () H (valueIndex d)
      (fun j ↦ if j = valueIndex (if singular then 0 else d) then 1 else 0)
      (fun _ _ j ↦ value_loading singular _ d j)
  have hb : ∀ᵐ ω ∂μ, ∀ j t, continuousSource hB j t ω = B j t ω :=
    ae_all_iff.mpr fun j ↦ (hB.brownian j).mk_ae_forall_eq
  filter_upwards [hr, hb] with ω hr hb d t ht
  rw [hr d t ht]
  simp only [ite_mul, one_mul, zero_mul, hb]
  have hh := Finset.sum_eq_single (valueIndex (if singular then 0 else d))
    (s := Finset.univ)
    (f := fun j : Coord ↦ if j = valueIndex (if singular then 0 else d) then
      B j t ω - B j 0 ω else 0)
    (fun j _ hj ↦ by rw [ite_eq_right hj])
    (fun h ↦ (h (Finset.mem_univ _)).elim)
  simpa only [ite_true] using hh

/-- The actual full-III native coordinate equals the integrating-factor
functional of its actual independent original value source. The native
subsystem is neither frozen nor replaced by an assumed success event. -/
theorem native_value_formula (L : r.Regulator) (H : ℝ≥0) : ∀ᵐ ω ∂μ,
    ∀ d : Fin 2, r.path () H ω (valueIndex d) =
      pathValue 1 1 (closedP (originalSubsystem hB ω)) (closedDP (originalSubsystem hB ω))
        H (fun t ↦ continuousSource hB (valueIndex (if singular then 0 else d)) t ω) := by
  filter_upwards [A678NativeEncounter.sharp_path (complete L) () (floor_only L),
    native_subsystem_global L H, native_value_innovation L H, r.initial]
    with ω hs hsub hnoise h0 d
  obtain ⟨P, hd, hstate, hu, _, hw⟩ := hs
  change P.data = (mind singular).drift at hd
  change ∀ t, P.state t = r.path () t.toNNReal ω at hstate
  change ∀ t, P.input t = r.rawInput t.toNNReal ω () at hu
  let w : C(ℝ≥0, ℝ) :=
    ⟨fun t ↦ continuousSource hB (valueIndex (if singular then 0 else d)) t ω,
      continuousSource_continuous hB _ ω⟩
  have hzero : P.state 0 = 0 := by
    rw [hstate, Real.toNNReal_zero]
    exact h0 ()
  have hwriter (s : ℝ) (ht : s ∈ Icc 0 (H : ℝ)) :
      assembledDrift P.data (P.input s) (P.pulse s) (P.state s) (valueIndex d) =
        (closedP (originalSubsystem hB ω) s *
          (closedDP (originalSubsystem hB ω) s - closedP (originalSubsystem hB ω) s)) *
            P.state s (valueIndex d) := by
    have hi : P.input s = 0 := by
      rw [hu]
      rw [native_input_zero]
      rfl
    have hx := congrArg (fun z ↦ mindActivity z 0) (hsub s ht)
    have hr := congrArg (fun z ↦ mindTrace z 0 ()) (hsub s ht)
    change mindActivity (r.path () s.toNNReal ω) 0 =
      closedX (originalSubsystem hB ω) s at hx
    change mindTrace (r.path () s.toNNReal ω) 0 () =
      closedR (originalSubsystem hB ω) s at hr
    rw [hd, hi, value_drift singular _ _ (P.physical s), hstate, hx, hr]
    rfl
  have he (s : ℝ) (ht : s ∈ Icc 0 (H : ℝ)) : P.state s (valueIndex d) =
      (∫ u in (0 : ℝ)..s, (1 * closedP (originalSubsystem hB ω) u *
        (closedDP (originalSubsystem hB ω) u - closedP (originalSubsystem hB ω) u / 1)) *
          P.state u (valueIndex d)) + (w s.toNNReal - w 0) := by
    have hh := P.increment (valueIndex d) rfl le_rfl ht.1
    rw [hzero, hw, hw, Real.toNNReal_zero,
      hnoise d s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2),
      hnoise d 0 (show 0 ≤ H from bot_le)] at hh
    simp only [Pi.zero_apply, sub_zero, sub_self] at hh
    rw [hh]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    simpa only [one_mul, div_one] using hwriter u ⟨hu.1, hu.2.trans ht.2⟩
  have hh := value_formula 1 1 H (closedP (originalSubsystem hB ω))
    (closedDP (originalSubsystem hB ω)) (closedP _).continuous (closedDP _).continuous
    (closedP_derivative _) w (fun s ↦ P.state s (valueIndex d))
    ((continuous_apply _).comp P.state.continuous) he
  simpa only [hstate, Real.toNNReal_coe, w, ContinuousMap.coe_mk] using hh

end
end MindFormal.CompanionExchange.MeanSupport
