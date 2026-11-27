import MindFormal.Equations.A881AcquiredRoutes.FormationPlan
import MindFormal.Tools.A881AcquiredRoutes.MeasurableRows
import MindFormal.Tools.PairedReflection
set_option linter.style.header false

/-! A full zero-bank reference for continuous finite activity ramps and
bounded measurable physical inputs. Each whole row is solved by the
installed finite linear system; input jumps need no differentiability. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {N n : ℕ} {T : Type*}

structure FormationSchedule (F : FormationPlan N n T) (H : ℝ≥0) where
  x : C(ℝ, Fin N → ℝ)
  zero : x 0 = 0
  nonnegative : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, 0 ≤ x t i
  slope : ∀ i, ∃ L : ℝ≥0, LipschitzWith L (fun t => x t i)
  U : ℝ → Fin N → ℝ
  measurable_input : Measurable U
  Umax : ℝ
  bound_nonnegative : 0 ≤ Umax
  input_bound : ∀ t ∈ Icc (0 : ℝ) H, ‖U t‖ ≤ Umax
  input_nonnegative : ∀ t ∈ Icc (0 : ℝ) H, 0 ≤ U t
  off_zero : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, i ∉ F.presented → U t i = 0
  no_primary : ∀ t ∈ Icc (0 : ℝ) H, ∀ b, U t (F.primary b) = 0

namespace FormationSchedule
variable {F : FormationPlan N n T} {H : ℝ≥0}

def r (S : FormationSchedule F H) (t : ℝ) (i : Fin N) : ℝ :=
  expConv F.ρ 0 (fun s => S.x s i) t

theorem trace_derivative (S : FormationSchedule F H) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s => S.r s i) (F.ρ * (S.x t i - S.r t i)) t :=
  expConv_hasDerivAt_continuous ((continuous_apply i).comp S.x.continuous) F.ρ 0 t

theorem trace_continuous (S : FormationSchedule F H) : Continuous S.r := by
  apply continuous_pi
  intro i
  exact continuous_iff_continuousAt.mpr fun t => (S.trace_derivative i t).continuousAt

def rowMatrix (S : FormationSchedule F H) (i : Fin N) (t : ℝ) (j k : Fin N) : ℝ :=
  -F.m * ((1 - F.β) * S.r t j * S.x t k + if j = k then F.β * S.x t i else 0)

def forcing (S : FormationSchedule F H) (i : Fin N) (t : ℝ) (j : Fin N) : ℝ :=
  F.m * ((1 - F.β) * S.U t i + F.β * S.x t i) * S.r t j

theorem rowMatrix_continuous (S : FormationSchedule F H) (i : Fin N) :
    Continuous (S.rowMatrix i) := by
  classical
  apply continuous_pi
  intro j
  apply continuous_pi
  intro k
  have hr : Continuous (fun t => S.r t j) := (continuous_apply j).comp S.trace_continuous
  by_cases hjk : j = k
  · subst k
    simp only [rowMatrix, ite_true]
    fun_prop
  · simp only [rowMatrix, hjk, ite_false]
    fun_prop

theorem forcing_measurable (S : FormationSchedule F H) (i : Fin N) :
    Measurable (S.forcing i) := by
  apply measurable_pi_iff.mpr
  intro j
  have hr : Measurable (fun t => S.r t j) :=
    ((continuous_apply j).comp S.trace_continuous).measurable
  have hu : Measurable (fun t => S.U t i) :=
    (measurable_pi_iff.mp S.measurable_input) i
  have hx := S.x.continuous.measurable
  unfold forcing
  fun_prop

theorem row_exists (S : FormationSchedule F H) (i : Fin N) :
    ∃ w : ℝ → Fin N → ℝ, Continuous w ∧ w 0 = 0 ∧
      (∀ j, AbsolutelyContinuousOnInterval (fun t => w t j) 0 (H : ℝ)) ∧
      (∀ t ∈ Icc (0 : ℝ) H, w t =
        ∫ s in (0 : ℝ)..t, ReceiptTiming.matrixApply (S.rowMatrix i s) (w s) +
          S.forcing i s) ∧
      (∀ j, ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) H),
        deriv (fun s => w s j) t =
          ReceiptTiming.matrixApply (S.rowMatrix i t) (w t) j + S.forcing i t j) := by
  let A : C(HorizonTime H, Fin N → Fin N → ℝ) :=
    ⟨fun t => S.rowMatrix i t, (S.rowMatrix_continuous i).comp continuous_subtype_val⟩
  let x : C(HorizonTime H, Fin N → ℝ) :=
    ⟨fun t => S.x t, S.x.continuous.comp continuous_subtype_val⟩
  let r : C(HorizonTime H, Fin N → ℝ) :=
    ⟨fun t => S.r t, S.trace_continuous.comp continuous_subtype_val⟩
  let M := |F.m| * (|1 - F.β| * S.Umax + |F.β| * ‖x‖) * ‖r‖
  have hUm := S.bound_nonnegative
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hfb (t) (ht : t ∈ Icc (0 : ℝ) H) : ‖S.forcing i t‖ ≤ M := by
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro j
    rw [Real.norm_eq_abs]
    change |F.m * ((1 - F.β) * S.U t i + F.β * S.x t i) * S.r t j| ≤ M
    have hu : |S.U t i| ≤ S.Umax :=
      (norm_le_pi_norm (S.U t) i).trans (S.input_bound t ht)
    have hx : |S.x t i| ≤ ‖x‖ :=
      (norm_le_pi_norm (S.x t) i).trans (x.norm_coe_le_norm ⟨t, ht⟩)
    have hr : |S.r t j| ≤ ‖r‖ :=
      (norm_le_pi_norm (S.r t) j).trans (r.norm_coe_le_norm ⟨t, ht⟩)
    rw [abs_mul, abs_mul]
    apply mul_le_mul
      (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul]
        gcongr)) (abs_nonneg _)) hr (abs_nonneg _) (by positivity)
  obtain ⟨w, hw, hw0, hac, heq, hd⟩ := measurable_row_solution H.coe_nonneg
    (S.rowMatrix i) (S.forcing i) (S.rowMatrix_continuous i).measurable
    (S.forcing_measurable i) (norm_nonneg A) hM
    (fun t ht => A.norm_coe_le_norm ⟨t, ht⟩) hfb 0
  exact ⟨w, hw, hw0, hac, fun t ht => by simpa only [zero_add] using heq t ht, hd⟩

def w (S : FormationSchedule F H) (i : Fin N) : ℝ → Fin N → ℝ :=
  (S.row_exists i).choose

theorem w_spec (S : FormationSchedule F H) (i : Fin N) :
    Continuous (S.w i) ∧ S.w i 0 = 0 ∧
      (∀ j, AbsolutelyContinuousOnInterval (fun t => S.w i t j) 0 (H : ℝ)) ∧
      (∀ t ∈ Icc (0 : ℝ) H, S.w i t =
        ∫ s in (0 : ℝ)..t, ReceiptTiming.matrixApply (S.rowMatrix i s) (S.w i s) +
          S.forcing i s) ∧
      (∀ j, ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) H),
        deriv (fun s => S.w i s j) t =
          ReceiptTiming.matrixApply (S.rowMatrix i t) (S.w i t) j + S.forcing i t j) :=
  (S.row_exists i).choose_spec

def state (S : FormationSchedule F H) (t : ℝ) : MindState (Fin N) n T Unit :=
  Sum.elim (fun ij => S.w ij.1 t ij.2)
    (Sum.elim (S.x t) (Sum.elim (fun _ => 0) (fun il => S.r t il.1)))

theorem continuous (S : FormationSchedule F H) : Continuous S.state := by
  apply continuous_pi
  intro c
  rcases c with ij | (i | (iba | il))
  · exact (continuous_apply ij.2).comp (S.w_spec ij.1).1
  · exact (continuous_apply i).comp S.x.continuous
  · exact continuous_const
  · exact (continuous_apply il.1).comp S.trace_continuous

theorem zero_state (S : FormationSchedule F H) : S.state 0 = 0 := by
  ext c
  rcases c with ij | (i | (iba | il))
  · exact congrFun (S.w_spec ij.1).2.1 ij.2
  · exact congrFun S.zero i
  · rfl
  · exact expConv_zero _ _ _

theorem physical (S : FormationSchedule F H) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    PhysicalMindState (S.state t) := by
  refine ⟨S.nonnegative t ht, ?_⟩
  intro i l
  change 0 ≤ expConv F.ρ 0 (fun s => S.x s i) t
  rw [expConv_eq, mul_zero, zero_add]
  apply mul_nonneg F.rate_positive.le
  apply intervalIntegral.integral_nonneg ht.1
  intro s hs
  exact mul_nonneg (Real.exp_pos _).le (S.nonnegative s ⟨hs.1, hs.2.trans ht.2⟩ i)

theorem ac (S : FormationSchedule F H) (c : CoordinateIndex (Fin N) n T Unit) :
    AbsolutelyContinuousOnInterval (fun t => S.state t c) 0 (H : ℝ) := by
  rcases c with ij | (i | (iba | il))
  · exact (S.w_spec ij.1).2.2.1 ij.2
  · obtain ⟨L, hL⟩ := S.slope i
    exact hL.lipschitzOnWith.absolutelyContinuousOnInterval
  · exact contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  · have hc : Continuous (fun t => F.ρ * (S.x t il.1 - S.r t il.1)) :=
      continuous_const.mul (((continuous_apply _).comp S.x.continuous).sub
        ((continuous_apply _).comp S.trace_continuous))
    have hd : ContDiff ℝ 1 (fun t => S.r t il.1) :=
      contDiff_of_continuous_derivative (S.trace_derivative il.1) hc
    exact hd.contDiffOn.absolutelyContinuousOnInterval

theorem row_matrix_equation (S : FormationSchedule F H) (i j : Fin N) (t : ℝ)
    (v : Fin N → ℝ) :
    ReceiptTiming.matrixApply (S.rowMatrix i t) v j + S.forcing i t j =
      F.m * ((1 - F.β) * (S.U t i - ∑ k, v k * S.x t k) * S.r t j +
        F.β * S.x t i * (S.r t j - v j)) := by
  classical
  have hs : ReceiptTiming.matrixApply (S.rowMatrix i t) v j =
      -F.m * ((1 - F.β) * S.r t j * (∑ k, v k * S.x t k) +
        F.β * S.x t i * v j) := by
    calc
      _ = ∑ k, ((-F.m * (1 - F.β) * S.r t j) * (v k * S.x t k) +
          if j = k then -F.m * F.β * S.x t i * v k else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        unfold rowMatrix
        split_ifs <;> ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
        ring
  rw [hs]
  unfold forcing
  ring

theorem full_II (S : FormationSchedule F H) (i j : Fin N) :
    ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) H),
      deriv (fun s => mindRelation (S.state s) i j) t =
        assembledDrift F.data (S.U t) 0 (S.state t) (.inl (i, j)) := by
  filter_upwards [(S.w_spec i).2.2.2.2 j] with t ht
  change deriv (fun s => S.w i s j) t = _
  rw [ht, S.row_matrix_equation]
  simp only [assembledDrift, FormationPlan.data, formationData, mindRelation,
    mindActivity, mindTrace, state, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    mul_zero, add_zero]
  ring

theorem full_III (S : FormationSchedule F H) (i : Fin N) (b : Fin n) (h : T)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
    HasDerivAt (fun s => mindValue (S.state s) i b h)
      (assembledDrift F.data (S.U t) 0 (S.state t) (.inr (.inr (.inl (i, b, h))))) t := by
  simpa only [assembledDrift, FormationPlan.data, formationData, state, mindValue,
    assembledResidual, Sum.elim_inl, Sum.elim_inr, S.no_primary t ht b,
    mul_zero, Finset.sum_const_zero, add_zero] using hasDerivAt_const t (0 : ℝ)

theorem full_D4 (S : FormationSchedule F H) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s => mindTrace (S.state s) i ())
      (assembledDrift F.data (S.U t) 0 (S.state t) (.inr (.inr (.inr (i, ()))))) t := by
  exact S.trace_derivative i t

end FormationSchedule
end
end MindFormal.A881AcquiredRoutes
