import MindFormal.Run.SupportHistory
import MindFormal.Run.WritingVariation
import MindFormal.Equations.ProjectedWriter
import MindFormal.Tools.DampedVector
import MindFormal.Run.OwnLinearNoise
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ProjectedHistory
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def row (G : PhysicalGlobalData N n T Λ) (i : Fin N) (b : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ j, b j * G.W t i j

def noise (G : PhysicalGlobalData N n T Λ) (i : Fin N) (b : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ j, b j * G.driver t.toNNReal (.inl (i,j))

def loss (G : PhysicalGlobalData N n T Λ) (i : Fin N) (t : ℝ) : ℝ :=
  G.gain t * (G.data.β * G.x t i)

def forcing (G : PhysicalGlobalData N n T Λ) (i : Fin N) (b : Fin N → ℝ) (t : ℝ) : ℝ :=
  G.gain t * ((1-G.data.β) * actualError G i t + G.data.β * G.x t i) *
    (∑ j, b j * G.p t j)

theorem row_continuous (G : PhysicalGlobalData N n T Λ) (i : Fin N) (b : Fin N → ℝ) :
    Continuous (row G i b) := by
  unfold row PhysicalGlobalData.W
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    ((continuous_apply _).comp G.state.continuous)

theorem noise_continuous (G : PhysicalGlobalData N n T Λ) (i : Fin N) (b : Fin N → ℝ) :
    Continuous (noise G i b) := by
  unfold noise
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    ((continuous_apply _).comp (G.driver.continuous.comp (by fun_prop)))

theorem loss_integrable (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {H : ℝ} (hH : 0 ≤ H) : IntervalIntegrable (loss G i) volume 0 H := by
  let D := G.toFinite ⟨H,hH⟩
  let u := D.world.input (D.coupledHistory false).val
  have hu : Measurable u := D.world.measurable _ (D.coupledHistory false).property
  have hun : ∀ s ∈ Icc 0 H, 0 ≤ u s := by
    intro s hs
    simpa only [u, PhysicalWorld.input, max_eq_left hs.1] using
      D.world.nonnegative _ (D.coupledHistory false).property s hs
  have hi := gain_path_integrable G.data G.regular hH u hu hun G.state G.state.continuous
    (fun s _ j ↦ (G.realPath s).property.2 j)
    (fun s ↦ G.data.β * G.x s i)
    (by
      change Continuous (fun s ↦ G.data.β * G.state s (.inr (.inl i)))
      exact continuous_const.mul ((continuous_apply _).comp G.state.continuous))
  refine hi.congr ?_
  intro s hs
  rw [uIoc_of_le hH] at hs
  have he := physicalGlobal_input_eq G (⟨H,hH⟩ : ℝ≥0) s ⟨hs.1.le,hs.2⟩
  simp only [loss, PhysicalGlobalData.gain, he]
  rfl

theorem drift (G : PhysicalGlobalData N n T Λ) (i : Fin N) (b : Fin N → ℝ) (t : ℝ) :
    (∑ j, b j * assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j))) =
      forcing G i b t - loss G i t * row G i b t := by
  rw [projected_writer_drift]
  simp only [forcing, loss, row, PhysicalGlobalData.gain, rowGain, actualError,
    PhysicalGlobalData.x, PhysicalGlobalData.W, PhysicalGlobalData.p, PhysicalGlobalData.r]
  ring

theorem forcing_integrable (G : PhysicalGlobalData N n T Λ) (i : Fin N) (b : Fin N → ℝ)
    {H : ℝ} (hH : 0 ≤ H) : IntervalIntegrable (forcing G i b) volume 0 H := by
  have hi := IntervalIntegrable.sum Finset.univ (fun j _ ↦
    (physicalGlobal_drift_coordinate_integrable G (.inl (i,j)) le_rfl hH).const_mul (b j))
  have hl := (loss_integrable G i hH).mul_continuousOn (row_continuous G i b).continuousOn
  convert hi.add hl using 1
  funext s
  simp only [Finset.sum_apply]
  rw [drift]
  ring

theorem row_equation (G : PhysicalGlobalData N n T Λ) (i : Fin N) (b : Fin N → ℝ)
    {t : ℝ} (ht : 0 ≤ t) : row G i b t = row G i b 0 +
      (∫ s in (0:ℝ)..t, forcing G i b s - loss G i s * row G i b s) + noise G i b t := by
  have hin (j : Fin N) :=
    (physicalGlobal_drift_coordinate_integrable G (.inl (i,j)) le_rfl ht).const_mul (b j)
  simp_rw [← drift]
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦ hin j)]
  simp only [row, noise, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul]
  have he := physicalGlobal_coordinate_equation G t ht (.inl (i,j))
  have he0 := physicalGlobal_coordinate_equation G 0 le_rfl (.inl (i,j))
  change G.W t i j = _ at he
  change G.W 0 i j = _ at he0
  simp only [intervalIntegral.integral_same, Real.toNNReal_zero, G.driver_zero,
    Pi.zero_apply, add_zero] at he0
  rw [he, he0]
  ring

/-- The existing scalar identity on an original finite response. This is
also the response used by a constructed group member. -/
def finiteRow {H : ℝ} (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) (i : Fin N) (b : Fin N → ℝ) (s : ℝ) : ℝ :=
  ∑ j, b j * mindRelation ((D.response h).IccExtend D.horizon_nonneg s) i j

def finiteNoise {H : ℝ} (D : PhysicalCouplingData H N n T Λ)
    (i : Fin N) (b : Fin N → ℝ) (s : ℝ) : ℝ :=
  ∑ j, b j * D.driver.IccExtend D.horizon_nonneg s (.inl (i,j))

def finiteLoss {H : ℝ} (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) (i : Fin N) (s : ℝ) : ℝ :=
  rowGain D.data (D.world.input (h false).val s)
    ((D.response h).IccExtend D.horizon_nonneg s) *
      (D.data.β * mindActivity ((D.response h).IccExtend D.horizon_nonneg s) i)

def finiteForcing {H : ℝ} (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) (i : Fin N) (b : Fin N → ℝ) (s : ℝ) : ℝ :=
  (∑ j, b j * assembledDrift D.data (D.world.input (h false).val s)
    (historyPulse (D.pause true) (h true).val s)
    ((D.response h).IccExtend D.horizon_nonneg s) (.inl (i,j))) +
      finiteLoss D h i s * finiteRow D h i b s

/-- The finite forcing is exactly the full prediction-error coefficient
times projected current presence, with no omitted relation columns. -/
theorem finiteForcing_eq {H : ℝ} (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) (i : Fin N) (b : Fin N → ℝ) (t : ℝ) :
    let x := (D.response h).IccExtend D.horizon_nonneg t
    let u := D.world.input (h false).val t
    let q := historyPulse (D.pause true) (h true).val t
    finiteForcing D h i b t = rowGain D.data u x *
      ((1-D.data.β) * (D.data.drive (u i) (q i) (mindValue x i) -
        ∑ j, mindRelation x i j * mindActivity x j) + D.data.β * mindActivity x i) *
          (∑ j, b j * D.data.presence (mindTrace x j)) := by
  dsimp only
  rw [finiteForcing,projected_writer_drift]
  simp only [finiteLoss,finiteRow]
  ring

/-- One variation formula, used for both the global single run through
`toFinite` and the member's `D.single D.history a`. No equation is assumed. -/
theorem exposure_history_response {H : ℝ} (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) (i : Fin N) (b : Fin N → ℝ) (t : HorizonTime H) :
    finiteRow D h i b t = Real.exp (-∫ u in (0:ℝ)..(t:ℝ), finiteLoss D h i u) *
      (finiteRow D h i b 0 + (∫ s in (0:ℝ)..(t:ℝ),
        Real.exp (∫ u in (0:ℝ)..s, finiteLoss D h i u) * finiteForcing D h i b s) +
        (Real.exp (∫ u in (0:ℝ)..(t:ℝ), finiteLoss D h i u) * finiteNoise D i b t -
          ∫ s in (0:ℝ)..(t:ℝ), Real.exp (∫ u in (0:ℝ)..s, finiteLoss D h i u) *
            finiteLoss D h i s * finiteNoise D i b s)) := by
  have heval (f : C(HorizonTime H, MindState (Fin N) n T Λ)) (s : ℝ)
      (hs : s ∈ Icc 0 H) : f.IccExtend D.horizon_nonneg s = f ⟨s,hs⟩ :=
    Set.IccExtend_of_mem _ _ hs
  have hw : Continuous (finiteRow D h i b) := by
    unfold finiteRow mindRelation
    fun_prop
  have hn : Continuous (finiteNoise D i b) := by
    unfold finiteNoise
    fun_prop
  have hl : IntervalIntegrable (finiteLoss D h i) volume 0 H := by
    apply gain_path_integrable D.data D.regular D.horizon_nonneg
      _ (D.world.measurable _ (h false).property)
    · intro s hs
      simpa only [PhysicalWorld.input, max_eq_left hs.1] using
        D.world.nonnegative _ (h false).property s hs
    · fun_prop
    · intro s hs j
      rw [heval _ s hs]
      exact ((physical_response_spec D h).2.1 ⟨s,hs⟩).2 j
    · unfold mindActivity
      fun_prop
  have hdr (j : Fin N) : IntervalIntegrable (fun s ↦
      b j * assembledDrift D.data (D.world.input (h false).val s)
        (historyPulse (D.pause true) (h true).val s)
        ((D.response h).IccExtend D.horizon_nonneg s) (.inl (i,j))) volume 0 H := by
    let pr : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj (.inl (i,j))
    have hi := (physical_response_spec D h).2.2.choose
    exact (show IntervalIntegrable _ volume 0 H from
      ⟨pr.integrable_comp hi.1, pr.integrable_comp hi.2⟩).const_mul (b j)
  have hf : IntervalIntegrable (finiteForcing D h i b) volume 0 H := by
    unfold finiteForcing
    convert (IntervalIntegrable.sum Finset.univ (fun j _ ↦ hdr j)).add
      (hl.mul_continuousOn hw.continuousOn) using 1
    funext s
    simp only [Finset.sum_apply]
  have hsub : uIcc 0 (t:ℝ) ⊆ uIcc 0 H := by
    rw [uIcc_of_le t.property.1, uIcc_of_le D.horizon_nonneg]
    exact Icc_subset_Icc le_rfl t.property.2
  apply linear_variation t.property.1 _ _ _ _ (hl.mono_set hsub) (hf.mono_set hsub) hw hn
  intro s hs
  have hsH : s ∈ Icc 0 H := ⟨hs.1,hs.2.trans t.property.2⟩
  simp only [finiteForcing, add_sub_cancel_right]
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦ (hdr j).mono_set (by
    rw [uIcc_of_le hs.1,uIcc_of_le D.horizon_nonneg]
    exact Icc_subset_Icc le_rfl hsH.2))]
  simp only [finiteRow, finiteNoise, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul, heval _ s hsH,
    heval _ 0 ⟨le_rfl,D.horizon_nonneg⟩, heval _ s hsH,
    (physical_response_spec D h).1]
  have he := physical_response_coordinate D h ⟨s,hsH⟩ (.inl (i,j))
  simp only [mindFloor, Sum.elim_inl, Bool.false_eq_true, ite_false, add_zero] at he
  unfold mindRelation
  rw [he]
  ring

/-- RD3.1-2 on the original full row: every fixed projection has its
actual exposure clock β M xᵢ and actual projected innovation. On an own-noise
experiment take G = E.supportHistory ω; no row, value, gain, focus or return
is frozen. Ordinary activity-floor corner. The integral against cumulative
innovation is written by integration by parts, so no anticipating Itô
integrand is introduced. -/
theorem exposure_history_own_floor_corner (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (b : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    row G i b t = Real.exp (-∫ u in (0:ℝ)..t, loss G i u) *
      (row G i b 0 + (∫ s in (0:ℝ)..t,
        Real.exp (∫ u in (0:ℝ)..s, loss G i u) * forcing G i b s) +
        (Real.exp (∫ u in (0:ℝ)..t, loss G i u) * noise G i b t -
          ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, loss G i u) *
            loss G i s * noise G i b s)) := by
  let D : PhysicalCouplingData t N n T Λ := G.toFinite (⟨t,ht⟩ : ℝ≥0)
  have hx (s : ℝ) (hs : s ∈ Icc 0 t) := physicalGlobal_state_eq G (⟨t,ht⟩ : ℝ≥0) s hs
  have hw (s : ℝ) (hs : s ∈ Icc 0 t) : finiteRow D D.coupledHistory i b s = row G i b s := by
    simp only [finiteRow, row, PhysicalGlobalData.W, mindRelation]
    rw [hx s hs]
  have hn (s : ℝ) (hs : s ∈ Icc 0 t) : finiteNoise D i b s = noise G i b s := by
    unfold finiteNoise noise
    rw [show D.driver.IccExtend D.horizon_nonneg s = D.driver ⟨s,hs⟩ by
      exact Set.IccExtend_of_mem D.horizon_nonneg D.driver hs]
    simp only [D, PhysicalGlobalData.toFinite, ContinuousMap.coe_mk]
    congr 1
    ext j
    rw [Real.toNNReal_of_nonneg hs.1]
    rfl
  have hl (s : ℝ) (hs : s ∈ Icc 0 t) : finiteLoss D D.coupledHistory i s = loss G i s := by
    unfold finiteLoss loss rowGain PhysicalGlobalData.gain PhysicalGlobalData.x
    rw [← hx s hs, ← physicalGlobal_input_eq G (⟨t,ht⟩ : ℝ≥0) s hs]
    rfl
  have hf (s : ℝ) (hs : s ∈ Icc 0 t) :
      finiteForcing D D.coupledHistory i b s = forcing G i b s := by
    unfold finiteForcing
    rw [hl s hs, hw s hs, ← hx s hs, ← physicalGlobal_input_eq G (⟨t,ht⟩ : ℝ≥0) s hs]
    change (∑ j, b j * assembledDrift G.data (G.input s)
      (historyPulse (G.pause true) ((G.toFinite (⟨t,ht⟩ : ℝ≥0)).coupledHistory true).val s)
      (G.state s) (.inl (i,j))) + _ = _
    rw [← funext (physicalGlobal_pulse_eq G (⟨t,ht⟩ : ℝ≥0) s hs)]
    rw [drift]
    ring
  have hi (s : ℝ) (hs : s ∈ Icc 0 t) :
      (∫ u in (0:ℝ)..s, finiteLoss D D.coupledHistory i u) =
        ∫ u in (0:ℝ)..s, loss G i u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs.1] at hu
    exact hl u ⟨hu.1,hu.2.trans hs.2⟩
  have h0 : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,ht⟩
  have htt : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  have he := exposure_history_response D D.coupledHistory i b ⟨t,htt⟩
  dsimp only at he
  rw [hw t htt, hw 0 h0, hn t htt, hi t htt] at he
  have hF : (∫ s in (0:ℝ)..t,
      Real.exp (∫ u in (0:ℝ)..s, finiteLoss D D.coupledHistory i u) *
        finiteForcing D D.coupledHistory i b s) =
      ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, loss G i u) * forcing G i b s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only
    rw [hi s hs, hf s hs]
  have hN : (∫ s in (0:ℝ)..t,
      Real.exp (∫ u in (0:ℝ)..s, finiteLoss D D.coupledHistory i u) *
        finiteLoss D D.coupledHistory i s * finiteNoise D i b s) =
      ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, loss G i u) * loss G i s * noise G i b s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only
    rw [hi s hs, hl s hs, hn s hs]
  rw [hF,hN] at he
  exact he


/-- A direction orthogonal to every current presence vector has zero
forcing. Its loss still depends on the receiving activity, not on its own
visibility or the queried cue's activity. -/
theorem absent_projected_forcing (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (b : Fin N → ℝ) (t : ℝ) (orthogonalPresence : ∑ j, b j * G.p t j = 0) :
    forcing G i b t = 0 := by
  simp [forcing, orthogonalPresence]

/-- RD3.1's exact erosion corner: a fixed direction absent from every
realized presence, with zero innovation in that direction, retains precisely
its exponentially discounted entering contrast. Gain and receiving activity
still move inside the actual dose. No constancy of the rest of the mind is
assumed, and no semantic interpretation of that contrast is inferred. -/
theorem exposure_contraction_zero_transverse_corner (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (b : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (orthogonalPresence : ∀ s ∈ Icc 0 t, ∑ j, b j * G.p s j = 0)
    (zeroProjectedInnovation : ∀ s ∈ Icc 0 t, noise G i b s = 0) :
    row G i b t = Real.exp (-∫ u in (0 : ℝ)..t, loss G i u) * row G i b 0 := by
  rw [exposure_history_own_floor_corner G i b ht]
  have hf : (∫ s in (0 : ℝ)..t,
      Real.exp (∫ u in (0 : ℝ)..s, loss G i u) * forcing G i b s) = 0 := by
    calc _ = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le ht] at hs
          dsimp only
          rw [absent_projected_forcing G i b s (orthogonalPresence s hs), mul_zero]
      _ = 0 := by simp
  have hn : (∫ s in (0 : ℝ)..t, Real.exp (∫ u in (0 : ℝ)..s, loss G i u) *
      loss G i s * noise G i b s) = 0 := by
    calc _ = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le ht] at hs
          dsimp only
          rw [zeroProjectedInnovation s hs, mul_zero]
      _ = 0 := by simp
  rw [hf, hn, zeroProjectedInnovation t ⟨ht,le_rfl⟩]
  ring

/-- PV20.1.2 in the entry's by-parts form, extended from the existing
scalar identity without a second variation-of-constants argument. -/
theorem exposure_history_kernel (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) (b : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    row G i b t = doseRetention (loss G i) t * row G i b 0 +
      (∫ s in (0 : ℝ)..t, doseKernel (loss G i) t s * forcing G i b s) +
      (noise G i b t - ∫ s in (0 : ℝ)..t,
        doseKernel (loss G i) t s * loss G i s * noise G i b s) := by
  have hf : (∫ s in (0 : ℝ)..t, doseKernel (loss G i) t s * forcing G i b s) =
      doseRetention (loss G i) t * ∫ s in (0 : ℝ)..t,
        Real.exp (∫ u in (0 : ℝ)..s, loss G i u) * forcing G i b s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [doseKernel, doseRetention, Real.exp_add, mul_assoc]
  have hn : (∫ s in (0 : ℝ)..t, doseKernel (loss G i) t s * loss G i s * noise G i b s) =
      doseRetention (loss G i) t * ∫ s in (0 : ℝ)..t,
        Real.exp (∫ u in (0 : ℝ)..s, loss G i u) * loss G i s * noise G i b s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [doseKernel, doseRetention, Real.exp_add, mul_assoc]
  have hinv : doseRetention (loss G i) t * Real.exp (∫ u in (0 : ℝ)..t, loss G i u) = 1 := by
    rw [doseRetention, ← Real.exp_add]
    simp
  rw [hf, hn, exposure_history_own_floor_corner G i b ht]
  change doseRetention (loss G i) t * _ = _
  calc
    _ = doseRetention (loss G i) t * row G i b 0 +
        doseRetention (loss G i) t * (∫ s in (0 : ℝ)..t,
          Real.exp (∫ u in (0 : ℝ)..s, loss G i u) * forcing G i b s) +
        ((doseRetention (loss G i) t * Real.exp (∫ u in (0 : ℝ)..t, loss G i u)) *
          noise G i b t - doseRetention (loss G i) t * (∫ s in (0 : ℝ)..t,
            Real.exp (∫ u in (0 : ℝ)..s, loss G i u) * loss G i s * noise G i b s)) := by ring
    _ = _ := by rw [hinv, one_mul]

variable {D : Type*} [Fintype D]

/-- Coordinates of a complete projected row, for any fixed finite family
of row functionals; an orthonormal basis of the complement gives QW. -/
def vector (G : PhysicalGlobalData N n T Λ) (i : Fin N) (b : D → Fin N → ℝ) (t : ℝ) :
    EuclideanSpace ℝ D := WithLp.toLp 2 fun d ↦ row G i (b d) t

def vectorNoise (G : PhysicalGlobalData N n T Λ) (i : Fin N) (b : D → Fin N → ℝ) (t : ℝ) :
    EuclideanSpace ℝ D := WithLp.toLp 2 fun d ↦ noise G i (b d) t

def vectorForcing (G : PhysicalGlobalData N n T Λ) (i : Fin N) (b : D → Fin N → ℝ) (t : ℝ) :
    EuclideanSpace ℝ D := WithLp.toLp 2 fun d ↦ forcing G i (b d) t

omit [Fintype D] in
theorem vectorNoise_continuous (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (b : D → Fin N → ℝ) : Continuous (vectorNoise G i b) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun d ↦ noise_continuous G i (b d))

theorem vectorForcing_integrable (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (b : D → Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (vectorForcing G i b) volume 0 t :=
  intervalIntegrable_euclidean fun d ↦ forcing_integrable G i (b d) ht

/-- PV20.1.2 for the whole vector, coordinate by coordinate from L09's
original row identity. On the own-noise run use E.supportHistory; every
coefficient, writer, focus, action and world return remains native. -/
theorem vector_history (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (b : D → Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    vector G i b t = doseRetention (loss G i) t • vector G i b 0 +
      (∫ s in (0 : ℝ)..t, doseKernel (loss G i) t s • vectorForcing G i b s) +
      (vectorNoise G i b t - ∫ s in (0 : ℝ)..t,
        (doseKernel (loss G i) t s * loss G i s) • vectorNoise G i b s) := by
  have hμ := loss_integrable G i ht
  have hF := (vectorForcing_integrable G i b ht).continuousOn_smul (doseKernel_continuousOn hμ)
  have hN := (doseKernel_loss_integrable hμ).smul_continuousOn
    (vectorNoise_continuous G i b).continuousOn
  ext d
  have heF := (EuclideanSpace.proj d : EuclideanSpace ℝ D →L[ℝ] ℝ).intervalIntegral_comp_comm hF
  have heN := (EuclideanSpace.proj d : EuclideanSpace ℝ D →L[ℝ] ℝ).intervalIntegral_comp_comm hN
  change (∫ s in (0 : ℝ)..t, doseKernel (loss G i) t s * forcing G i (b d) s) =
    (∫ s in (0 : ℝ)..t, doseKernel (loss G i) t s • vectorForcing G i b s) d at heF
  change (∫ s in (0 : ℝ)..t, (doseKernel (loss G i) t s * loss G i s) * noise G i (b d) s) =
    (∫ s in (0 : ℝ)..t, (doseKernel (loss G i) t s * loss G i s) • vectorNoise G i b s) d at heN
  change row G i (b d) t = doseRetention (loss G i) t * row G i (b d) 0 +
    (∫ s in (0 : ℝ)..t, doseKernel (loss G i) t s • vectorForcing G i b s).ofLp d +
    (noise G i (b d) t - (∫ s in (0 : ℝ)..t,
      (doseKernel (loss G i) t s * loss G i s) • vectorNoise G i b s).ofLp d)
  rw [← heF, ← heN]
  exact exposure_history_kernel G i (b d) ht

/-- The actual own run has positive gain and nonnegative receiver loss;
these are derived from admission, not supplied dose-law premises. -/
theorem own_loss_nonneg {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (t : ℝ) :
    0 ≤ loss (E.supportHistory ω) i t := by
  apply mul_nonneg
  · exact (E.admission.gain_positive _ fun _ _ ↦ abs_nonneg _).le
  · exact mul_nonneg E.admission.binding_positive.le
      (((E.supportHistory ω).realPath t).property.1 i)

/-- The pathwise vector bill; admission discharges nonnegative loss in
both the state-noise single experiment and the constructed additive group. -/
theorem vector_bill (G : PhysicalGlobalData N n T Λ) (i : Fin N) (b : D → Fin N → ℝ)
    {t allowance : ℝ} (ht : 0 ≤ t) (hμ : ∀ s ∈ Icc 0 t, 0 ≤ loss G i s)
    (hb : ∀ s ∈ Icc 0 t, ‖vectorNoise G i b s‖ ≤ allowance) :
    ‖vector G i b t‖ ≤ doseRetention (loss G i) t * ‖vector G i b 0‖ +
      forcingBill (loss G i) (vectorForcing G i b) t + 2 * allowance :=
  damped_vector_bound ht (loss_integrable _ i ht) hμ
    (vectorNoise_continuous _ i b).continuousOn hb (vector_history _ i b ht)

/-- PV20.1.3 on the mind's own noise: a projected-noise supremum b gives
the retained initial norm, the actual forcing bill, and exactly 2b. -/
theorem vector_bill_own {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
    {t allowance : ℝ} (ht : 0 ≤ t)
    (hb : ∀ s ∈ Icc 0 t, ‖vectorNoise (E.supportHistory ω) i b s‖ ≤ allowance) :
    let G := E.supportHistory ω
    ‖vector G i b t‖ ≤ doseRetention (loss G i) t * ‖vector G i b 0‖ +
      forcingBill (loss G i) (vectorForcing G i b) t + 2 * allowance := by
  exact vector_bill _ i b ht (fun s _ ↦ own_loss_nonneg E ω i s) hb

omit [Fintype D] in
/-- PV20.1.1 for every coordinate of the vector, with the actual
projected innovation and full prediction error retained. -/
theorem vector_equation (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (b : D → Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) (d : D) :
    vector G i b t d = vector G i b 0 d + (∫ s in (0 : ℝ)..t,
      vectorForcing G i b s d - loss G i s * vector G i b s d) + vectorNoise G i b t d :=
  row_equation G i (b d) ht

/-- The projected presence vector in the same fixed coordinates. -/
def presenceVector (G : PhysicalGlobalData N n T Λ) (b : D → Fin N → ℝ) (t : ℝ) :
    EuclideanSpace ℝ D := WithLp.toLp 2 fun d ↦ ∑ j, b d j * G.p t j

omit [Fintype D] in
theorem vectorForcing_eq (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (b : D → Fin N → ℝ) (t : ℝ) :
    vectorForcing G i b t =
      (G.gain t * ((1-G.data.β) * actualError G i t + G.data.β * G.x t i)) •
        presenceVector G b t := rfl

theorem own_gain_pos {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) :
    0 < (E.supportHistory ω).gain t :=
  E.admission.gain_positive _ fun _ _ ↦ abs_nonneg _

/-- The norm in the forcing bill is precisely M |G_i| ‖QC‖. -/
theorem own_forcing_norm {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ) (t : ℝ) :
    let G := E.supportHistory ω
    ‖vectorForcing G i b t‖ = G.gain t *
      |(1-G.data.β) * actualError G i t + G.data.β * G.x t i| * ‖presenceVector G b t‖ := by
  dsimp only
  rw [vectorForcing_eq, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (own_gain_pos E ω t)]

/-- PV20.1.4 on the own run, including times of zero receiver activity.
The entry's differential-presence hold is multiplied by the actual positive
gain; no division by activity occurs. -/
theorem vector_approx_own {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
    {t allowance ℓ : ℝ} (ht : 0 ≤ t)
    (hb : ∀ s ∈ Icc 0 t, ‖vectorNoise (E.supportHistory ω) i b s‖ ≤ allowance)
    (hf : ∀ s ∈ Icc 0 t, let G := E.supportHistory ω
      |(1 - G.data.β) * actualError G i s + G.data.β * G.x s i| * ‖presenceVector G b s‖ ≤
        G.data.β * G.x s i * ℓ) :
    let G := E.supportHistory ω
    ‖vector G i b t‖ ≤ doseRetention (loss G i) t * ‖vector G i b 0‖ +
      ℓ * (1 - doseRetention (loss G i) t) + 2 * allowance := by
  have hf' := forcingBill_le_loss ht (loss_integrable (E.supportHistory ω) i ht)
    (vectorForcing_integrable (E.supportHistory ω) i b ht) (ℓ := ℓ) (fun s hs ↦ ?_)
  · have hb' := vector_bill_own E ω i b ht hb
    dsimp only at *
    linarith
  · rw [own_forcing_norm]
    simpa only [loss, mul_assoc] using
      mul_le_mul_of_nonneg_left (hf s hs) (own_gain_pos E ω s).le

/-- PV20.1.6: an actual contrast at least need requires the positive-part
forcing bill. The upper bound is composed from PV20.1.3, never a premise. -/
theorem vector_necessary_own {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
    {t allowance need : ℝ} (ht : 0 ≤ t)
    (hb : ∀ s ∈ Icc 0 t, ‖vectorNoise (E.supportHistory ω) i b s‖ ≤ allowance)
    (hn : need ≤ ‖vector (E.supportHistory ω) i b t‖) :
    let G := E.supportHistory ω
    max 0 (need - doseRetention (loss G i) t * ‖vector G i b 0‖ - 2 * allowance) ≤
      forcingBill (loss G i) (vectorForcing G i b) t :=
  forcingBill_necessary ht hn (vector_bill_own E ω i b ht hb)

/-- The gain floor is derived from the instance's monotonicity at the
zero residual array, with every actual absolute residual nonnegative. -/
theorem own_gain_floor {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) :
    E.mind.gain 0 ≤ (E.supportHistory ω).gain t :=
  E.admission.gain_monotone (show 0 ≤ (0 : T → Fin n → ℝ) from le_rfl)
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)

/-- PV20.1.5's occupation-dose inequality on the actual own run, for
every positive awareness bar and arbitrary interrupted residence. -/
theorem residence_dose_own {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N)
    {t α : ℝ} (ht : 0 ≤ t) (hα : 0 < α) :
    let G := E.supportHistory ω
    E.mind.β * E.mind.gain 0 * α * awarenessResidence (fun s ↦ G.x s i) α t ≤
      ∫ s in (0 : ℝ)..t, loss G i s := by
  apply residence_dose_lower ht (loss_integrable _ i ht)
    ((continuous_apply _).comp (E.supportHistory ω).state.continuous)
    (fun s _ ↦ own_loss_nonneg E ω i s)
  intro s _ hs
  have hm := own_gain_floor E ω s
  have hm0 := E.admission.gain_positive 0 le_rfl
  have hx : 0 ≤ (E.supportHistory ω).x s i := hα.le.trans hs
  have h1 := mul_le_mul_of_nonneg_left hs (mul_nonneg E.admission.binding_positive.le hm0.le)
  change E.mind.β * E.mind.gain 0 * α ≤
    E.mind.β * E.mind.gain 0 * (E.supportHistory ω).x s i at h1
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm E.admission.binding_positive.le) hx
  change _ ≤ (E.supportHistory ω).gain s * (E.mind.β * (E.supportHistory ω).x s i)
  nlinarith

/-- PV20.1.5's retention ceiling, composed with the own-run vector bill. -/
theorem residence_ceiling_own {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
    {t α allowance : ℝ} (ht : 0 ≤ t) (hα : 0 < α)
    (hb : ∀ s ∈ Icc 0 t, ‖vectorNoise (E.supportHistory ω) i b s‖ ≤ allowance) :
    let G := E.supportHistory ω
    ‖vector G i b t‖ ≤
      Real.exp (-(E.mind.β * E.mind.gain 0 * α) * awarenessResidence (fun s ↦ G.x s i) α t) *
        ‖vector G i b 0‖ + forcingBill (loss G i) (vectorForcing G i b) t + 2 * allowance := by
  have hr := residence_dose_own E ω i ht hα
  have he := Real.exp_le_exp.mpr (neg_le_neg hr)
  have hm := mul_le_mul_of_nonneg_right he (norm_nonneg (vector (E.supportHistory ω) i b 0))
  have hu := vector_bill_own E ω i b ht hb
  dsimp only [doseRetention] at *
  simp only [neg_mul]
  linarith

/-- PV20.1.5's survival test and both edge cases, all composed with the
actual own-run residence ceiling. The entry holds only the projected noise
allowance, a forcing-bill ceiling, and a positive awareness bar. -/
theorem survival_conditions_own {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
    {t α allowance force need : ℝ} (ht : 0 ≤ t) (hα : 0 < α)
    (hb : ∀ s ∈ Icc 0 t, ‖vectorNoise (E.supportHistory ω) i b s‖ ≤ allowance)
    (hf : forcingBill (loss (E.supportHistory ω) i)
      (vectorForcing (E.supportHistory ω) i b) t ≤ force)
    (hg : force + 2 * allowance < need) :
    let G := E.supportHistory ω
    let c := E.mind.β * E.mind.gain 0 * α
    let o := awarenessResidence (fun s ↦ G.x s i) α t
    let initial := ‖vector G i b 0‖
    (0 < initial → need ≤ ‖vector G i b t‖ →
      o ≤ Real.log (initial / (need - (force + 2 * allowance))) / c) ∧
    (0 < initial → Real.log (initial / (need - (force + 2 * allowance))) < 0 →
      ‖vector G i b t‖ < need) ∧
    (initial = 0 → ‖vector G i b t‖ < need) := by
  dsimp only
  have hc : 0 < E.mind.β * E.mind.gain 0 * α :=
    mul_pos (mul_pos E.admission.binding_positive (E.admission.gain_positive 0 le_rfl)) hα
  have hu := residence_ceiling_own E ω i b ht hα hb
  have hu' : ‖vector (E.supportHistory ω) i b t‖ ≤
      Real.exp (-(E.mind.β * E.mind.gain 0 * α) *
        awarenessResidence (fun s ↦ (E.supportHistory ω).x s i) α t) *
          ‖vector (E.supportHistory ω) i b 0‖ + (force + 2 * allowance) := by
    dsimp only at hu
    linarith
  refine ⟨fun hi hn ↦ retention_survival hc hi hg hn hu',
    fun hi hl ↦ retention_negative_log hc (awarenessResidence_nonneg _ α ht) hi hg hl hu', ?_⟩
  intro hi
  rw [hi] at hu'
  exact retention_zero_initial hg hu'

omit [Fintype D] in
/-- A relation-row functional as a functional of the existing whole driver. -/
def rowFunctional (i : Fin N) (b : Fin N → ℝ) : CoordinateIndex (Fin N) n T Λ → ℝ
  | .inl (p,q) => if p = i then b q else 0
  | _ => 0

omit [Fintype D] in
theorem rowFunctional_apply (i : Fin N) (b : Fin N → ℝ)
    (z : CoordinateIndex (Fin N) n T Λ → ℝ) :
    ∑ c, rowFunctional i b c * z c = ∑ j, b j * z (.inl (i,j)) := by
  classical
  simp [rowFunctional, Fintype.sum_sum_type, Fintype.sum_prod_type]

/-- PV20.1.3's certificate for any finite family of projected rows of the
actual own run. Each loading hold concerns the sum of the loading rows in
the requested direction, before squaring. Zero projected loading has zero
price. The enclosure is charged once and independence is unnecessary. -/
theorem vector_allowance_event_own {Ω J R : Type*} [MeasurableSpace Ω]
    [Fintype J] [Fintype R] (E : StateExperiment Ω N n T Λ J)
    (receiver : R → Fin N) (b : R → D → Fin N → ℝ)
    {H : ℝ≥0} (hH : H ≤ E.horizon) (allowance σ : R → D → ℝ)
    (ha : ∀ r d, 0 < allowance r d)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
    (he : 1 - ε ≤ E.ground.μ.real enclosure)
    (hl : ∀ ω ∈ enclosure, ∀ r d,
      E.LinearLoadingBound (rowFunctional (receiver r) (b r d)) H (σ r d) ω) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ rd : R × D,
        ItoFiltration.projectedNoisePrice (allowance rd.1 rd.2) (σ rd.1 rd.2) H) ≤
          E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ r, ∀ t ∈ Icc 0 (H : ℝ),
        ‖vectorNoise (E.supportHistory ω) (receiver r) (b r) t‖ ≤
          Real.sqrt (∑ d, allowance r d ^ 2) ∧
        ‖vector (E.supportHistory ω) (receiver r) (b r) t‖ ≤
          doseRetention (loss (E.supportHistory ω) (receiver r)) t *
            ‖vector (E.supportHistory ω) (receiver r) (b r) 0‖ +
          forcingBill (loss (E.supportHistory ω) (receiver r))
            (vectorForcing (E.supportHistory ω) (receiver r) (b r)) t +
          2 * Real.sqrt (∑ d, allowance r d ^ 2) := by
  obtain ⟨good, hgm, hge, _, hmass, hg⟩ := E.linear_allowance_event
    (fun rd : R × D ↦ rowFunctional (receiver rd.1) (b rd.1 rd.2)) hH
    (fun rd ↦ allowance rd.1 rd.2) (fun rd ↦ σ rd.1 rd.2)
    (fun rd ↦ ha rd.1 rd.2) enclosure hm he
  have hn : ∀ ω ∈ good, ∀ r, ∀ s ∈ Icc 0 (H : ℝ),
      ‖vectorNoise (E.supportHistory ω) (receiver r) (b r) s‖ ≤
        Real.sqrt (∑ d, allowance r d ^ 2) := by
    intro ω hω r s hs
    apply euclidean_norm_le_allowances
    intro d
    have h := hg ω hω (r,d) (hl ω (hge hω) r d) s.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    rw [rowFunctional_apply] at h
    exact h.le
  refine ⟨good, hgm, hge, hmass, ?_⟩
  intro ω hω r t ht
  exact ⟨hn ω hω r t ht, vector_bill_own E ω (receiver r) (b r) ht.1
    (fun s hs ↦ hn ω hω r s ⟨hs.1,hs.2.trans ht.2⟩)⟩

end
end MindFormal.ProjectedHistory
