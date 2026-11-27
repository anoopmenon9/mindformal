import MindFormal.Run.A678NativeEncounter.Contrast
import MindFormal.Run.A678NativeEncounter.Group
import MindFormal.Run.A678NativeEncounter.Difference

set_option linter.style.header false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Every path contract used in the moving contrast proof is discharged
from the actual native continuation. The continuous driver is the original
coordinate remainder, not an independent or constant-loading replacement. -/
theorem native_contrast (floor : A674GeneralNoise.FloorOnly E) (a : A) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∃ G : SharpPath (N a) (n a) (V a) (Λ a),
      G.data = (E.observed.member a).drift ∧
      (∀ t, G.state t = E.observed.path a t.toNNReal ω) ∧
      (∀ t, G.input t = E.observed.input t.toNNReal ω a) ∧
      (∀ t, G.pulse t = E.observed.rawMode t.toNNReal ω a) ∧
      (∀ t c, G.driver t c =
        CountableScopeRepair.CompleteProjection.coordinateInnovation E a c t ω) ∧
      PhysicalCoefficientRegularity G.data ∧ Measurable G.input ∧
      (∀ p m t, 0 ≤ Contrast.damping G p m t) ∧
      ∀ p m j, ∃ ξ : ℝ → ℝ, Continuous ξ ∧
        (∀ t ∈ Icc 0 (H : ℝ), ξ t = G.driver t.toNNReal (.inl (p, j)) -
          G.driver t.toNNReal (.inl (m, j))) := by
  filter_upwards [sharp_path E a floor, floor_representation E floor a H] with ω hG hrep
  obtain ⟨G, hd, hs, hu, hq, hξ⟩ := hG
  obtain ⟨hf, w, p, hw, he, hpush⟩ := hrep
  have hmeas : Measurable G.input := by
    have hu' : G.input = fun t ↦ E.observed.input t.toNNReal ω a := funext hu
    rw [hu']
    exact (measurable_pi_apply a).comp ((measurable_progressive_joint
      E.observed.input_progressive).comp (measurable_id.real_toNNReal.prodMk measurable_const))
  refine ⟨G, hd, hs, hu, hq, hξ, hd ▸ (E.admitted a).physical_regular, hmeas, ?_, ?_⟩
  · intro p m t
    have hg : 0 < Contrast.gain G t := by
      unfold Contrast.gain rowGain
      rw [hd]
      exact (E.admitted a).gain_positive _ (fun _ _ ↦ abs_nonneg _)
    have hb : 0 < G.data.β := hd ▸ (E.admitted a).binding_positive
    have hp := (G.physical t).1 p
    have hm := (G.physical t).1 m
    exact mul_nonneg hg.le (mul_nonneg hb.le (div_nonneg (add_nonneg hp hm) (by norm_num)))
  · intro p m j
    let ξ : ℝ → ℝ := fun t ↦ (w.IccExtend H.coe_nonneg t) (.inl (p, j)) -
      (w.IccExtend H.coe_nonneg t) (.inl (m, j))
    refine ⟨ξ, by unfold ξ; fun_prop, ?_⟩
    intro t ht
    have ht' : t.toNNReal = (⟨t, ht.1⟩ : ℝ≥0) := by ext; exact Real.coe_toNNReal t ht.1
    simp only [ξ, ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]
    rw [hξ, hξ, ht', hw, hw]

namespace Contrast
variable {N n : ℕ} {V Λ : Type*} [Fintype V] [Fintype Λ]

/-- The learned cue contribution is separated from every remaining raw
input contribution, including drive, pulse, signed value, residue and all
other incoming links. No favorable remainder is dropped. -/
theorem raw_contrast (G : SharpPath N n V Λ) (p m j : Fin N) (t : ℝ) :
    corridorRaw G.data (G.input t) (G.pulse t) (G.state t) p -
      corridorRaw G.data (G.input t) (G.pulse t) (G.state t) m =
    value G p m j t * x G t j +
      (G.data.drive (G.input t p) (G.pulse t p) (mindValue (G.state t) p) -
        G.data.drive (G.input t m) (G.pulse t m) (mindValue (G.state t) m)) +
      (G.data.residue (mindTrace (G.state t) p) - G.data.residue (mindTrace (G.state t) m)) +
      ∑ k ∈ Finset.univ.erase j, (W G t p k - W G t m k) * x G t k := by
  classical
  have hp := Finset.sum_erase_add Finset.univ
    (fun k ↦ W G t p k * x G t k) (Finset.mem_univ j)
  have hm := Finset.sum_erase_add Finset.univ
    (fun k ↦ W G t m k * x G t k) (Finset.mem_univ j)
  unfold corridorRaw rawInput
  change _ + _ + (∑ k, W G t p k * x G t k) -
    (_ + _ + (∑ k, W G t m k * x G t k)) = _
  rw [← hp, ← hm]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  unfold value
  ring

theorem reversed (G : SharpPath N n V Λ)
    (hr : PhysicalCoefficientRegularity G.data) (hu : Measurable G.input)
    (p m j : Fin N) {H star allowance : ℝ} (hH : 0 ≤ H)
    (ξ : ℝ → ℝ) (hξ : Continuous ξ)
    (hid : ∀ t ∈ Icc 0 H, ξ t =
      G.driver t.toNNReal (.inl (p, j)) - G.driver t.toNNReal (.inl (m, j)))
    (hpos : ∀ t ∈ Icc 0 H, 0 ≤ damping G p m t)
    (excitation : ∀ t ∈ Icc 0 H, forcing G p m j t ≤ -damping G p m t * star)
    (noise : ∀ t ∈ Icc 0 H, |ξ t| ≤ allowance) :
    value G p m j H ≤ doseRetention (damping G p m) H * value G p m j 0 -
      star * (1 - doseRetention (damping G p m) H) + 2 * allowance := by
  have ha : damping G m p = damping G p m := by
    funext t; unfold damping; ring
  have hf : forcing G m p j = fun t ↦ -forcing G p m j t := by
    funext t; unfold forcing; ring
  have h := acquisition G hr hu m p j (star := star) (allowance := allowance)
    hH (fun t ↦ -ξ t) hξ.neg
    (by intro t ht; rw [hid t ht]; ring) (by simpa only [ha] using hpos)
    (by intro t ht; rw [ha, hf]; dsimp; linarith [excitation t ht])
    (by simpa only [abs_neg] using noise)
  rw [ha] at h
  unfold value at h ⊢
  linarith

/-- Full raw-input and common-pool test. This checks the transformed raw
inputs and clipping against the actual normalization pool; a relation sign
alone is not used as a target-gap premise. -/
theorem target_gap (G : SharpPath N n V Λ) (p m : Fin N) (t gap : ℝ)
    (raw : gap ≤ max (G.data.transform.ψ
      (corridorRaw G.data (G.input t) (G.pulse t) (G.state t) p) /
        pool G.data.activity.σ (assembledInputs G.data (G.input t) (G.pulse t) (G.state t)) -
          G.data.activity.g) 0 -
      max (G.data.transform.ψ
        (corridorRaw G.data (G.input t) (G.pulse t) (G.state t) m) /
          pool G.data.activity.σ (assembledInputs G.data (G.input t) (G.pulse t) (G.state t)) -
            G.data.activity.g) 0) : gap ≤ G.target p t - G.target m t := raw

/-- Native activity probe with both coordinates off the actual floor.
The targets are the complete normalized targets, and the noise is their
original activity innovation difference. -/
theorem probe (G : SharpPath N n V Λ) (p m : Fin N)
    {H gap allowance : ℝ} (hH : 0 ≤ H)
    (ξ : ℝ → ℝ) (hξ : Continuous ξ)
    (hid : ∀ t ∈ Icc 0 H, ξ t =
      G.driver t.toNNReal (.inr (.inl p)) - G.driver t.toNNReal (.inr (.inl m)))
    (offFloor : ∀ t ∈ Icc 0 H, 0 < x G t p ∧ 0 < x G t m)
    (targets : ∀ t ∈ Icc 0 H, gap ≤ G.target p t - G.target m t)
    (noise : ∀ t ∈ Icc 0 H, |ξ t| ≤ allowance) :
    Real.exp (-G.data.activity.ν * H) * (x G 0 p - x G 0 m) +
      gap * (1 - Real.exp (-G.data.activity.ν * H)) - 2 * allowance ≤ x G H p - x G H m := by
  let ν := G.data.activity.ν
  let μ : ℝ → ℝ := fun _ ↦ ν
  let f : ℝ → ℝ := fun t ↦ ν * (G.target p t - G.target m t)
  have hμ : IntervalIntegrable μ volume 0 H := intervalIntegrable_const
  have hf : IntervalIntegrable f volume 0 H :=
    ((G.target_integrable p hH).sub (G.target_integrable m hH)).const_mul ν
  have he := linear_variation_kernel (W0 := x G 0 p - x G 0 m)
    hH (fun t ↦ x G t p - x G t m) ξ μ f
    hμ hf (by unfold x mindActivity; fun_prop) hξ (by
      intro t ht
      have hp := G.activity_increment p le_rfl ht.1
      have hm := G.activity_increment m le_rfl ht.1
      have hrp := (G.reflection_field p).2.2.2 0 t le_rfl ht.1
        (fun s hs ↦ (offFloor s ⟨hs.1, hs.2.trans ht.2⟩).1)
      have hrm := (G.reflection_field m).2.2.2 0 t le_rfl ht.1
        (fun s hs ↦ (offFloor s ⟨hs.1, hs.2.trans ht.2⟩).2)
      have hi := intervalIntegral.integral_sub
        (G.drift_integrable (.inr (.inl p)) le_rfl ht.1)
        (G.drift_integrable (.inr (.inl m)) le_rfl ht.1)
      have hieq : (∫ u in (0 : ℝ)..t, f u - μ u * (x G u p - x G u m)) =
          (∫ u in (0 : ℝ)..t, assembledDrift G.data (G.input u) (G.pulse u) (G.state u)
            (.inr (.inl p))) -
          (∫ u in (0 : ℝ)..t, assembledDrift G.data (G.input u) (G.pulse u) (G.state u)
            (.inr (.inl m))) := by
        rw [← hi]
        apply intervalIntegral.integral_congr
        intro u _
        simp only [f, μ, ν, SharpPath.target, assembledDrift, Sum.elim_inr, Sum.elim_inl, x]
        ring
      rw [hieq, hid t ht]
      simp only [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, sub_zero] at hp hm
      rw [← hrp, sub_self, add_zero] at hp
      rw [← hrm, sub_self, add_zero] at hm
      simp only [x] at *
      simp only [SharpPath.target] at hp hm
      simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
      linarith)
  have hforce : gap * (1 - doseRetention μ H) ≤
      ∫ t in (0 : ℝ)..H, doseKernel μ H t * f t := by
    have h := intervalIntegral.integral_mono_on hH
      ((doseKernel_loss_integrable hμ).mul_const gap)
      (hf.continuousOn_mul (doseKernel_continuousOn hμ)) (fun t ht ↦ by
        have hb := mul_le_mul_of_nonneg_left (targets t ht) G.data.activity.ν_pos.le
        have hk := mul_le_mul_of_nonneg_left hb (doseKernel_pos μ H t).le
        dsimp only [μ, f, ν] at *
        nlinarith)
    rw [intervalIntegral.integral_mul_const, doseKernel_loss_mass hμ] at h
    nlinarith
  have hn := damped_noise_bound hH hμ (fun _ _ ↦ G.data.activity.ν_pos.le)
    hξ.continuousOn (fun t ht ↦ by simpa only [Real.norm_eq_abs] using noise t ht)
  simp only [smul_eq_mul, Real.norm_eq_abs] at hn
  have hb : 0 ≤ allowance := (abs_nonneg _).trans (noise 0 ⟨le_rfl, hH⟩)
  have hr : 0 < doseRetention μ H := Real.exp_pos _
  have hconst : doseRetention μ H = Real.exp (-G.data.activity.ν * H) := by
    simp [doseRetention, μ, ν, intervalIntegral.integral_const, mul_comm]
  rw [← hconst, he]
  nlinarith [(abs_le.mp hn).1, mul_nonneg hr.le hb]

end Contrast
end
end MindFormal.A678NativeEncounter
