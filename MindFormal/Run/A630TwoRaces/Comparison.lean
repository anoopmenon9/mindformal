import MindFormal.Run.A630TwoRaces.Unfocused
import MindFormal.Tools.A630TwoRaces.Reference
import MindFormal.Tools.A630TwoRaces.Finite
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped BigOperators NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def activityClamp (x : Fin N → ℝ) : Fin N → ℝ := fun i ↦ min 1 (max 0 (x i))

theorem activityClamp_bounds (x : Fin N → ℝ) (i : Fin N) :
    0 ≤ activityClamp x i ∧ activityClamp x i ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem activityClamp_eq (x : Fin N → ℝ) (h : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    activityClamp x = x := by
  ext i
  exact min_eq_right ((max_le_iff.mpr ⟨zero_le_one, (h i).2⟩)) |>.trans
    (max_eq_right (h i).1)

theorem activityClamp_lipschitz : LipschitzWith 1 (activityClamp (N := N)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hm := abs_min_sub_min_le_max (1 : ℝ) (max 0 (x i)) 1 (max 0 (y i))
  simp only [sub_self, abs_zero] at hm
  rw [max_eq_right (abs_nonneg (max 0 (x i) - max 0 (y i)))] at hm
  have hx : |max 0 (x i) - max 0 (y i)| ≤ |x i - y i| := by
    simpa only [max_comm] using abs_max_sub_max_le_abs (x i) (y i) 0
  exact hm.trans (hx.trans (by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) i))

def frozenTarget (d : MindDriftData (Fin N) n T Λ)
    (s0 : MindState (Fin N) n T Λ) (u : ℝ → Fin N → ℝ)
    (t : ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  normalizedTarget d.activity.σ d.activity.g
    (assembledInputs d (u t) 0 (heldState s0 x)) i

omit [Fintype T] [Fintype Λ] in
/-- All pool rows enter the error, including the old relation matrix's
feedback on accumulated activity. Drive and residue differences here are
the primitive local coefficient estimates, not target enclosures. -/
theorem target_move_bound (d : MindDriftData (Fin N) n T Λ)
    (s s0 : MindState (Fin N) n T Λ) (u ub xb : Fin N → ℝ)
    {D R EW Lψ : ℝ} (hLψ : 0 ≤ Lψ)
    (hx : ∀ j, 0 ≤ mindActivity s j ∧ mindActivity s j ≤ 1)
    (hW : ∀ i j, |mindRelation s i j - mindRelation s0 i j| ≤ EW)
    (hD : ∀ i, |d.drive (u i) 0 (mindValue s i) -
      d.drive (ub i) 0 (mindValue s0 i)| ≤ D)
    (hR : ∀ i, |d.residue (mindTrace s i) - d.residue (mindTrace s0 i)| ≤ R)
    (hψ : ∀ i, |d.transform.ψ (corridorRaw d u 0 s i) -
      d.transform.ψ (corridorRaw d ub 0 (heldState s0 xb) i)| ≤
      Lψ * |corridorRaw d u 0 s i - corridorRaw d ub 0 (heldState s0 xb) i|)
    (i : Fin N) :
    |normalizedTarget d.activity.σ d.activity.g (assembledInputs d u 0 s) i -
      normalizedTarget d.activity.σ d.activity.g
        (assembledInputs d ub 0 (heldState s0 xb)) i| ≤
      ((N : ℝ) * Lψ / d.activity.σ) * (D + R + (N : ℝ) * EW) + 
      (Lψ / d.activity.σ * ∑ l, ∑ k, |mindRelation s0 l k|) * 
        ‖mindActivity s - xb‖ := by
  have hraw (l : Fin N) :
      |corridorRaw d u 0 s l - corridorRaw d ub 0 (heldState s0 xb) l| ≤
        D + R + (N : ℝ) * EW + (∑ k, |mindRelation s0 l k|) * ‖mindActivity s - xb‖ := by
    have hh := corridorRaw_diff d s s0 u ub 0 0 xb l
      (Lu := 0) (Lq := 0) (Lv := 1) (LR := 1) (εv := D) (εr := R)
      (X := 1) (εW := EW) (by simpa using hD l) (by simpa using hR l) hx (hW l)
    have hs : ∑ k, |mindRelation s0 l k| * |mindActivity s k - xb k| ≤
        (∑ k, |mindRelation s0 l k|) * ‖mindActivity s - xb‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        norm_le_pi_norm (mindActivity s - xb) k
    simp only [zero_mul, zero_add, one_mul, Fintype.card_fin] at hh
    linarith
  have hJ (l : Fin N) :
      |assembledInputs d u 0 s l - assembledInputs d ub 0 (heldState s0 xb) l| ≤
        Lψ * (D + R + (N : ℝ) * EW + (∑ k, |mindRelation s0 l k|) * ‖mindActivity s - xb‖) :=
    (hψ l).trans (mul_le_mul_of_nonneg_left (hraw l) hLψ)
  have ht := normalizedTarget_lipschitz (g := d.activity.g) d.activity.σ_pos
    (assembledInputs d u 0 s) (assembledInputs d ub 0 (heldState s0 xb))
    (fun _ ↦ d.transform.nonneg _) (fun _ ↦ d.transform.nonneg _) i
  have hsum := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin N))) ↦ hJ l
  have he : ∑ l : Fin N, Lψ * 
      (D + R + (N : ℝ) * EW + (∑ k, |mindRelation s0 l k|) * ‖mindActivity s - xb‖) =
      Lψ * (N : ℝ) * (D + R + (N : ℝ) * EW) + 
        Lψ * (∑ l, ∑ k, |mindRelation s0 l k|) * ‖mindActivity s - xb‖ := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [he] at hsum
  apply ht.trans
  calc _ ≤ (1 / d.activity.σ) * 
        (Lψ * (N : ℝ) * (D + R + (N : ℝ) * EW) + 
          Lψ * (∑ l, ∑ k, |mindRelation s0 l k|) * ‖mindActivity s - xb‖) :=
      mul_le_mul_of_nonneg_left hsum (one_div_pos.mpr d.activity.σ_pos).le
    _ = _ := by ring

theorem frozen_measurable (d : MindDriftData (Fin N) n T Λ)
    (hd : PresenceIndependentRegularity d) (s0 : MindState (Fin N) n T Λ)
    (hs0 : PhysicalMindState s0) (u : ℝ → Fin N → ℝ)
    (hu : Measurable u) (hun : ∀ t, 0 ≤ u t) :
    Measurable (fun z : ℝ × (Fin N → ℝ) ↦ frozenTarget d s0 u z.1 (activityClamp z.2)) := by
  let d0 := {d with presenceDerivative := fun _ _ ↦ 0}
  have hreg : PhysicalCoefficientRegularity d0 := by
    refine ⟨hd.transform, hd.drive, hd.residue, hd.presence, ?_, hd.reward, hd.response,
      hd.gain, hd.beta_nonnegative, hd.beta_le_one, hd.drive_growth, hd.reward_growth,
      hd.response_growth, hd.gain_bound⟩
    intro R hR
    exact ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩
  let s : ℝ × (Fin N → ℝ) → MindState (Fin N) n T Λ :=
    fun z ↦ heldState s0 (activityClamp z.2)
  have hc : Continuous s := by
    apply continuous_pi
    intro c
    rcases c with ij | (i | (ibt | il)) <;>
      dsimp [s, heldState, activityClamp] <;> fun_prop
  apply measurable_pi_iff.mpr
  intro i
  have hm : Measurable (fun z : ℝ × (Fin N → ℝ) ↦
      assembledDrift (extendMindData d0) (u z.1) 0 (s z) (.inr (.inl i))) :=
    (measurable_pi_apply _).comp
      ((assembledDrift_localLipschitz _ (extendMindData_regular d0 hreg)).continuous.measurable.comp
        ((hu.comp measurable_fst).prodMk (measurable_const.prodMk hc.measurable)))
  have heq : (fun z : ℝ × (Fin N → ℝ) ↦ frozenTarget d s0 u z.1 (activityClamp z.2) i) =
      fun z ↦ d.activity.ν⁻¹ * 
        assembledDrift (extendMindData d0) (u z.1) 0 (s z) (.inr (.inl i)) + 
          mindActivity (s z) i := by
    funext z
    rw [extendMindData_drift_eq d0 (u z.1) 0 (s z) (hun z.1)
      (fun _ ↦ by simp) hs0.2]
    change frozenTarget d s0 u z.1 (activityClamp z.2) i =
      d.activity.ν⁻¹ * (d.activity.ν * 
        (frozenTarget d s0 u z.1 (activityClamp z.2) i - mindActivity (s z) i)) + 
          mindActivity (s z) i
    rw [← mul_assoc, inv_mul_cancel₀ d.activity.ν_pos.ne', one_mul, sub_add_cancel]
  rw [heq]
  exact (hm.const_mul _).add (((continuous_apply _).comp hc).measurable)

/-- TR1.14's reference is constructed from the frozen bank and reference
stream. Clamping is used only to extend the auxiliary target field for the
existence theorem; the resulting solution stays below 1-g, so it disappears. -/
theorem frozen_reference_exists (d : MindDriftData (Fin N) n T Λ)
    (hd : PresenceIndependentRegularity d) (s0 : MindState (Fin N) n T Λ)
    (hs0 : PhysicalMindState s0)
    (hx0 : ∀ i, mindActivity s0 i ≤ 1 - d.activity.g)
    (u : ℝ → Fin N → ℝ) (hu : Measurable u) (hun : ∀ t, 0 ≤ u t)
    {H Lψ : ℝ} (hH : 0 ≤ H) (hLψ : 0 ≤ Lψ)
    (hψ : ∀ t ∈ Icc 0 H, ∀ x y : Fin N → ℝ,
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) → (∀ i, 0 ≤ y i ∧ y i ≤ 1) → ∀ i,
      |d.transform.ψ (corridorRaw d (u t) 0 (heldState s0 x) i) -
        d.transform.ψ (corridorRaw d (u t) 0 (heldState s0 y) i)| ≤
      Lψ * |corridorRaw d (u t) 0 (heldState s0 x) i -
        corridorRaw d (u t) 0 (heldState s0 y) i|) :
    ∃ x : C(ℝ, Fin N → ℝ), x 0 = mindActivity s0 ∧
      (∀ t ∈ Icc 0 H, ∀ i, 0 ≤ x t i ∧ x t i ≤ 1 - d.activity.g) ∧
      (∀ i, IntervalIntegrable (fun t ↦ frozenTarget d s0 u t (x t) i) volume 0 H) ∧
      ∀ t ∈ Icc 0 H, ∀ i,
        x t i = expConv d.activity.ν (mindActivity s0 i)
          (fun s ↦ frozenTarget d s0 u s (x s) i) t := by
  let W := Lψ / d.activity.σ * ∑ l, ∑ k, |mindRelation s0 l k|
  have hW : 0 ≤ W := by
    have := d.activity.σ_pos
    dsimp [W]
    positivity
  let field := fun t x ↦ frozenTarget d s0 u t (activityClamp x)
  have hl (t) (ht : t ∈ Icc 0 H) : LipschitzWith ⟨W, hW⟩ (field t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hW (norm_nonneg _))).mpr fun i ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hh := target_move_bound d (heldState s0 (activityClamp x)) s0
      (u t) (u t) (activityClamp y) (D := 0) (R := 0) (EW := 0) hLψ
      (activityClamp_bounds x) (by intros; simp [mindRelation, heldState])
      (by intro j; change |d.drive (u t j) 0 (mindValue s0 j) -
        d.drive (u t j) 0 (mindValue s0 j)| ≤ 0; simp)
      (by intro j; change |d.residue (mindTrace s0 j) -
        d.residue (mindTrace s0 j)| ≤ 0; simp)
      (hψ t ht _ _ (activityClamp_bounds x) (activityClamp_bounds y)) i
    simp only [mul_zero, add_zero, zero_add] at hh
    change |field t x i - field t y i| ≤
      W * ‖activityClamp x - activityClamp y‖ at hh
    have hc := activityClamp_lipschitz.dist_le_mul x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hc
    exact hh.trans (mul_le_mul_of_nonneg_left hc hW)
  obtain ⟨x, h0, hx, hi, he⟩ := leaky_reference_exists hH d.activity.ν_pos field
    (frozen_measurable d hd s0 hs0 u hu hun) hl
    (fun t x i ↦ (assembledTarget_bounds d (u t) 0
      (heldState s0 (activityClamp x)) i).imp_right (fun h ↦ h.le))
    (mindActivity s0) (fun i ↦ ⟨hs0.1 i, hx0 i⟩)
  have hcl (t) (ht : t ∈ Icc 0 H) : activityClamp (x t) = x t :=
    activityClamp_eq _ (fun i ↦ ⟨(hx t ht i).1, (hx t ht i).2.trans
      (by have := d.activity.g_pos; linarith)⟩)
  have hfun (i) : (fun t ↦ frozenTarget d s0 u t (x t) i) =ᵐ[volume.restrict (uIoc 0 H)]
      (fun t ↦ field t (x t) i) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le hH] at ht
    simp only [field, hcl t ⟨ht.1.le, ht.2⟩]
  refine ⟨x, h0, hx, fun i ↦ (hi i).congr_ae (hfun i).symm, ?_⟩
  intro t ht i
  rw [he t ht i]
  have hh : (∫ s in (0 : ℝ)..t, Real.exp (d.activity.ν * s) * field s (x s) i) =
      ∫ s in (0 : ℝ)..t, Real.exp (d.activity.ν * s) * frozenTarget d s0 u s (x s) i := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    simp only [field, hcl s ⟨hs.1, hs.2.trans ht.2⟩]
  simp only [expConv, hh]

end
end MindFormal.A630TwoRaces
