import MindFormal.Chapters.Ch13.A737AllaisWitness.Box
import MindFormal.Run.A630TwoRaces.PathEstimate
import MindFormal.Run.A630TwoRaces.Unfocused
import MindFormal.Equations.TargetLipschitz

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! On the certified run of the moving mind, every activity stays within an
explicit error of the reference through the whole questionnaire: the links
move at most `H ε K_W + b`, the values stay in their box, the received input
differs from the calendar only on the two ports, focus moves the drive by
`ε`, and the reference is an exact solution of the designed supports. -/
namespace MindFormal.A737AllaisWitness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A617Choice A630TwoRaces
  CountableContinuationRepair
open scoped NNReal ENNReal

variable {c : Cal} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : PageFamily.Coord 16 → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}

/-- The links' motion bound. -/
def EW (c : Cal) (ε b : ℝ) : ℝ := (4 * dd + 12) * (ε * KW c) + b

/-- The tracking error. -/
def Etrack (c : Cal) (ε b : ℝ) : ℝ :=
  (2 * b + 32 * (5 * ε + 16 * EW c ε b) + 2 * Wtot c * (32 * ε)) *
    Real.exp (2 * Wtot c * (4 * dd + 12)) + 32 * ε

theorem expConv_abs_le {f : ℝ → ℝ} {M t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (hM : ∀ w ∈ Icc 0 t, |f w| ≤ M) :
    |expConv 1 0 f t| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, ht⟩)
  have hu := expConv_upper (x₀ := 0) (a := 0) (M := M) le_rfl ht hf fun w hw ↦
    (le_abs_self _).trans (hM w hw)
  have hl := expConv_upper (x₀ := 0) (a := 0) (M := M) le_rfl ht hf.neg fun w hw ↦
    (neg_le_abs _).trans (hM w hw)
  have hneg : expConv 1 0 (-f) t = -expConv 1 0 f t := by
    simp only [expConv, Pi.neg_apply, mul_neg, intervalIntegral.integral_neg, zero_add]
  rw [expConv_zero] at hu hl
  rw [hneg] at hl
  have e1 : Real.exp (-(t - 0)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have e0 := Real.exp_pos (-(t - 0))
  rw [abs_le]; constructor <;> nlinarith

variable (F : Facts c) {ε ς b : ℝ} (hs : 0 < ς) (S : Small c ε b) {ω : Ω}
  (G : Run hB hnull F hs S ω)

include G in
theorem run_data : G.realization.path.data = (mindOf F S.ε_pos hs).drift := by
  rw [G.realization.data]; rfl

include G in
theorem run_box {s : ℝ} (hs' : s ∈ Icc 0 (4 * dd + 12)) :
    InCorridorBox (startState c) 1 1 1 1 (G.realization.path.state s) :=
  G.box_real (t := Hall) le_rfl le_top (by rwa [Hall_coe])

include G in
theorem run_start : G.realization.path.state 0 = startState c := by
  rw [G.realization.state, Real.toNNReal_zero]; exact G.stream

include G in
theorem run_noise {s : ℝ} (hs' : s ∈ Icc 0 (4 * dd + 12)) (co : PageFamily.Coord 16) :
    |G.realization.path.driver s.toNNReal co| ≤ b := by
  have hsH : s.toNNReal ≤ Hall := Real.toNNReal_le_iff_le_coe.mpr (by rw [Hall_coe]; exact hs'.2)
  exact G.noise co _ hsH le_top

include G in
theorem run_input {s : ℝ} (hs0 : 0 ≤ s) (j : Fin 16) :
    0 ≤ G.realization.path.input s j ∧ G.realization.path.input s j ≤ 6 ∧
    |G.realization.path.input s j - ubar c s j| ≤ 2 * ε := by
  rw [G.realization.input]
  obtain ⟨h, heq⟩ := experiment_input hB hnull F S.ε_pos hs s.toNNReal ω
  rw [heq, Real.coe_toNNReal _ hs0]
  have := emitInput_bounds F S.ε_pos.le hs0 h j
  exact ⟨this.1, by linarith [S.ε_le, this.2.1], this.2.2⟩

include G in
/-- The links move at most `H ε K_W + b`. -/
theorem run_links {s : ℝ} (hs' : s ∈ Icc 0 (4 * dd + 12)) (i j : Fin 16) :
    |mindRelation (G.realization.path.state s) i j - Wbar c i j| ≤ EW c ε b := by
  have hh := G.realization.path.coord_bound (.inl (i, j)) rfl hs'.1 (K := ε * KW c) (by
    intro w hw
    rw [run_data F hs S G]
    exact relation_writer F S.ε_pos S.ε_le hs _
      (run_box F hs S G ⟨hw.1.le, hw.2.le.trans hs'.2⟩) _ _
      (G.realization.path.input_nonneg w)
      (fun k ↦ (run_input F hs S G hw.1.le k).2.1) (G.realization.path.pulse_mem w) i j)
  rw [run_start F hs S G] at hh
  change |mindRelation (G.realization.path.state s) i j - mindRelation (startState c) i j| ≤
    ε * KW c * s + |G.realization.path.driver s.toNNReal (.inl (i, j))| at hh
  have hn := run_noise F hs S G hs' (.inl (i, j))
  have hK : ε * KW c * s ≤ (4 * dd + 12) * (ε * KW c) := by
    have := mul_nonneg S.ε_pos.le (KW_nonneg (c := c))
    nlinarith [hs'.2]
  change |mindRelation (G.realization.path.state s) i j - mindRelation (startState c) i j| ≤ _
  unfold EW
  linarith

theorem drive_eq (ε u q : ℝ) (v : PageFamily.Values) :
    DescriptionFamily.drive ε u q v = DescriptionFamily.drive ε u 0 v + ε * q := by
  simp only [DescriptionFamily.drive]; ring

theorem max_zero_lip (a a' : ℝ) : |max a 0 - max a' 0| ≤ |a - a'| := abs_max_sub_max_le_abs _ _ _

include G in
/-- The actual unfocused target against the reference target. -/
theorem run_move {s : ℝ} (hs' : s ∈ Icc 0 (4 * dd + 12)) (i : Fin 16) :
    |unfocusedTarget G.realization.path i s - Tbar c i s| ≤
      2 * (16 * (5 * ε + 16 * EW c ε b)) + 2 * Wtot c *
        ‖mindActivity (G.realization.path.state s) - fun k ↦ xbar c k s‖ := by
  set st := G.realization.path.state s
  set u := G.realization.path.input s
  set D := ‖mindActivity st - fun k ↦ xbar c k s‖
  have hbox := run_box F hs S G hs'
  have hdat := run_data F hs S G
  have hdes : zbar c s = fun j ↦ max (rawbar c s j) 0 :=
    funext fun j ↦ (design_identity F hs'.1 j).symm
  have hT : Tbar c i s = normalizedTarget (1 / 2) c.g (fun j ↦ max (rawbar c s j) 0) i := by
    rw [Tbar, hdes]
  have hU : unfocusedTarget G.realization.path i s = normalizedTarget (1 / 2) c.g
      (fun j ↦ max (DescriptionFamily.drive ε (u j) 0 (mindValue st j) + ε * mindTrace st j () +
        ∑ k, mindRelation st j k * mindActivity st k) 0) i := by
    unfold unfocusedTarget
    rw [hdat]
    rfl
  rw [hU, hT]
  refine (normalizedTarget_lipschitz (by norm_num) _ _ (fun _ ↦ le_max_right _ _)
    (fun _ ↦ le_max_right _ _) i).trans ?_
  have hrow (l : Fin 16) : |DescriptionFamily.drive ε (u l) 0 (mindValue st l) +
      ε * mindTrace st l () + ∑ k, mindRelation st l k * mindActivity st k - rawbar c s l| ≤
      5 * ε + 16 * EW c ε b + (∑ k, |Wbar c l k|) * D := by
    obtain ⟨hu0, -, hud⟩ := run_input F hs S G hs'.1 l
    have hD := DescriptionFamily.drive_bounds S.ε_pos.le hu0 (Or.inl rfl) (mindValue st l)
    have hr := hbox.2.1 l ()
    have hres : |ε * mindTrace st l ()| ≤ ε := by
      rw [abs_of_nonneg (mul_nonneg S.ε_pos.le hr.1)]; nlinarith [S.ε_pos]
    have hsum : |∑ k, mindRelation st l k * mindActivity st k - ∑ k, Wbar c l k * xbar c k s| ≤
        16 * EW c ε b + (∑ k, |Wbar c l k|) * D := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul, show (16 : ℝ) * EW c ε b = ∑ _k : Fin 16, EW c ε b by simp,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hx := hbox.1 k
      have hW := run_links F hs S G hs' l k
      have hdk : |mindActivity st k - xbar c k s| ≤ D := by
        have := norm_le_pi_norm (mindActivity st - fun k ↦ xbar c k s) k
        simpa [Real.norm_eq_abs] using this
      have e : mindRelation st l k * mindActivity st k - Wbar c l k * xbar c k s =
          (mindRelation st l k - Wbar c l k) * mindActivity st k +
            Wbar c l k * (mindActivity st k - xbar c k s) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hx.1]
        nlinarith [abs_nonneg (mindRelation st l k - Wbar c l k)]
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdk (abs_nonneg _)
    unfold rawbar
    have e : DescriptionFamily.drive ε (u l) 0 (mindValue st l) + ε * mindTrace st l () +
        ∑ k, mindRelation st l k * mindActivity st k - (ubar c s l + ∑ k, Wbar c l k * xbar c k s) =
        (DescriptionFamily.drive ε (u l) 0 (mindValue st l) - ubar c s l) +
          ε * mindTrace st l () + (∑ k, mindRelation st l k * mindActivity st k -
            ∑ k, Wbar c l k * xbar c k s) := by ring
    rw [e]
    have hdr : |DescriptionFamily.drive ε (u l) 0 (mindValue st l) - ubar c s l| ≤ 4 * ε := by
      rw [abs_le] at hud ⊢; constructor <;> linarith [hD.1, hD.2]
    calc _ ≤ |DescriptionFamily.drive ε (u l) 0 (mindValue st l) - ubar c s l| +
          |ε * mindTrace st l ()| + |∑ k, mindRelation st l k * mindActivity st k -
            ∑ k, Wbar c l k * xbar c k s| := abs_add_three _ _ _
      _ ≤ 4 * ε + ε + (16 * EW c ε b + (∑ k, |Wbar c l k|) * D) := by gcongr
      _ = _ := by ring
  calc 1 / (1 / 2) * ∑ l, |max (DescriptionFamily.drive ε (u l) 0 (mindValue st l) +
        ε * mindTrace st l () + ∑ k, mindRelation st l k * mindActivity st k) 0 -
        max (rawbar c s l) 0|
      ≤ 2 * ∑ l, (5 * ε + 16 * EW c ε b + (∑ k, |Wbar c l k|) * D) := by
        rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
          (max_zero_lip _ _).trans (hrow l)) (by norm_num)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold Wtot; push_cast; ring

include G in
/-- Focus moves each target by at most `32 ε`, so its convolution does too. -/
theorem run_pulse {t : ℝ} (ht : t ∈ Icc 0 (4 * dd + 12)) (i : Fin 16) :
    |directPulse G.realization.path (unfocusedTarget G.realization.path) i t| ≤ 32 * ε := by
  have hdat := run_data F hs S G
  have hν : G.realization.path.data.activity.ν = 1 := by rw [hdat]; rfl
  unfold directPulse
  rw [hν]
  refine expConv_abs_le ht.1 ((G.realization.path.target_integrable i ht.1).sub
    (native_unfocused_integrable G.realization i t)) fun w hw ↦ ?_
  set st := G.realization.path.state w
  set u := G.realization.path.input w
  set q := G.realization.path.pulse w
  have hTq : G.realization.path.target i w = normalizedTarget (1 / 2) c.g
      (fun j ↦ max (DescriptionFamily.drive ε (u j) (q j) (mindValue st j) +
        ε * mindTrace st j () + ∑ k, mindRelation st j k * mindActivity st k) 0) i := by
    unfold SharpPath.target; rw [hdat]; rfl
  have hT0 : unfocusedTarget G.realization.path i w = normalizedTarget (1 / 2) c.g
      (fun j ↦ max (DescriptionFamily.drive ε (u j) 0 (mindValue st j) +
        ε * mindTrace st j () + ∑ k, mindRelation st j k * mindActivity st k) 0) i := by
    unfold unfocusedTarget; rw [hdat]; rfl
  change |G.realization.path.target i w - unfocusedTarget G.realization.path i w| ≤ 32 * ε
  rw [hTq, hT0]
  refine (normalizedTarget_lipschitz (by norm_num) _ _ (fun _ ↦ le_max_right _ _)
    (fun _ ↦ le_max_right _ _) i).trans ?_
  calc 1 / (1 / 2) * ∑ l, |max (DescriptionFamily.drive ε (u l) (q l) (mindValue st l) +
        ε * mindTrace st l () + ∑ k, mindRelation st l k * mindActivity st k) 0 -
        max (DescriptionFamily.drive ε (u l) 0 (mindValue st l) +
        ε * mindTrace st l () + ∑ k, mindRelation st l k * mindActivity st k) 0|
      ≤ 2 * ∑ _l : Fin 16, ε := by
        rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by norm_num)
        refine (max_zero_lip _ _).trans ?_
        rw [drive_eq]
        have hq : q l ∈ ({0, 1} : Set ℝ) := G.realization.path.pulse_mem w l
        have : |ε * q l| ≤ ε := by
          rcases hq with h | h
          · rw [h, mul_zero, abs_zero]; exact S.ε_pos.le
          · rw [Set.mem_singleton_iff.mp h, mul_one, abs_of_pos S.ε_pos]
        calc _ = |ε * q l| := by ring_nf
          _ ≤ ε := this
    _ = 32 * ε := by simp; ring

include G in
/-- The tracking theorem: through the whole questionnaire every activity is
within `Etrack` of the reference. -/
theorem run_track {t : ℝ} (ht : t ∈ Icc 0 (4 * dd + 12)) (i : Fin 16) :
    |mindActivity (G.realization.path.state t) i - xbar c i t| ≤ Etrack c ε b := by
  have hdat := run_data F hs S G
  have hν : G.realization.path.data.activity.ν = 1 := by rw [hdat]; rfl
  let bar : C(ℝ, Fin 16 → ℝ) := ⟨fun t k ↦ xbar c k t,
    continuous_pi fun k ↦ xbar_continuous F k⟩
  have hEW : 0 ≤ EW c ε b := by
    unfold EW; have := mul_nonneg S.ε_pos.le (KW_nonneg (c := c)); have := dd_pos
    have := S.b_nonneg; positivity
  have hWt : 0 ≤ Wtot c := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hest := signed_path_estimate G.realization.path (H := 4 * dd + 12) (b := b)
    (Q := 2 * (16 * (5 * ε + 16 * EW c ε b))) (W := 2 * Wtot c) (P := 32 * ε)
    (by have := dd_pos; positivity) S.b_nonneg (by have := S.ε_pos; positivity)
    (by positivity) (by have := S.ε_pos; positivity)
    (unfocusedTarget G.realization.path) (fun k ↦ Tbar c k) bar
    (fun k ↦ native_unfocused_integrable G.realization k _)
    (fun k ↦ Tbar_integrable F k 0 _)
    (fun t' _ k ↦ by
      rw [hν, run_start F hs S G]
      rfl)
    (fun s' hs' k ↦ run_noise F hs S G hs' _)
    (fun t' ht' k ↦ run_pulse F hs S G ht' k)
    (fun t' ht' k ↦ run_move F hs S G ht' k) t ht i
  rw [hν] at hest
  have hp := run_pulse F hs S G ht i
  have e1 : Real.exp (-1 * (4 * dd + 12)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := dd_pos; linarith)
  have hexp := Real.exp_pos (1 * (2 * Wtot c) * (4 * dd + 12))
  change |mindActivity (G.realization.path.state t) i - xbar c i t -
    directPulse G.realization.path (unfocusedTarget G.realization.path) i t| ≤ _ at hest
  have hle : (2 * b + 2 * (16 * (5 * ε + 16 * EW c ε b)) +
      2 * Wtot c * (1 - Real.exp (-1 * (4 * dd + 12))) * (32 * ε)) *
      Real.exp (1 * (2 * Wtot c) * (4 * dd + 12)) ≤
      (2 * b + 32 * (5 * ε + 16 * EW c ε b) + 2 * Wtot c * (32 * ε)) *
        Real.exp (2 * Wtot c * (4 * dd + 12)) := by
    rw [show 1 * (2 * Wtot c) * (4 * dd + 12) = 2 * Wtot c * (4 * dd + 12) by ring]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have : 2 * Wtot c * (1 - Real.exp (-1 * (4 * dd + 12))) * (32 * ε) ≤
        2 * Wtot c * (32 * ε) := by
      have h0 := Real.exp_pos (-1 * (4 * dd + 12))
      have h1 : 2 * Wtot c * (1 - Real.exp (-1 * (4 * dd + 12))) ≤ 2 * Wtot c * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (by linarith [S.ε_pos] : (0 : ℝ) ≤ 32 * ε)
      linarith
    linarith
  have h1 := hest.trans hle
  set a := mindActivity (G.realization.path.state t) i - xbar c i t
  set dp := directPulse G.realization.path (unfocusedTarget G.realization.path) i t
  have h2 : |a| ≤ |a - dp| + |dp| := by
    calc |a| = |(a - dp) + dp| := by ring_nf
      _ ≤ |a - dp| + |dp| := abs_add_le _ _
  unfold Etrack
  linarith

end
end MindFormal.A737AllaisWitness
