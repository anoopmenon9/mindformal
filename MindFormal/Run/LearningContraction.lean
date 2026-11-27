import MindFormal.Run.LearningBrownianEvent
import MindFormal.Tools.ReflectedContraction
import MindFormal.Run.ReferenceConvolution
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
02.20 paragraph 4: the corridor from a verified continuing reference to the actual run with the
drift's one-sided (contraction) constant μ in place of its Lipschitz constant. In the weighted sup
norm max_v w_v|·| the error is Grönwall's bound at μ from the start error, its rate the field's
change over the noise's displacement, plus the input and focus mismatch, plus the noise's own
displacement; where μ < 0 it stays below the larger of the start error and rate/|μ| rather than
growing as e^{2KH}. The activity floor's reflection is included and never charged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {H : ℝ≥0} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.20 paragraph 4: THE CONTRACTION CORRIDOR'S ERROR, in the weighted sup norm with weights at
most W. With start error d0, driver norm dw, the field's weighted Lipschitz constant Kw over the
noise's displacement (at most 2dw) and its one-sided constant μ on the tube, K the proved joint
drift constant on input radius U and state radius B+C, and Δu, Δq the prefix integrals of the
input and focus mismatch: the larger of W·d0 and Grönwall's bound at μ with rate 2·Kw·dw at H, plus
max(1, e^{μH})·W·K·(Δu+Δq), plus the displacement 2·W·dw. -/
def learningContractionError (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d) (H U B C W Kw μ d0 dw Δu Δq : ℝ) : ℝ :=
  let K : ℝ := fullBoxLipschitz d hd U (B+C)
  max (W*d0) (gronwallBound (W*d0) μ (2*Kw*dw) H) + max 1 (Real.exp (μ*H)) * (W*K*(Δu+Δq)) +
    2*W*dw

/-- 02.20 RP7/RP9--RP10 paragraph 4, THE CONTRACTION CORRIDOR, constant-additive actual coupled run
versus a verified continuing reference. Primitive PhysicalCouplingData supply the actual solved
equation, its own input and pulse, physical invariance and start. Assume nonnegative radii U, B,
C, reference norm ≤ B, both input norms ≤ U, start error ≤ d0, driver norm ≤ dw, the prefix
integral bounds Δu, Δq on the input and native-focus mismatch, and positive weights w between
wmin and W with r/wmin ≤ C. On the reference's weighted tube of width r, at every time before H
and at the reference's input and focus: the drift's one-sided Lipschitz constant against the
reference is at most μ (of any sign), and its change between two states is at most Kw times their
sup distance (both for states with nonnegative traces). If the computed contraction error is
below r, the actual run stays within it of the reference in the weighted norm through H. No
corridor, box membership or actual bound is supplied; the floor's reflection is never charged. -/
theorem coupled_learning_contraction (D : PhysicalCouplingData H N n T Λ)
    (R : LearningReference D.data H) (w : CoordinateIndex (Fin N) n T Λ → ℚ)
    {U B C W wmin Kw μ r d0 dw Δu Δq : ℝ}
    (hU : 0 ≤ U) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hdw : 0 ≤ dw) (hΔu : 0 ≤ Δu) (hΔq : 0 ≤ Δq)
    (hwmin : 0 < wmin) (hwlo : ∀ v, wmin ≤ (w v : ℝ)) (hwhi : ∀ v, (w v : ℝ) ≤ W) (hW0 : 0 ≤ W)
    (hKw : 0 ≤ Kw)
    (href : ∀ t, ‖R.path t‖ ≤ B)
    (hinput : ∀ t ∈ Icc 0 (H : ℝ), ‖D.coupledInput t‖ ≤ U)
    (hrefinput : ∀ t ∈ Icc 0 (H : ℝ), ‖R.input t‖ ≤ U)
    (hstart : ‖D.start.val - R.start.val‖ ≤ d0) (hdriver : ∀ t, ‖D.driver t‖ ≤ dw)
    (hinput_error : ∀ t : HorizonTime H,
      (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledInput s-R.input s‖) ≤ Δu)
    (hfocus_error : ∀ t : HorizonTime H,
      (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledMode s-R.mode s‖) ≤ Δq)
    (hbox : r / wmin ≤ C)
    (osl : ∀ t ∈ Ico 0 (H : ℝ), ∀ z : MindState (Fin N) n T Λ, (∀ i, 0 ≤ mindTrace z i) →
      ‖weightMap w (z - R.path.IccExtend H.coe_nonneg t)‖ ≤ r →
      ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ‖weightMap w (z - R.path.IccExtend H.coe_nonneg t +
        h • (assembledDrift D.data (R.input t) (R.mode t) z -
          assembledDrift D.data (R.input t) (R.mode t) (R.path.IccExtend H.coe_nonneg t)))‖ ≤
        (1 + h * μ) * ‖weightMap w (z - R.path.IccExtend H.coe_nonneg t)‖)
    (lip : ∀ t ∈ Ico 0 (H : ℝ), ∀ z z' : MindState (Fin N) n T Λ, (∀ i, 0 ≤ mindTrace z i) →
      (∀ i, 0 ≤ mindTrace z' i) → ‖weightMap w (z - R.path.IccExtend H.coe_nonneg t)‖ ≤ r →
      ‖weightMap w (z' - R.path.IccExtend H.coe_nonneg t)‖ ≤ r →
      ‖weightMap w (assembledDrift D.data (R.input t) (R.mode t) z -
        assembledDrift D.data (R.input t) (R.mode t) z')‖ ≤ Kw * ‖z - z'‖)
    (hclose : learningContractionError D.data D.regular H U B C W Kw μ d0 dw Δu Δq < r) :
    ∀ t, ‖weightMap w (D.response D.coupledHistory t - R.path t)‖ ≤
      learningContractionError D.data D.regular H U B C W Kw μ d0 dw Δu Δq := by
  let x := D.response D.coupledHistory
  let f := fun s ↦ assembledDrift D.data (D.coupledInput s) (D.coupledMode s)
    (x.IccExtend H.coe_nonneg s)
  let g := learningForcing D.data H.coe_nonneg R.input R.mode R.path
  obtain ⟨hx0, hxphys, hf, hx⟩ := physical_response_spec D D.coupledHistory
  change IntervalIntegrable f volume 0 (H : ℝ) at hf
  change reflectedForcing H.coe_nonneg mindFloor f hf D.start.val D.driver = x at hx
  set L := weightMap w with hL
  let K : ℝ := fullBoxLipschitz D.data D.regular U (B+C)
  let M : ℝ := fullBoxDriftBound D.data D.regular U (B+C)
  let F := fun (s : ℝ) (z : MindState (Fin N) n T Λ) ↦
    assembledDrift D.data (R.input s) (R.mode s) z
  let m := fun s ↦ W*K*(‖D.coupledInput s-R.input s‖+‖D.coupledMode s-R.mode s‖)
  have hK : 0 ≤ K := (fullBoxLipschitz D.data D.regular U (B+C)).coe_nonneg
  have hw0 (v : CoordinateIndex (Fin N) n T Λ) : (0 : ℝ) < w v := hwmin.trans_le (hwlo v)
  have hWabs (v : CoordinateIndex (Fin N) n T Λ) : |(w v : ℝ)| ≤ W := by
    rw [abs_of_pos (hw0 v)]; exact hwhi v
  have hWL (v : MindState (Fin N) n T Λ) : ‖L v‖ ≤ W * ‖v‖ := weightMap_norm_le w hW0 hWabs v
  have hsup (v : MindState (Fin N) n T Λ) {ρ : ℝ} (hv : ‖L v‖ ≤ ρ) : ‖v‖ ≤ ρ / wmin := by
    have hρ : 0 ≤ ρ := (norm_nonneg _).trans hv
    refine (pi_norm_le_iff_of_nonneg (div_nonneg hρ hwmin.le)).mpr fun c ↦ ?_
    have h := abs_sub_le_of_weightMap (z := v) (c := 0) (by simpa using hv) (hw0 c)
    rw [Pi.zero_apply, sub_zero] at h
    rw [Real.norm_eq_abs]
    exact h.trans (div_le_div_of_nonneg_left hρ hwmin (hwlo c))
  -- the floor's reflection of the AC part, without the driver
  let xh := productReflection mindFloor (forcingInput H.coe_nonneg f hf D.start.val 0)
  have hdisp (t : HorizonTime H) : ‖x t - xh t‖ ≤ 2 * dw := by
    rw [← hx]
    apply productReflection_error mindFloor _ _ t hdw
    intro s _
    change ‖(D.start.val + (horizonPrimitive H.coe_nonneg f hf) s + D.driver s) -
      (D.start.val + (horizonPrimitive H.coe_nonneg f hf) s + 0)‖ ≤ dw
    rw [add_zero, add_sub_cancel_left]
    exact hdriver s
  have htrace (t : HorizonTime H) (i : Fin N) (l : Λ) :
      mindTrace (xh t) i l = mindTrace (x t) i l := by
    rw [← hx]
    change (productReflection mindFloor _ t) (.inr (.inr (.inr (i, l)))) =
      (productReflection mindFloor _ t) (.inr (.inr (.inr (i, l))))
    rw [(productReflection_coordinates mindFloor _ t _).2 rfl,
      (productReflection_coordinates mindFloor _ t _).2 rfl]
    change D.start.val _ + (horizonPrimitive H.coe_nonneg f hf t) _ + 0 =
      D.start.val _ + (horizonPrimitive H.coe_nonneg f hf t) _ + D.driver t _
    rw [show D.driver t (.inr (.inr (.inr (i, l)))) = 0 from D.driver_trace t i l]
  have hxhtr (t : HorizonTime H) : ∀ i, 0 ≤ mindTrace (xh t) i := fun i l ↦ by
    rw [htrace t i l]; exact (hxphys t).2 i l
  have hmode (t : ℝ) : ‖D.coupledMode t‖ ≤ 1 :=
    binary_array_norm _ (historyPulse_binary _ _ _)
  have hrmode (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) : ‖R.mode t‖ ≤ 1 :=
    binary_array_norm _ (R.mode_binary t ht)
  have hui : IntervalIntegrable (fun t ↦ ‖D.coupledInput t-R.input t‖) volume 0 (H : ℝ) :=
    bounded_input_difference_integrable H.coe_nonneg _ _
    (D.world.measurable _ (D.coupledHistory false).property)
    R.input_measurable hinput hrefinput
  have hqi : IntervalIntegrable (fun t ↦ ‖D.coupledMode t-R.mode t‖) volume 0 (H : ℝ) :=
    bounded_input_difference_integrable H.coe_nonneg _ _
    (historyPulse_measurable _ _) R.mode_measurable (fun t _ ↦ hmode t) hrmode
  have hm : IntervalIntegrable m volume 0 (H : ℝ) := (hui.add hqi).const_mul (W*K)
  have hm0 : ∀ s ∈ Icc 0 (H : ℝ), 0 ≤ m s := fun s _ ↦ by positivity
  have hbudget (t : HorizonTime H) : (∫ s in (0 : ℝ)..(t : ℝ), m s) ≤ W*K*(Δu+Δq) := by
    have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 (H : ℝ) := by
      rw [uIcc_of_le t.property.1, uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl t.property.2
    have hu := hui.mono_set hsub
    have hq := hqi.mono_set hsub
    change (∫ s in (0 : ℝ)..(t : ℝ),
      W*K*(‖D.coupledInput s-R.input s‖+‖D.coupledMode s-R.mode s‖)) ≤ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hu hq]
    exact mul_le_mul_of_nonneg_left (add_le_add (hinput_error t) (hfocus_error t))
      (mul_nonneg hW0 hK)
  have hrefB (t : HorizonTime H) : ‖R.path t‖ ≤ B + C := (href t).trans (le_add_of_nonneg_right hC)
  have hun (t : HorizonTime H) : 0 ≤ D.coupledInput t := by
    simpa only [PhysicalCouplingData.coupledInput, PhysicalWorld.input,
      max_eq_left t.property.1] using
      D.world.nonnegative _ (D.coupledHistory false).property t t.property
  set Eh := max (W*d0) (gronwallBound (W*d0) μ (2*Kw*dw) H) +
    max 1 (Real.exp (μ*H)) * (W*K*(Δu+Δq)) with hEh
  have hEdef : learningContractionError D.data D.regular H U B C W Kw μ d0 dw Δu Δq =
      Eh + 2*W*dw := rfl
  have hgM (t : HorizonTime H) : ‖g t‖ ≤ M := by
    change ‖assembledDrift D.data (R.input t) (R.mode t) (R.path.IccExtend H.coe_nonneg t)‖ ≤ M
    rw [show R.path.IccExtend H.coe_nonneg t = R.path t from Set.IccExtend_val _ R.path t]
    exact physicalDrift_box_bound D.data D.regular hU (add_nonneg hB hC) _ _ _
      (hrefinput t t.property) (hrmode t t.property) (hrefB t) (R.input_nonnegative t t.property)
      (R.mode_binary t t.property) (R.physical t).2
  have hc := reflected_contraction (H := (H : ℝ)) H.coe_nonneg mindFloor f g hf R.integrable
    D.start.val R.start.val xh R.path rfl (learningReference_floor_inactive R).symm
    (fun j hj ↦ by
      rcases j with ij | (i | (iba | il))
      · simp [mindFloor] at hj
      · exact D.start.property.1 i
      · simp [mindFloor] at hj
      · simp [mindFloor] at hj)
    (fun t j hj ↦ by
      rcases j with ij | (i | (iba | il))
      · simp [mindFloor] at hj
      · exact (R.physical t).1 i
      · simp [mindFloor] at hj
      · simp [mindFloor] at hj)
    w (W := W) (M := M) (μ := μ) (c := 2*Kw*dw) (δ := W*d0) (Δ := W*K*(Δu+Δq))
    (r := r - 2*W*dw) hW0 hWabs (by positivity) F
    (fun t ↦ by
      change assembledDrift D.data (R.input t) (R.mode t) (R.path.IccExtend H.coe_nonneg t) = _
      rw [show R.path.IccExtend H.coe_nonneg t = R.path t from Set.IccExtend_val _ R.path t])
    hgM m hm hm0 hbudget
    (fun t ht ↦ by
      have h2W : 0 ≤ 2*W*dw := by positivity
      have hxhR : ‖L (xh t - R.path t)‖ ≤ r := by linarith
      have hxR : ‖L (x t - R.path t)‖ ≤ r := by
        have h1 : x t - R.path t = (xh t - R.path t) + (x t - xh t) := by abel
        rw [h1, map_add]
        refine (norm_add_le _ _).trans ?_
        have := (hWL (x t - xh t)).trans (mul_le_mul_of_nonneg_left (hdisp t) hW0)
        linarith
      have hxB : ‖x t‖ ≤ B + C := by
        have h1 := hsup _ hxR
        have h2 := norm_le_norm_sub_add (x t) (R.path t)
        have h3 : r / wmin ≤ C := hbox
        linarith [href t]
      have hxhB : ‖xh t‖ ≤ B + C := by
        have h1 := hsup _ hxhR
        have h2 := norm_le_norm_sub_add (xh t) (R.path t)
        linarith [href t]
      have hfx : f t = assembledDrift D.data (D.coupledInput t) (D.coupledMode t) (x t) := by
        change assembledDrift D.data _ _ (x.IccExtend H.coe_nonneg t) = _
        rw [show x.IccExtend H.coe_nonneg t = x t from Set.IccExtend_val _ x t]
      refine ⟨?_, fun htH ↦ ⟨?_, ?_⟩⟩
      · rw [hfx]
        exact physicalDrift_box_bound D.data D.regular hU (add_nonneg hB hC) _ _ _
          (hinput t t.property) (hmode t) hxB (hun t) (historyPulse_binary _ _ _) (hxphys t).2
      · have hRt : R.path.IccExtend H.coe_nonneg t = R.path t := Set.IccExtend_val _ _ t
        have hl := lip t ⟨t.property.1, htH⟩ (x t) (xh t) (hxphys t).2 (hxhtr t)
          (by rw [hRt]; exact hxR) (by rw [hRt]; exact hxhR)
        have hd := physicalDrift_box_difference D.data D.regular hU (add_nonneg hB hC)
          (D.coupledInput t) (D.coupledMode t) (R.input t) (R.mode t) (x t) (x t)
          (hinput t t.property) (hmode t) hxB (hrefinput t t.property) (hrmode t t.property)
          hxB (hun t) (R.input_nonnegative t t.property) (historyPulse_binary _ _ _)
          (R.mode_binary t t.property) (hxphys t).2 (hxphys t).2
        rw [sub_self, norm_zero, add_zero] at hd
        rw [hfx]
        have hsplit : assembledDrift D.data (D.coupledInput t) (D.coupledMode t) (x t) -
            F t (xh t) = (assembledDrift D.data (D.coupledInput t) (D.coupledMode t) (x t) -
              F t (x t)) + (F t (x t) - F t (xh t)) := by abel
        rw [hsplit, map_add]
        refine (norm_add_le _ _).trans ?_
        have h1 := (hWL _).trans (mul_le_mul_of_nonneg_left hd hW0)
        have h2 := hl.trans (mul_le_mul_of_nonneg_left (hdisp t) hKw)
        change ‖L _‖ + ‖L _‖ ≤ 2*Kw*dw +
          W*K*(‖D.coupledInput t-R.input t‖+‖D.coupledMode t-R.mode t‖)
        nlinarith [h1, h2]
      · have hRt : R.path.IccExtend H.coe_nonneg t = R.path t := Set.IccExtend_val _ _ t
        have h := osl t ⟨t.property.1, htH⟩ (xh t) (hxhtr t) (by rw [hRt]; exact hxhR)
        rw [hRt] at h
        exact h)
    (by
      change ‖L (D.start.val - R.start.val)‖ ≤ W*d0
      exact (hWL _).trans (mul_le_mul_of_nonneg_left hstart hW0))
    (by rw [hEdef] at hclose; linarith)
  intro t
  have h1 := (hc t).1
  have hmax : max 1 (Real.exp (μ * t)) ≤ max 1 (Real.exp (μ * H)) := by
    rcases le_total 0 μ with hμ | hμ
    · exact max_le_max le_rfl (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hμ))
    · exact max_le (le_max_left _ _) ((Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg hμ t.property.1)).trans (le_max_left _ _))
  have hΔ : 0 ≤ W*K*(Δu+Δq) := by positivity
  have h2 := gronwallBound_le_max (δ := W*d0) (μ := μ) (ε := 2*Kw*dw) (by positivity) t.property
  have h3 := mul_le_mul_of_nonneg_right hmax hΔ
  have hsplit : x t - R.path t = (xh t - R.path t) + (x t - xh t) := by abel
  change ‖L (x t - R.path t)‖ ≤ _
  rw [hEdef, hsplit, map_add]
  refine (norm_add_le _ _).trans ?_
  have h4 := (hWL (x t - xh t)).trans (mul_le_mul_of_nonneg_left (hdisp t) hW0)
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]
    {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 02.20 paragraph 4: quantitative controls of the CONTRACTION CORRIDOR for the actual run, for
any case of noise: the corridor's radii, start and integrated input/focus mismatch, the positive
source levels whose driver allowance is at most dw, and the world event, as in the Lipschitz
corridor; and, on the reference's weighted tube of width r (r/wmin ≤ C) at every time before H,
the drift's one-sided Lipschitz constant μ against the reference and its weighted Lipschitz
constant Kw, with the computed contraction error below r. No actual state, distance, event mass or
solved equation is a field. -/
structure LearningContractionControl (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    {H : ℝ≥0} (R : Ω → LearningReference S.data H) where
  U : ℝ
  B : ℝ
  C : ℝ
  d0 : ℝ
  dw : ℝ
  Δu : ℝ
  Δq : ℝ
  εu : ℝ
  weight : CoordinateIndex (Fin N) n T Λ → ℚ
  wmin : ℝ
  W : ℝ
  Kw : ℝ
  μ : ℝ
  r : ℝ
  hU : 0 ≤ U
  hB : 0 ≤ B
  hC : 0 ≤ C
  hdw : 0 ≤ dw
  hΔu : 0 ≤ Δu
  hΔq : 0 ≤ Δq
  hwmin : 0 < wmin
  weight_lower : ∀ v, wmin ≤ (weight v : ℝ)
  weight_upper : ∀ v, (weight v : ℝ) ≤ W
  hW : 0 ≤ W
  hKw : 0 ≤ Kw
  levels : J → ℝ
  levels_pos : ∀ j, 0 < levels j
  rows : ∀ i, S.driver.allow levels i ≤ dw
  world : Set Ω
  world_measurable : MeasurableSet world
  world_mass : 1-εu ≤ S.μ.real world
  reference_bound : ∀ z t, ‖(R z).path t‖ ≤ B
  reference_input : ∀ z, ∀ t ∈ Icc 0 (H : ℝ), ‖(R z).input t‖ ≤ U
  start_bound : ∀ z, ‖(S.start z).val-(R z).start.val‖ ≤ d0
  input_bound : ∀ z ∈ world, ∀ t ∈ Icc 0 (H : ℝ), ‖(S.globalData z).input t‖ ≤ U
  input_error : ∀ z ∈ world, ∀ t : HorizonTime H,
    (∫ s in (0 : ℝ)..(t : ℝ), ‖(S.globalData z).input s-(R z).input s‖) ≤ Δu
  focus_error : ∀ z ∈ world, ∀ t : HorizonTime H,
    (∫ s in (0 : ℝ)..(t : ℝ), ‖(S.globalData z).pulse s-(R z).mode s‖) ≤ Δq
  box : r / wmin ≤ C
  one_sided : ∀ z, ∀ t ∈ Ico 0 (H : ℝ), ∀ y : MindState (Fin N) n T Λ,
    (∀ i, 0 ≤ mindTrace y i) → ‖weightMap weight (y - (R z).path.IccExtend H.coe_nonneg t)‖ ≤ r →
    ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ‖weightMap weight (y - (R z).path.IccExtend H.coe_nonneg t +
      h • (assembledDrift S.data ((R z).input t) ((R z).mode t) y -
        assembledDrift S.data ((R z).input t) ((R z).mode t)
          ((R z).path.IccExtend H.coe_nonneg t)))‖ ≤
      (1 + h * μ) * ‖weightMap weight (y - (R z).path.IccExtend H.coe_nonneg t)‖
  lipschitz : ∀ z, ∀ t ∈ Ico 0 (H : ℝ), ∀ y y' : MindState (Fin N) n T Λ,
    (∀ i, 0 ≤ mindTrace y i) → (∀ i, 0 ≤ mindTrace y' i) →
    ‖weightMap weight (y - (R z).path.IccExtend H.coe_nonneg t)‖ ≤ r →
    ‖weightMap weight (y' - (R z).path.IccExtend H.coe_nonneg t)‖ ≤ r →
    ‖weightMap weight (assembledDrift S.data ((R z).input t) ((R z).mode t) y -
      assembledDrift S.data ((R z).input t) ((R z).mode t) y')‖ ≤ Kw * ‖y - y'‖
  closure : learningContractionError S.data S.regular H U B C W Kw μ d0 dw Δu Δq < r

/-- 02.20 paragraph 4: the contraction corridor's computed weighted error. -/
def LearningContractionControl.error {S : PhysicalNoiseData Ω N n T Λ J 𝒩}
    {H : ℝ≥0} {R : Ω → LearningReference S.data H} (P : LearningContractionControl S R) : ℝ :=
  learningContractionError S.data S.regular H P.U P.B P.C P.W P.Kw P.μ P.d0 P.dw P.Δu P.Δq

/-- 02.20 RP6/RP10: one failure allowance, the noise driver's stray failure at the levels plus
explicit world-input failure, clipped at one. -/
def LearningContractionControl.failure {S : PhysicalNoiseData Ω N n T Λ J 𝒩}
    {H : ℝ≥0} {R : Ω → LearningReference S.data H} (P : LearningContractionControl S R) : ℝ :=
  min 1 (P.εu+S.driver.failure H P.levels)

/-- 02.20 RP9--RP10 paragraph 4, THE CONTRACTION CORRIDOR'S EVENT, actual run, for any case of
noise: under the complete primitive PhysicalNoiseData hypotheses, a probability measure, a family
of verified continuing references and LearningContractionControl, one measurable event of mass at
least 1-failure on which every actual global state stays within the computed contraction error
of the reference in the weighted sup norm through H. The actual equations, native modes and
corridor are proved, never assumed. -/
theorem physical_learning_contraction_event (S : PhysicalNoiseData Ω N n T Λ J 𝒩)
    [IsProbabilityMeasure S.μ] {H : ℝ≥0} (R : Ω → LearningReference S.data H)
    (P : LearningContractionControl S R) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-P.failure ≤ S.μ.real good ∧
      ∀ z ∈ good, ∀ t ∈ Icc 0 (H : ℝ),
        ‖weightMap P.weight ((S.globalData z).state t - (R z).path.IccExtend H.coe_nonneg t)‖ ≤
          P.error := by
  have hA : MeasurableSet {z | S.Good z} :=
    (S.filtration.le 0) _ (physicalBrownian_good_measurable S)
  obtain ⟨good, hgood, hsub, hmass, hnoise⟩ := noise_excursion_event S.driver
    H P.levels P.levels_pos P.world {z | S.Good z}
    P.world_measurable hA (physicalBrownian_good_ae S) P.world_mass
  refine ⟨good, hgood, hmass, ?_⟩
  intro z hz
  have hw := (hsub hz).1
  have hAz : S.Good z := (hsub hz).2
  let G := S.globalData z
  let D := G.toFinite H
  have hdr (t : HorizonTime H) : ‖D.driver t‖ ≤ P.dw := by
    have he : D.driver t = S.driver.path ⟨t, t.property.1⟩ z := by
      simp only [D, G, PhysicalGlobalData.toFinite, PhysicalNoiseData.globalData,
        hAz, dite_true, ContinuousMap.coe_mk]
    rw [he]
    apply (pi_norm_le_iff_of_nonneg P.hdw).mpr
    intro i
    exact (hnoise z hz ⟨t, t.property.1⟩ t.property.2 i).trans (P.rows i)
  have hi (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) : D.coupledInput t = G.input t :=
    (physicalGlobal_input_eq G H t ht).symm
  have hq (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) : D.coupledMode t = G.pulse t :=
    funext (fun i ↦ (physicalGlobal_pulse_eq G H t ht i).symm)
  have hierr (t : HorizonTime H) :
      (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledInput s-(R z).input s‖) ≤ P.Δu := by
    have he : (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledInput s-(R z).input s‖) =
        (∫ s in (0 : ℝ)..(t : ℝ), ‖G.input s-(R z).input s‖) := by
      apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
      intro s hs
      dsimp only
      rw [hi s ⟨hs.1.le, hs.2.le.trans t.property.2⟩]
    rw [he]
    exact P.input_error z hw t
  have hqerr (t : HorizonTime H) :
      (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledMode s-(R z).mode s‖) ≤ P.Δq := by
    have he : (∫ s in (0 : ℝ)..(t : ℝ), ‖D.coupledMode s-(R z).mode s‖) =
        (∫ s in (0 : ℝ)..(t : ℝ), ‖G.pulse s-(R z).mode s‖) := by
      apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
      intro s hs
      dsimp only
      rw [hq s ⟨hs.1.le, hs.2.le.trans t.property.2⟩]
    rw [he]
    exact P.focus_error z hw t
  have hc := coupled_learning_contraction D (R z) P.weight P.hU P.hB P.hC P.hdw P.hΔu P.hΔq
    P.hwmin P.weight_lower P.weight_upper P.hW P.hKw (P.reference_bound z)
    (fun t ht ↦ by rw [hi t ht]; exact P.input_bound z hw t ht)
    (P.reference_input z) (P.start_bound z) hdr hierr hqerr P.box (P.one_sided z)
    (P.lipschitz z) P.closure
  intro t ht
  let t' : HorizonTime H := ⟨t, ht⟩
  have hs : G.state t = D.response D.coupledHistory t' := by
    rw [physicalGlobal_state_eq G H t ht]
    exact Set.IccExtend_val H.coe_nonneg _ t'
  have hr : (R z).path.IccExtend H.coe_nonneg t = (R z).path t' :=
    Set.IccExtend_val H.coe_nonneg (R z).path t'
  change ‖weightMap P.weight (G.state t - (R z).path.IccExtend H.coe_nonneg t)‖ ≤ P.error
  rw [hs, hr]
  exact hc t'

end
end MindFormal
