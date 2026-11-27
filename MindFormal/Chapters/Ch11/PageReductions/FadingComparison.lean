import MindFormal.Example.PageReductions.FadingBounds
import MindFormal.Example.PageReductions.ScalarConvolution
import MindFormal.Chapters.Ch10.WriterBudget
set_option linter.style.header false

/-! PAGE1 A5's original activity and trace errors, with all writers live. -/
namespace MindFormal.PageReductions.Fading
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Flat.Parameters N) (G : EquationGround Ω (Flat.Coord N))
    (hG : CompletedEquationGround G) (H : ℝ≥0)
    (W : ConstructedWorld (Flat.mind P) G) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (Flat.experimentWorld P G hG H W) ω

/-- Every reference error is derived from the original own path. The
reference target is the explicit prescribed calendar target, not the actual
target, and the original A5 constants include the full relation envelope. -/
theorem fading_errors (hsat : P.saturated = true) (hres : P.residue = P.focus)
    (f : ℝ → Fin N → ℝ) {U b t : ℝ}
    (hU : 0 ≤ U) (hb : 0 ≤ b) (hbg : b < P.activity.g / 4) (ht : 0 ≤ t)
    (hf : ∀ i, IntervalIntegrable (fun s ↦ f s i) volume 0 t)
    (hu : ∀ r ∈ Ioc 0 t, ∀ i, (R).input r i ≤ U)
    (hmodel : ∀ᵐ r ∂volume, r ∈ Icc 0 t → ∀ i,
      normalizedTarget P.activity.σ P.activity.g ((R).input r) i = f r i)
    (hx : ∀ r ∈ Icc 0 t, ∀ i, |(R).driver r.toNNReal (.inr (.inl i))| ≤ b)
    (hw : ∀ r ∈ Icc 0 t, ∀ i j, |(R).driver r.toNNReal (.inl (i, j))| ≤ b) :
    ∀ s ∈ Icc 0 t, ∀ i,
      |mindActivity ((R).state s) i-expConv P.activity.ν 0 (fun r ↦ f r i) s| ≤
        errorZero P U t+(errorSlope P t+2)*b ∧
      |mindTrace ((R).state s) i ()-
        expConv P.rate 0 (expConv P.activity.ν 0 (fun r ↦ f r i)) s| ≤
        (1-Real.exp (-P.rate*s))*(errorZero P U t+(errorSlope P t+2)*b) := by
  let d := errorZero P U t+errorSlope P t*b
  have htarget := target_error P G hG H W ω hsat hres hU hb hbg hu hx hw
  have hstart : (R).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  have hsub {s : ℝ} (hs : s ∈ Icc 0 t) : uIcc 0 s ⊆ uIcc 0 t := by
    rw [uIcc_of_le hs.1, uIcc_of_le ht]
    exact Icc_subset_Icc le_rfl hs.2
  have ha : ∀ s ∈ Icc 0 t, ∀ i,
      |mindActivity ((R).state s) i-expConv P.activity.ν 0 (fun r ↦ f r i) s| ≤ d+2*b := by
    intro s hs i
    have hd : 0 ≤ d := (abs_nonneg _).trans (htarget 0 ⟨le_rfl, ht⟩ i)
    have hconv := convolution_uniform_le P.activity.ν_pos hs.1 hd
      ((R).target_integrable i hs.1) ((hf i).mono_set (hsub hs)) (by
        filter_upwards [hmodel] with r hr hrt
        rw [← hr ⟨hrt.1, hrt.2.trans hs.2⟩ i]
        exact htarget r ⟨hrt.1, hrt.2.trans hs.2⟩ i)
    have hc : (R).targetConv i s = expConv P.activity.ν 0 ((R).target i) s := by
      change expConv P.activity.ν (mindActivity ((R).state 0) i) _ _ = _
      rw [hstart]
      rfl
    have hn := (R).activity_near_targetConv i (fun r hr ↦ hx r hr i) s hs
    rw [hc] at hn
    exact (abs_sub_le _ (expConv P.activity.ν 0 ((R).target i) s) _).trans (by linarith)
  intro s hs i
  refine ⟨(ha s hs i).trans_eq (by dsimp [d]; ring), ?_⟩
  have heq := Logic.actual_trace_convolution R i () hs.1
  rw [hstart] at heq
  change mindTrace ((R).state s) i () = Real.exp (-P.rate*s)*0+
    P.rate*∫ r in (0:ℝ)..s, Real.exp (-P.rate*(s-r))*mindActivity ((R).state r) i at heq
  have hh := convolution_uniform P.rate_pos hs.1
    ((show Continuous fun r ↦ mindActivity ((R).state r) i from by
      unfold mindActivity; fun_prop).intervalIntegrable _ _)
    ((expConv_integral (ν := P.activity.ν) (x₀ := 0) hs.1
      ((hf i).mono_set (hsub hs))).1.continuousOn.intervalIntegrable)
    (Filter.Eventually.of_forall fun r hr ↦ ha r ⟨hr.1, hr.2.trans hs.2⟩ i)
  rw [heq]
  have hh' : |expConv P.rate 0 (fun r ↦ mindActivity ((R).state r) i) s-
      expConv P.rate 0 (expConv P.activity.ν 0 (fun r ↦ f r i)) s| ≤
      (1-Real.exp (-P.rate*s))*(errorZero P U t+(errorSlope P t+2)*b) :=
    hh.trans_eq (by dsimp [d]; ring)
  simpa only [expConv_eq] using hh'

def allowance (P : Flat.Parameters N) (U m t : ℝ) : ℝ :=
  min (P.activity.g/8) ((m-errorZero P U t)/(2*(errorSlope P t+2)))

theorem allowance_positive (P : Flat.Parameters N) {U m t : ℝ}
    (hm : errorZero P U t < m) : 0 < allowance P U m t := by
  have hg := P.activity.g_pos
  have hd := errorSlope_nonneg P t
  unfold allowance
  apply lt_min <;> positivity

theorem allowance_small (P : Flat.Parameters N) (U m t : ℝ) :
    allowance P U m t < P.activity.g/4 := by
  have hh := min_le_left (P.activity.g/8) ((m-errorZero P U t)/(2*(errorSlope P t+2)))
  change allowance P U m t ≤ _ at hh
  linarith [P.activity.g_pos]

theorem allowance_error (P : Flat.Parameters N) {U m t : ℝ}
    (hm : errorZero P U t < m) :
    errorZero P U t+(errorSlope P t+2)*allowance P U m t < m := by
  have hd : 0 < 2*(errorSlope P t+2) := by linarith [errorSlope_nonneg P t]
  have hh := (le_div_iff₀ hd).mp
    (min_le_right (P.activity.g/8) ((m-errorZero P U t)/(2*(errorSlope P t+2))))
  change allowance P U m t*(2*(errorSlope P t+2)) ≤ _ at hh
  nlinarith

end
end MindFormal.PageReductions.Fading
