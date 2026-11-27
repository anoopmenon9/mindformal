import MindFormal.Example.A654StandardsWhole.HistoryBox
import MindFormal.Run.A654StandardsWhole.History
import MindFormal.Tools.A654StandardsWhole.Convolution

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole.History
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.propDecidable Classical.decEq

variable {Ω : Type*} [MeasurableSpace Ω]
  {rateParam : ℚ} (hr : 0 < rateParam) (k x : ℚ)
  (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
  (u : ℚ) (hx : 0 ≤ x) (hu : 0 ≤ u)

abbrev episode := experiment hr k x G hG u hx hu

def Enclosed (ω : Ω) : Prop :=
  (episode hr k x G hG u hx hu).own.data.toPhysicalNoiseData.Good ω ∧
  ∀ t ∈ Icc (0 : ℝ) 3,
    InCorridorBox (prepared x hx).val 1 10 (1 / 1000000) (1 / 1000000)
      (((episode hr k x G hG u hx hu).supportHistory ω).state t) ∧
    ∀ c, |((episode hr k x G hG u hx hu).supportHistory ω).driver t.toNNReal c| <
      1 / 1000000000

theorem initial_activity (ω : Ω) :
    mindActivity (((episode hr k x G hG u hx hu).supportHistory ω).state 0) 0 = (x : ℝ) := by
  rw [physicalGlobal_state_zero]
  change (x : ℝ) = (x : ℝ)
  rfl

theorem initial_trace (ω : Ω) :
    mindTrace (((episode hr k x G hG u hx hu).supportHistory ω).state 0) 0 () = 10 := by
  rw [physicalGlobal_state_zero]
  change ((10 : ℚ) : ℝ) = 10
  norm_num

theorem trace_enclosure {ω : Ω} (hω : Enclosed hr k x G hG u hx hu ω)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) :
    10 * Real.exp (-(rateParam : ℝ) * t) ≤
      mindTrace (((episode hr k x G hG u hx hu).supportHistory ω).state t) 0 () ∧
    mindTrace (((episode hr k x G hG u hx hu).supportHistory ω).state t) 0 () ≤
      1 + 9 * Real.exp (-(rateParam : ℝ) * t) := by
  let R := (episode hr k x G hG u hx hu).supportHistory ω
  have hrate : 0 < (rateParam : ℝ) := by exact_mod_cast hr
  have he := physical_trace_convolution R 0 () hrate ht.1
  change mindTrace (R.state t) 0 () = expConv (rateParam : ℝ)
    (mindTrace (R.state 0) 0 ()) (fun s ↦ mindActivity (R.state s) 0) t at he
  rw [initial_trace hr k x G hG u hx hu] at he
  have hcont : Continuous (fun s ↦ mindActivity (R.state s) 0) :=
    (continuous_apply _).comp R.state.continuous
  have hlo := expConv_mono hrate ht.1 (le_refl (10 : ℝ)) intervalIntegrable_const
    (hcont.intervalIntegrable _ _) (fun s hs ↦ (hω.2 s ⟨hs.1,hs.2.trans ht.2⟩).1.1 0 |>.1)
  have hup := expConv_mono hrate ht.1 (le_refl (10 : ℝ))
    (hcont.intervalIntegrable _ _) intervalIntegrable_const
    (fun s hs ↦ (hω.2 s ⟨hs.1,hs.2.trans ht.2⟩).1.1 0 |>.2)
  rw [convolution_constant hrate 10 0 t] at hlo
  rw [convolution_constant hrate 10 1 t] at hup
  rw [he]
  constructor <;> linarith

def raw (s : MindState (Fin 1) 2 Unit Unit) (z q : Fin 1 → ℝ) : ℝ :=
  z 0 + (ReadWitness.slow : ℝ) * q 0 + (k : ℝ) * mindTrace s 0 () +
    mindRelation s 0 0 * mindActivity s 0

theorem input_formula (s : MindState (Fin 1) 2 Unit Unit) (z q : Fin 1 → ℝ) :
    assembledInputs (mind hr k x).drift z q s 0 = max (raw k s z q) 0 := by
  norm_num [assembledInputs, rawInput, mind, RationalMind.toInstance, data,
    Fin.sum_univ_succ, raw, EquationInstance.drift, positivePartTransform, oneContentDriftData]

theorem raw_enclosure (s : MindState (Fin 1) 2 Unit Unit)
    (hs : InCorridorBox (prepared x hx).val 1 10 (1 / 1000000) (1 / 1000000) s)
    (z q : Fin 1 → ℝ) (hz : ∀ i, (u : ℝ) ≤ z i ∧ z i ≤ (u : ℝ) + ReadWitness.slow)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    |raw k s z q - ((u : ℝ) + (k : ℝ) * mindTrace s 0 ())| ≤ 1 / 500000 := by
  have hw := hs.2.2.1 0 0
  norm_num [prepared,data,mindRelation] at hw
  have hp : |mindRelation s 0 0 * mindActivity s 0| ≤ 1 / 1000000 := by
    rw [abs_mul]
    have hxabs : |mindActivity s 0| ≤ 1 := by
      rw [abs_of_nonneg (hs.1 0).1]; exact (hs.1 0).2
    simpa [mindRelation] using mul_le_mul hw hxabs (abs_nonneg _) (by norm_num)
  have hq0 : q 0 = 0 ∨ q 0 = 1 := by simpa using hq 0
  have hz0 := hz 0
  rcases hq0 with hq0 | hq0 <;>
    rw [raw,hq0] <;> norm_num [ReadWitness.slow] at hz0 ⊢ <;>
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hp).1],by linarith [(abs_le.mp hp).2]⟩

theorem native_raw_enclosure {ω : Ω} (hω : Enclosed hr k x G hG u hx hu ω)
    (hc : DriftChecked rateParam k x u) (hx1 : x ≤ 9 / 10)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) :
    let R := (episode hr k x G hG u hx hu).supportHistory ω
    |raw k (R.state t) (R.input t) (R.pulse t) -
      ((u : ℝ) + (k : ℝ) * mindTrace (R.state t) 0 ())| ≤ 1 / 500000 := by
  apply raw_enclosure k x u hx _ (hω.2 t ht).1
  · exact (box hr k x G hG u hx hx1 hu hc).input_mem hω.1 (mem_univ _) ht
  · exact ((episode hr k x G hG u hx hu).supportHistory ω).pulse_mem t

theorem activity_error {ω : Ω} (hω : Enclosed hr k x G hG u hx hu ω)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) :
    let R := (episode hr k x G hG u hx hu).supportHistory ω
    |mindActivity (R.state t) 0 - R.targetConv 0 t| ≤ 2 / 1000000000 := by
  simpa only [div_eq_mul_inv,one_mul] using
    ((episode hr k x G hG u hx hu).supportHistory ω).activity_near_targetConv 0
      (fun s hs ↦ (hω.2 s hs).2 _ |>.le) t ht

theorem normalized_formula (z : Fin 1 → ℝ) :
    normalizedTarget 1 (1 / 10) z 0 = max (z 0 / (1 + z 0) - 1 / 10) 0 := by
  simp [normalizedTarget,pool]

theorem target_formula (ω : Ω) (t : ℝ) :
    let R := (episode hr k x G hG u hx hu).supportHistory ω
    R.target 0 t = max (max (raw k (R.state t) (R.input t) (R.pulse t)) 0 /
      (1 + max (raw k (R.state t) (R.input t) (R.pulse t)) 0) - 1 / 10) 0 := by
  let R := (episode hr k x G hG u hx hu).supportHistory ω
  have hs : R.data.activity.σ = 1 := by
    change ((1 : ℚ) : ℝ) = 1
    norm_num
  have hg : R.data.activity.g = 1 / 10 := by
    change ((1 / 10 : ℚ) : ℝ) = 1 / 10
    norm_num
  dsimp only
  rw [PhysicalGlobalData.target, hs, hg, normalized_formula]
  have hf := input_formula hr k x (R.state t) (R.input t) (R.pulse t)
  change assembledInputs R.data (R.input t) (R.pulse t) (R.state t) 0 = _ at hf
  rw [hf]

theorem target_lower {z : ℝ} {a : ℝ} (hz : 0 ≤ z)
    (h : (a + 1 / 10) * (1 + z) ≤ z) : a ≤ max (z / (1 + z) - 1 / 10) 0 := by
  apply le_trans _ (le_max_left _ _)
  have hdiv := (le_div_iff₀ (by linarith : (0 : ℝ) < 1 + z)).mpr h
  linarith

theorem target_upper {z a : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a)
    (h : z ≤ (a + 1 / 10) * (1 + z)) : max (z / (1 + z) - 1 / 10) 0 ≤ a := by
  apply max_le _ ha
  have hdiv := (div_le_iff₀ (by linarith : (0 : ℝ) < 1 + z)).mpr h
  linarith

end
end MindFormal.A654StandardsWhole.History
