import MindFormal.Example.InspectionTiming.Coefficients
import MindFormal.Example.InspectionTiming.Noise
import MindFormal.Example.InspectionTiming.Records
import MindFormal.Example.InspectionTiming.Reference
import MindFormal.Chapters.Ch03.LargestFirst

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! SF1.18 on the original own run up to the first native act. Every native
focus mode is included, and the input is derived from that run's own history. -/
namespace MindFormal.InspectionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

def EW : ℝ := 8*epsilon*2+allowance
def EV : ℝ := 34*epsilon*2+allowance
def Q : ℝ := 4*(5*epsilon+4*EW)
def EX : ℝ := 2*allowance+Q
def EO : ℝ := EX+2*EV

theorem error_values : EW = 116/100000000 ∧ EV = 168/100000000 ∧
    Q = 1876/100000000 ∧ EX = 2076/100000000 ∧ EO = 2412/100000000 := by
  norm_num [EW,EV,Q,EX,EO,epsilon,allowance]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (sequential : Bool) (ω : Ω)
local notation "E" => experiment B hB sequential
local notation "G" => StateExperiment.supportHistory (experiment B hB sequential) ω

theorem prefix_input (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : t ∈ Icc 0 (firstActTime G 2)) :
    (G).input t = presentation sequential t :=
  input_before_first B hB sequential ω hω 2 t
    ⟨ht.1,ht.2.trans (firstActTime_mem G 2).2⟩
    (firstActTime_before G 2 ht 0)

theorem prefix_box (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t : ℝ≥0, t ≤ 2 → ∀ c, |(G).driver t c| < allowance) :
    ∀ t ∈ Icc 0 (firstActTime G 2),
      InCorridorBox start.val 1 1 1 1 ((G).state t) ∧
      (∀ i j, |mindRelation ((G).state t) i j| ≤ EW) ∧
      (∀ i b τ, |mindValue ((G).state t) i b τ-mindValue start.val i b τ| ≤ EV) := by
  have hstart : (G).state 0 = start.val := physicalGlobal_state_zero G
  have hdata : (G).data = mind.drift := rfl
  let U : Set (Fin 4 → ℝ) := {u | (∀ i,0≤u i ∧ u i≤4/3) ∧ u 3=1}
  have hinput (t : ℝ) (ht : t ∈ Icc 0 (firstActTime G 2)) : (G).input t ∈ U := by
    rw [prefix_input B hB sequential ω hω ht]
    exact ⟨presentation_bounds sequential t, by simp [presentation]⟩
  have hξ (t : ℝ) (ht : t ∈ Icc 0 (firstActTime G 2)) (c : Coord) :
      |(G).driver t.toNNReal c| ≤ allowance :=
    (hnoise t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr
      (ht.2.trans (firstActTime_mem G 2).2)) c).le
  have hb := (G).box_closure (H := 2) (t1 := firstActTime G 2) (Ureg := U)
    (X := 1) (Xr := 1) (ρW := 1) (ρv := 1) (KW := 8*epsilon) (Kv := 34*epsilon)
    (ϖx := allowance) (ϖW := allowance) (ϖv := allowance) (lam := 1)
    (firstActTime_mem G 2).2 le_rfl
    (by rw [hstart]; intro i l; simp)
    (by rw [hdata]; intro l; norm_num [mind,data,RationalMind.toInstance,EquationInstance.drift])
    (by norm_num [epsilon]) (by norm_num [epsilon]) hinput
    (by
      rw [hstart,hdata]
      intro s hs u q _ hu hq i j
      exact relation_drift_bound hs u q hu.1 hq i j)
    (by
      rw [hstart,hdata]
      intro s hs u q _ hu _ i b τ
      exact value_drift_bound hs u q ⟨(hu.1 3).1,by rw [hu.2]⟩ i b τ)
    (fun t ht i ↦ hξ t ht _) (fun t ht i j ↦ hξ t ht _)
    (fun t ht i b τ ↦ hξ t ht _)
    (by norm_num [epsilon,allowance]) (by norm_num [epsilon,allowance])
    (by rw [hstart,hdata]; intro i; norm_num [mind,data,RationalMind.toInstance,
      EquationInstance.drift,allowance])
  intro t ht
  have hbt := hb t ht
  rw [hstart] at hbt
  refine ⟨hbt.1,fun i j ↦ ?_,fun i b τ ↦ ?_⟩
  · have hw := hbt.2.2.1 i j
    simp only [start_W,sub_zero] at hw
    have ht2 := ht.2.trans (firstActTime_mem G 2).2
    norm_num only [NNReal.coe_ofNat] at ht2
    dsimp [EW]
    have := epsilon_pos
    nlinarith
  · have hv := hbt.2.2.2.1 i b τ
    have ht2 := ht.2.trans (firstActTime_mem G 2).2
    norm_num only [NNReal.coe_ofNat] at ht2
    dsimp [EV]
    have := epsilon_pos
    nlinarith

theorem prefix_target (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t : ℝ≥0, t ≤ 2 → ∀ c, |(G).driver t c| < allowance)
    {t : ℝ} (ht : t ∈ Icc 0 (firstActTime G 2)) (i : Fin 4) :
    |(G).target i t-referenceTarget sequential t i| ≤ Q := by
  obtain ⟨hb,hw,_⟩ := prefix_box B hB sequential ω hω hnoise t ht
  have hd := target_error hb (presentation sequential t) ((G).pulse t)
    (presentation_bounds sequential t) ((G).pulse_mem t)
    (by norm_num [EW,epsilon,allowance]) hw i
  rw [reference_target_from_pool sequential ⟨ht.1,ht.2.trans (firstActTime_mem G 2).2⟩] at hd
  have hdata : (G).data = mind.drift := rfl
  simp only [PhysicalGlobalData.target,hdata,mind_sigma,mind_g]
  rw [prefix_input B hB sequential ω hω ht]
  exact hd

theorem prefix_activity (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t : ℝ≥0, t ≤ 2 → ∀ c, |(G).driver t c| < allowance)
    {t : ℝ} (ht : t ∈ Icc 0 (firstActTime G 2)) (i : Fin 4) :
    |mindActivity ((G).state t) i-reference sequential t i| ≤ EX := by
  have hstart : (G).state 0 = start.val := physicalGlobal_state_zero G
  have hn := (G).activity_near_targetConv i
    (t1 := firstActTime G 2) (ϖ := allowance)
    (fun s hs ↦ (hnoise s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr
      (hs.2.trans (firstActTime_mem G 2).2)) _).le) t ht
  have hc := expConv_sub_le (ν := 1) (x₀ := 0) (xb₀ := 0) (d₀ := 0)
    (by norm_num) ht.1 ((G).target_integrable i ht.1)
    (reference_integrable sequential i 0 t) (by norm_num)
  have hbound : (∫ s in (0:ℝ)..t, Real.exp (-(t-s))*
      |(G).target i s-referenceTarget sequential s i|) ≤
      (∫ s in (0:ℝ)..t, Real.exp (-(t-s))*Q) := by
    apply intervalIntegral.integral_mono_on ht.1
    · exact ((((G).target_integrable i ht.1).sub
        (reference_integrable sequential i 0 t)).abs).continuousOn_mul (by fun_prop)
    · exact (by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (-(t-s))*Q)).intervalIntegrable _ _
    · intro s hs
      exact mul_le_mul_of_nonneg_left
        (prefix_target B hB sequential ω hω hnoise ⟨hs.1,hs.2.trans ht.2⟩ i)
        (Real.exp_pos _).le
  rw [intervalIntegral.integral_mul_const] at hbound
  have hk := expKernel_integral (ν := 1) (by norm_num) t
  simp only [one_mul,neg_mul] at hk hc
  rw [hk] at hbound
  have hQ : 0 ≤ Q := by norm_num [Q,EW,epsilon,allowance]
  have hcomp : |(G).targetConv i t-reference sequential t i| ≤ Q := by
    dsimp [PhysicalGlobalData.targetConv]
    rw [hstart,start_x]
    have hdata : (G).data = mind.drift := rfl
    rw [hdata,mind_nu]
    have he := Real.exp_pos (-t)
    change |expConv 1 0 ((G).target i) t-reference sequential t i| ≤ _ at hc
    simp only [zero_add] at hc
    nlinarith [mul_nonneg he.le hQ]
  calc
    _ ≤ |mindActivity ((G).state t) i-(G).targetConv i t|+
        |(G).targetConv i t-reference sequential t i| := abs_sub_le _ _ _
    _ ≤ EX := add_le_add hn hcomp

theorem prefix_score (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hnoise : ∀ t : ℝ≥0, t ≤ 2 → ∀ c, |(G).driver t c| < allowance)
    {t : ℝ} (ht : t ∈ Icc 0 (firstActTime G 2)) (i : Fin 4) :
    |(G).reads.output (physicalReadState i ((G).realPath t))-
      (reference sequential t i+(utility i:ℝ))| ≤ EO := by
  have hx := prefix_activity B hB sequential ω hω hnoise ht i
  have hv := (prefix_box B hB sequential ω hω hnoise t ht).2.2
  have h0 := hv i 0 ()
  have h1 := hv i 1 ()
  simp only [start_v,ite_true] at h0
  norm_num only [start_v,show (1:Fin 2)≠0 by decide,ite_false,sub_zero] at h1
  have hreads : (G).reads = mind.reads := rfl
  rw [hreads,(reads (physicalReadState i ((G).realPath t))).2]
  change |(mindActivity ((G).state t) i+mindValue ((G).state t) i 0 ()-
      mindValue ((G).state t) i 1 ())-(reference sequential t i+(utility i:ℝ))| ≤ EO
  have ha := abs_add_le (mindActivity ((G).state t) i-reference sequential t i)
    (mindValue ((G).state t) i 0 ()-(utility i:ℝ))
  calc
    _ = |((mindActivity ((G).state t) i-reference sequential t i)+
        (mindValue ((G).state t) i 0 ()-(utility i:ℝ)))-mindValue ((G).state t) i 1 ()| := by
      congr 1; ring
    _ ≤ |mindActivity ((G).state t) i-reference sequential t i|+
        |mindValue ((G).state t) i 0 ()-(utility i:ℝ)|+|mindValue ((G).state t) i 1 ()| :=
      (abs_sub _ _).trans (add_le_add ha le_rfl)
    _ ≤ EO := by dsimp [EO]; linarith

end
end MindFormal.InspectionTiming
