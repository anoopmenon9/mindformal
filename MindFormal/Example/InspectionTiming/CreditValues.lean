import MindFormal.Example.InspectionTiming.CreditRun

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! Finite signed and magnitude credit budgets. Every prediction and
presence derivative remains in III; the integrated changes pay for noise. -/
namespace MindFormal.InspectionTiming.Credit
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def predictionRemainder (s : MindState (Fin 4) 2 Unit Unit) (b : Fin 2) : ℝ :=
  ∑ i, (mindActivity s i-2*mindTrace s i ())*mindValue s i b ()

theorem remainder_bound {success candidate : Bool} {s : MindState (Fin 4) 2 Unit Unit}
    (hs : InCorridorBox (start success candidate).val 1 1 1 1 s)
    (hv : ∀ i b, |mindValue s i b ()|≤valueBudget) (b : Fin 2) :
    |predictionRemainder s b|≤8*valueBudget := by
  have hi (i : Fin 4) : |(mindActivity s i-2*mindTrace s i ())*mindValue s i b ()|≤
      2*valueBudget := by
    have hx := hs.1 i
    have hr := hs.2.1 i ()
    have hc : |mindActivity s i-2*mindTrace s i ()|≤2 := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [abs_mul]
    exact mul_le_mul hc (hv i b) (abs_nonneg _) (by norm_num)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ ↦ hi i)).trans_eq (by norm_num; ring))

theorem value_drift_formula (u q : Fin 4 → ℝ) (s : MindState (Fin 4) 2 Unit Unit)
    (hr : ∀ i,0≤ mindTrace s i ()) (i : Fin 4) (b : Fin 2) :
    assembledDrift mind.drift u q s (.inr (.inr (.inl (i,b,())))) =
      mindTrace s i ()*(if b=0 then 1/100 else 2/100)*
        ((if b=0 then 1 else 1/4)*u 3+predictionRemainder s b) := by
  change mind.presence (mindTrace s i)*mind.η b*
    mind.response (assembledResidual mind.drift u s ()) b=_
  rw [(writers (mindTrace s i) (assembledResidual mind.drift u s ())).1,
    (writers (mindTrace s i) (assembledResidual mind.drift u s ())).2.2.1,residual u s hr]
  have hη : mind.η b=(if b=0 then 1/100 else 2/100) := by
    fin_cases b <;> norm_num [mind,data,InspectionTiming.data,RationalMind.toInstance]
  rw [hη]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω]
variable (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (success candidate : Bool) (ω : Ω)
local notation "E" => experiment B hB success candidate
local notation "G" => StateExperiment.supportHistory (experiment B hB success candidate) ω

theorem trace_credit
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
  (hnoise : ∀ t : ℝ≥0, t≤1/100 → ∀ c, |(G).driver t c|<allowance)
    {t : ℝ} (ht : t∈Icc 0 (1/100)) :
    99/100≤ mindTrace ((G).state t) (credited candidate) () ∧
      ∀ i, i≠credited candidate → mindTrace ((G).state t) i ()≤1/100 := by
  have hr := (run_box B hB success candidate ω hω hnoise t ht).2.2
  constructor
  · have h := hr (credited candidate) ()
    simp only [start_r,ite_true] at h
    linarith [(abs_le.mp h).1,ht.2]
  · intro i hi
    have h := hr i ()
    simp only [start_r,ite_eq_right hi,sub_zero] at h
    linarith [(abs_le.mp h).2,ht.2]

theorem uncredited_drift
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
  (hnoise : ∀ t : ℝ≥0, t≤1/100 → ∀ c, |(G).driver t c|<allowance)
    {t : ℝ} (ht : t∈Icc 0 (1/100))
    (i : Fin 4) (hi : i≠credited candidate) (b : Fin 2) :
    |assembledDrift (G).data ((G).input t) ((G).pulse t) ((G).state t)
      (.inr (.inr (.inl (i,b,()))))|≤12/10000 := by
  obtain ⟨hs,hv,_⟩ := run_box B hB success candidate ω hω hnoise t ht
  have hu := input_bounds B hB success candidate ω hω ht
  have hr := (trace_credit B hB success candidate ω hω hnoise ht).2 i hi
  have he := remainder_bound hs (fun i b ↦ hv i b ()) b
  have hd : |(if b=0 then (1:ℝ) else 1/4)*(G).input t 3+
      predictionRemainder ((G).state t) b|≤6 := by
    have hrew : |(if b=0 then (1:ℝ) else 1/4)*(G).input t 3|≤5 := by
      split_ifs <;> rw [abs_of_nonneg (by have := (hu.1 3).1; positivity)] <;>
        linarith [(hu.1 3).2]
    have hbudget : 8*valueBudget<1 := by norm_num [valueBudget,allowance]
    exact (abs_add_le _ _).trans (by linarith)
  have hdata : (G).data=mind.drift := rfl
  rw [hdata,value_drift_formula _ _ _ (fun i ↦ (hs.2.1 i ()).1),abs_mul,abs_mul,
    abs_of_nonneg (hs.2.1 i ()).1]
  have hη : |if b=0 then (1:ℝ)/100 else 2/100|≤2/100 := by split_ifs <;> norm_num
  calc
    _ ≤ (1/100)*(2/100)*6 :=
      mul_le_mul (mul_le_mul hr hη (abs_nonneg _) (by norm_num)) hd
        (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num

theorem uncredited_value
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
  (hnoise : ∀ t : ℝ≥0, t≤1/100 → ∀ c, |(G).driver t c|<allowance)
    (i : Fin 4) (hi : i≠credited candidate) (b : Fin 2) :
    |mindValue ((G).state (1/100)) i b ()|≤1/80000 := by
  have hc := (G).coord_bound (.inr (.inr (.inl (i,b,())))) rfl
    (t := 1/100) (K := 12/10000) (by norm_num)
    (fun t ht ↦ uncredited_drift B hB success candidate ω hω hnoise
      ⟨ht.1.le,ht.2.le⟩ i hi b)
  have hstart : (G).state 0=(start success candidate).val := physicalGlobal_state_zero G
  rw [hstart] at hc
  change |mindValue ((G).state (1/100)) i b ()-0|≤_ at hc
  have hn := hnoise ((1/100:ℝ).toNNReal) (Real.toNNReal_le_iff_le_coe.mpr (by norm_num)) (.inr
    (.inr (.inl (i,b,()))))
  simp only [sub_zero] at hc
  norm_num [allowance] at hn
  linarith

theorem credited_drift
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
  (hnoise : ∀ t : ℝ≥0, t≤1/100 → ∀ c, |(G).driver t c|<allowance)
    {t : ℝ} (ht : t∈Icc 0 (1/100)) :
    19/2000≤assembledDrift (G).data ((G).input t) ((G).pulse t) ((G).state t)
      (.inr (.inr (.inl (credited candidate,0,())))) ∧
    3/1000≤assembledDrift (G).data ((G).input t) ((G).pulse t) ((G).state t)
      (.inr (.inr (.inl (credited candidate,0,()))))-
      assembledDrift (G).data ((G).input t) ((G).pulse t) ((G).state t)
        (.inr (.inr (.inl (credited candidate,1,())))) := by
  obtain ⟨hs,hv,_⟩ := run_box B hB success candidate ω hω hnoise t ht
  have hu := input_bounds B hB success candidate ω hω ht
  have hr := (trace_credit B hB success candidate ω hω hnoise ht).1
  have h0 := remainder_bound hs (fun i b ↦ hv i b ()) 0
  have h1 := remainder_bound hs (fun i b ↦ hv i b ()) 1
  have hr0 := (hs.2.1 (credited candidate) ()).1
  have hδ0 : 96/100≤(G).input t 3+predictionRemainder ((G).state t) 0 := by
    norm_num [valueBudget,allowance] at h0
    linarith [(abs_le.mp h0).1,hu.2]
  have hδ : 39/100≤((G).input t 3+predictionRemainder ((G).state t) 0)-
      2*((1/4)*(G).input t 3+predictionRemainder ((G).state t) 1) := by
    norm_num [valueBudget,allowance] at h0 h1
    linarith [(abs_le.mp h0).1,(abs_le.mp h1).2,hu.2]
  have hdata : (G).data=mind.drift := rfl
  rw [hdata]
  simp only [value_drift_formula _ _ _ (fun i ↦ (hs.2.1 i ()).1),ite_true,
    show (1:Fin 2)≠0 by decide,ite_false,one_mul]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hδ0 hr0]
  · nlinarith [mul_le_mul_of_nonneg_left hδ hr0]

theorem credited_value
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
  (hnoise : ∀ t : ℝ≥0, t≤1/100 → ∀ c, |(G).driver t c|<allowance)
    :
    9/100000≤ mindValue ((G).state (1/100)) (credited candidate) 0 () ∧
      1/100000 < mindValue ((G).state (1/100)) (credited candidate) 0 ()-
        mindValue ((G).state (1/100)) (credited candidate) 1 () := by
  let c0 : Coord := .inr (.inr (.inl (credited candidate,0,())))
  let c1 : Coord := .inr (.inr (.inl (credited candidate,1,())))
  let f0 := fun t ↦ assembledDrift (G).data ((G).input t) ((G).pulse t) ((G).state t) c0
  let f1 := fun t ↦ assembledDrift (G).data ((G).input t) ((G).pulse t) ((G).state t) c1
  have hi0 : IntervalIntegrable f0 volume 0 (1/100) :=
    physicalGlobal_drift_coordinate_integrable G c0 le_rfl (by norm_num)
  have hi1 : IntervalIntegrable f1 volume 0 (1/100) :=
    physicalGlobal_drift_coordinate_integrable G c1 le_rfl (by norm_num)
  have hb0 : (19/2000)*(1/100)≤∫ t in (0:ℝ)..(1/100), f0 t := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1/100)
      (intervalIntegrable_const (c := (19/2000:ℝ))) hi0
      (fun t ht ↦ (credited_drift B hB success candidate ω hω hnoise ht).1)
    convert h using 1
    norm_num
  have hb : (3/1000)*(1/100)≤(∫ t in (0:ℝ)..(1/100), f0 t)-
      (∫ t in (0:ℝ)..(1/100), f1 t) := by
    rw [←intervalIntegral.integral_sub hi0 hi1]
    have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1/100)
      (intervalIntegrable_const (c := (3/1000:ℝ))) (hi0.sub hi1)
      (fun t ht ↦ (credited_drift B hB success candidate ω hω hnoise ht).2)
    convert h using 1
    norm_num
  have he0 := physicalGlobal_coordinate_equation G (1/100) (by norm_num) c0
  have he1 := physicalGlobal_coordinate_equation G (1/100) (by norm_num) c1
  have hstart : (G).state 0=(start success candidate).val := physicalGlobal_state_zero G
  rw [hstart] at he0 he1
  change mindValue ((G).state (1/100)) (credited candidate) 0 ()=
    0+(∫ t in (0:ℝ)..(1/100), f0 t)+(G).driver ((1/100:ℝ).toNNReal) c0+0 at he0
  change mindValue ((G).state (1/100)) (credited candidate) 1 ()=
    0+(∫ t in (0:ℝ)..(1/100), f1 t)+(G).driver ((1/100:ℝ).toNNReal) c1+0 at he1
  have hn0 := hnoise ((1/100:ℝ).toNNReal) (Real.toNNReal_le_iff_le_coe.mpr (by norm_num)) c0
  have hn1 := hnoise ((1/100:ℝ).toNNReal) (Real.toNNReal_le_iff_le_coe.mpr (by norm_num)) c1
  norm_num [allowance] at hn0 hn1
  constructor <;> linarith [(abs_lt.mp hn0).1,(abs_lt.mp hn1).2]

def magnitudeSum (s : MindState (Fin 4) 2 Unit Unit) (i : Fin 4) : ℝ :=
  Saturation.magnitude (mindValue s i 0 ())+Saturation.magnitude (mindValue s i 1 ())

theorem magnitude_credit
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
  (hnoise : ∀ t : ℝ≥0, t≤1/100 → ∀ c, |(G).driver t c|<allowance)
    :
    8/100000≤ magnitudeSum ((G).state (1/100)) (credited candidate) ∧
      ∀ i, i≠credited candidate → magnitudeSum ((G).state (1/100)) i≤1/40000 := by
  have hv := (run_box B hB success candidate ω hω hnoise (1/100) (by norm_num)).2.1
  have hc := (credited_value B hB success candidate ω hω hnoise).1
  have mag_le (x : ℝ) : Saturation.magnitude x≤|x| := by
    dsimp [Saturation.magnitude,Saturation.ratio]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg |x|]
  constructor
  · have hu := hv (credited candidate) 0 ()
    have hm : 8/100000≤Saturation.magnitude (mindValue ((G).state (1/100))
        (credited candidate) 0 ()) := by
      dsimp [Saturation.magnitude,Saturation.ratio]
      apply (le_div_iff₀ (by positivity)).mpr
      rw [abs_of_nonneg (by linarith [hc])]
      norm_num [valueBudget,allowance] at hu
      linarith [(abs_le.mp hu).2]
    have hn := (Saturation.ratio_bounds (abs_nonneg (mindValue ((G).state (1/100)) (credited
      candidate) 1 ()))).1
    change 0≤Saturation.magnitude (mindValue ((G).state (1/100)) (credited candidate) 1 ()) at hn
    dsimp [magnitudeSum]
    linarith
  · intro i hi
    have h0 := uncredited_value B hB success candidate ω hω hnoise i hi 0
    have h1 := uncredited_value B hB success candidate ω hω hnoise i hi 1
    dsimp [magnitudeSum]
    linarith [mag_le (mindValue ((G).state (1/100)) i 0 ()),
      mag_le (mindValue ((G).state (1/100)) i 1 ())]

end
end MindFormal.InspectionTiming.Credit
