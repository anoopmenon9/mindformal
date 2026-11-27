import MindFormal.Example.ExaminationEndings.ReferenceMargins
import MindFormal.Chapters.Ch04.ExaminationEndings.LastRelease
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Actual IV releases and last expiries for the particular smooth pair.
The reference is used only through its paid full-equation allowance.
Terminality is established after constructing each complete native prefix. -/
namespace MindFormal.ExaminationEndings.EndingCandidate
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (P : EquationGround Ω Unit) (hP : CompletedEquationGround P)
  (early : Bool) (ω : Ω)

theorem guard_formula (s : PhysicalState 1 2 Unit Unit) :
    mind.reads.guards true s 0 = min (mindActivity s.val 0)
      (mindActivity s.val 0+mindValue s.val 0 0 ()-193/100) := by
  norm_num [PhysicalNativeReads.guards, physicalReadState, mind, endingMind,
    endingData, RationalMind.toInstance, RationalMind.readMap,
    linearRead_apply, mindActivity, mindValue, Fin.sum_univ_two]

theorem pause_one : ((experiment P hP early).supportHistory ω).pause true = 1 := by
  change ((endingData rate rate).pause true : ℝ) = 1
  norm_num [endingData]

theorem initial_guard :
    0 ≤ ((experiment P hP early).supportHistory ω).reads.guards true
      (((experiment P hP early).supportHistory ω).realPath 0) 0 := by
  change 0 ≤ mind.reads.guards true _ 0
  have hs := physicalGlobal_state_zero ((experiment P hP early).supportHistory ω)
  have he : ((experiment P hP early).supportHistory ω).realPath 0 = endingStart :=
    Subtype.ext hs
  rw [he]
  exact endingMind_initial_attention rate_pos rate_pos small small noise

/-- Once the value falls below 0.925, its complete drift is negative
above that level. The own innovation pays twice its entire path allowance. -/
theorem tail_guard_negative
    (hω : (experiment P hP early).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ∈ Icc (0:ℝ) 3,
      InCorridorBox endingStart.val (10001/10000) (10001/10000) 1 20
        (((experiment P hP early).supportHistory ω).state t) ∧
      ∀ c, |((experiment P hP early).supportHistory ω).driver t.toNNReal c| < small)
    {cut : ℝ} (hcut : cut ∈ Icc (0:ℝ) 3)
    (hvcut : mindValue (((experiment P hP early).supportHistory ω).state cut) 0 0 () ≤ 37/40) :
    ∀ t ∈ Icc cut 3, ∀ j,
      ((experiment P hP early).supportHistory ω).reads.guards true
        (((experiment P hP early).supportHistory ω).realPath t) j < 0 := by
  let G := (experiment P hP early).supportHistory ω
  let c : CoordinateIndex (Fin 1) 2 Unit Unit := .inr (.inr (.inl (0,0,())))
  let v := fun s ↦ mindValue (G.state s) 0 0 ()
  let D := fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) c
  let ξ := fun s : ℝ ↦ G.driver s.toNNReal c
  intro t ht j
  have ht3 : t ∈ Icc (0:ℝ) 3 := ⟨hcut.1.trans ht.1,ht.2⟩
  have hv : Continuous v := (continuous_apply _).comp G.state.continuous
  have he := barrier_upper ht.1 (fun s ↦ v s-37/40) D (fun _ ↦ 0) ξ
    (hv.sub continuous_const).continuousOn
    (physicalGlobal_drift_coordinate_integrable G c hcut.1 ht.1)
    intervalIntegrable_const (fun _ _ ↦ le_rfl)
    (fun s hs ↦ ((hb s ⟨hcut.1.trans hs.1,hs.2.trans ht.2⟩).2 c).le)
    (fun a ha ↦ by
      have hi := physicalGlobal_increment G c rfl (hcut.1.trans ha.1) ha.2
      change v t-v a = _ at hi
      simpa only [sub_sub_sub_cancel_right] using hi)
    (fun s hs hw ↦ by
      have hs3 : s ∈ Icc (0:ℝ) 3 := ⟨hcut.1.trans hs.1,hs.2.trans ht.2⟩
      have hu := (box P hP early).input_mem hω (mem_univ ω) hs3
      have hd := value_drift_error (hb s hs3).1
        (trace_near_one P hP early ω hb hs3) (G.input s) (G.pulse s) hu
      change |D s-(1/10:ℝ)*(G.input s 0-v s)| ≤ _ at hd
      have hd' := (abs_le.mp hd).2
      have huupper : G.input s 0 ≤ 1/2+small := hu.2
      norm_num [small] at huupper
      change v s-37/40 > 0 at hw
      linarith)
    (by linarith)
  simp only [intervalIntegral.integral_zero] at he
  have hx := activity_near_one P hP early ω hb ht3
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  change mind.reads.guards true (G.realPath t) 0 < 0
  rw [guard_formula]
  apply lt_of_le_of_lt (min_le_right _ _)
  change mindActivity (G.state t) 0+v t-193/100 < 0
  norm_num [small] at he
  linarith [(abs_le.mp hx).2]

theorem actual_expiries
    (hω : (experiment P hP early).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ∈ Icc (0:ℝ) 3,
      InCorridorBox endingStart.val (10001/10000) (10001/10000) 1 20
        (((experiment P hP early).supportHistory ω).state t) ∧
      ∀ c, |((experiment P hP early).supportHistory ω).driver t.toNNReal c| < small) :
    LastPulseExpiry ((experiment P hP early).supportHistory ω) 3 0
      (if early then 2 else 1) := by
  have unique (j : Fin 1) (hj : j ≠ 0) : False := hj (Subsingleton.elim _ _)
  cases early
  · let G := (experiment P hP false).supportHistory ω
    have hp : G.pause true=1 := pause_one P hP false ω
    have hm0 := initial_guard P hP false ω
    have hr (k : ℝ) (hk : k ∈ Icc (0:ℝ) 3) :=
      value_near_reference P hP false ω hω hb hk
    have hvcut : mindValue (G.state 1) 0 0 () ≤ 37/40 := by
      have hi := hr 1 (by norm_num)
      have hh := reference_late_one
      change |mindValue (G.state 1) 0 0 ()-referenceValue false 1| ≤ _ at hi
      linarith [(abs_le.mp hi).2]
    have htail := tail_guard_negative P hP false ω hω hb (by norm_num) hvcut
    have he := last_expiry_of_release_margins G 3 0 1 (by norm_num)
      (by rw [hp]; norm_num)
      (fun k hk ↦ by
        have hk0 : k = 0 := by omega
        subst k
        simp only [Nat.cast_zero,zero_mul]
        exact ⟨hm0,fun j hj ↦ False.elim (unique j hj)⟩)
      (by simpa [hp,G] using htail)
    simpa [hp,G] using he
  · let G := (experiment P hP true).supportHistory ω
    have hp : G.pause true=1 := pause_one P hP true ω
    have hm0 := initial_guard P hP true ω
    have hr (k : ℝ) (hk : k ∈ Icc (0:ℝ) 3) :=
      value_near_reference P hP true ω hω hb hk
    have hm1 : 0 ≤ G.reads.guards true (G.realPath 1) 0 := by
      have hi := hr 1 (by norm_num)
      have hh := reference_early_one
      have hx := activity_near_one P hP true ω hb (by norm_num : (1:ℝ)∈Icc 0 3)
      change |mindValue (G.state 1) 0 0 ()-referenceValue true 1| ≤ _ at hi
      change 0 ≤ mind.reads.guards true _ 0
      rw [guard_formula]
      apply le_min ((G.realPath 1).property.1 0)
      change 0 ≤ mindActivity (G.state 1) 0+mindValue (G.state 1) 0 0 ()-193/100
      linarith [(abs_le.mp hi).1,(abs_le.mp hx).1]
    have hvcut : mindValue (G.state 2) 0 0 () ≤ 37/40 := by
      have hi := hr 2 (by norm_num)
      have hh := reference_early_two
      change |mindValue (G.state 2) 0 0 ()-referenceValue true 2| ≤ _ at hi
      linarith [(abs_le.mp hi).2]
    have htail := tail_guard_negative P hP true ω hω hb (by norm_num) hvcut
    have he := last_expiry_of_release_margins G 3 0 2 (by norm_num)
      (by rw [hp]; norm_num)
      (fun k hk ↦ by
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · simp only [Nat.cast_zero,zero_mul]
          exact ⟨hm0,fun j hj ↦ False.elim (unique j hj)⟩
        · simp only [Nat.cast_one, hp, one_mul]
          exact ⟨hm1,fun j hj ↦ False.elim (unique j hj)⟩)
      (by simpa [hp,G] using htail)
    simpa [hp,G] using he

end
end MindFormal.ExaminationEndings.EndingCandidate
