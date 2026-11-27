import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.RunEvent
import MindFormal.Run.RetellingSeparation.TracePlateau
set_option linter.style.header false

/-! S6–S8. No focus or answer hypothesis enters these bounds. The small
rate gives strict plateau clearance on the actual moving D4 traces. -/
namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

theorem initialActivity_le (i : Contents) : initialActivity i ≤ 3/4 := by
  unfold initialActivity
  split_ifs <;> norm_num

theorem initialTrace_le (i : Contents) : initialTrace i ≤ 3 := by
  unfold initialTrace
  split_ifs <;> norm_num

variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)

local notation "ℛ" => StateExperiment.supportHistory
  (experiment s hs G hG use sourceQuery high preparation) ω

theorem activity_cap
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance) :
    ∀ t ∈ Icc (0:ℝ) horizon, ∀ i,
      0 ≤ (ℛ).x t i ∧ (ℛ).x t i < 101/100 := by
  intro t ht i
  have hξ (u : ℝ) (hu : u ∈ Icc (0:ℝ) horizon) :
      |(ℛ).driver u.toNNReal (.inr (.inl i))| ≤ innovationAllowance :=
    hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hu.2) _
  have he := (ℛ).activity_near_targetConv i hξ t ht
  change |(ℛ).x t i-(ℛ).targetConv i t| ≤ 2*innovationAllowance at he
  have hm := (ℛ).targetConv_le i ht.1
  rw [experiment_initial] at hm
  have hinit := initialActivity_le i
  have hg : (ℛ).data.activity.g = (1/1000:ℝ) := by
    change ((1/1000:ℚ):ℝ) = (1/1000:ℝ)
    norm_num
  rw [hg] at hm
  change (ℛ).targetConv i t ≤ max (initialActivity i) (1-(1/1000:ℝ)) at hm
  have hmax : max (initialActivity i) (1-(1/1000:ℝ)) ≤ 999/1000 :=
    max_le (by linarith) (by norm_num)
  refine ⟨((ℛ).realPath t).property.1 i,?_⟩
  have hnoise : 2*innovationAllowance < (1/100:ℝ) := by
    norm_num [innovationAllowance,epsilon]
  linarith [(abs_le.mp he).2]

theorem trace_close
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance) :
    ∀ t ∈ Icc (0:ℝ) horizon, ∀ i,
      |(ℛ).r t i ()-initialTrace i| ≤ epsilon*3*301 := by
  intro t ht i
  have hx := activity_cap s hs G hG use sourceQuery high ω hb
  have hr0 : ∀ j l, (ℛ).r 0 j l ≤ 3 := by
    intro j l
    rw [show (ℛ).r 0 j l = initialTrace j from by
      change mindTrace ((ℛ).state 0) j l = _
      rw [experiment_initial]
      rfl]
    exact initialTrace_le j
  have hd := trace_displacement (ℛ) ht.1 (X := 101/100) (R := 3) (L := epsilon)
    (by norm_num) epsilon_pos.le hr0
    (fun u hu j ↦ (hx u ⟨hu.1,hu.2.trans ht.2⟩ j).2.le)
    (fun _ ↦ by
      change ((1/10^20:ℚ):ℝ) ≤ epsilon
      norm_num [epsilon]) i ()
  have hr : (ℛ).r 0 i () = initialTrace i := by
    change mindTrace ((ℛ).state 0) i () = _
    rw [experiment_initial]
    rfl
  rw [hr] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left ht.2
    (mul_nonneg epsilon_pos.le (by norm_num)))

def preparedPresence (i : Contents) : ℝ :=
  if i=cue then 1 else if i=original ∨ i=replacement then epsilon else 0

theorem trace_plateaus
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance) :
    ∀ t ∈ Icc (0:ℝ) horizon, ∀ i, (ℛ).p t i = preparedPresence i := by
  intro t ht i
  have hc := abs_le.mp (trace_close s hs G hG use sourceQuery high ω hb t ht i)
  have hsmall : epsilon*3*301 < 1/4 := by norm_num [epsilon]
  change presence ((ℛ).r t i) = preparedPresence i
  by_cases hi : i=cue
  · have hr0 : initialTrace i = 3 := by simp [initialTrace,hi]
    rw [hr0] at hc
    rw [preparedPresence,ite_eq_left hi]
    apply presence_one_plateau
    linarith [hc.1]
  · by_cases hj : i=original ∨ i=replacement
    · have hr0 : initialTrace i = 1 := by simp [initialTrace,hi,hj]
      rw [hr0] at hc
      rw [preparedPresence,ite_eq_right hi,ite_eq_left hj]
      apply presence_middle_plateau
      constructor <;> linarith [hc.1,hc.2]
    · have hr0 : initialTrace i = 0 := by simp [initialTrace,hi,hj]
      rw [hr0] at hc
      rw [preparedPresence,ite_eq_right hi,ite_eq_right hj]
      apply presence_zero_plateau
      linarith [hc.2]

end
end MindFormal.RetellingSeparation.Symmetric
