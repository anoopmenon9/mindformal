import MindFormal.Example.A640ImaginedGoal.Bounds
import MindFormal.Example.A640ImaginedGoal.Jets
set_option linter.style.header false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set
open scoped BigOperators

theorem support_continuous (access : Bool) (strength : ℝ) (u q : Fin 3 → ℝ) (i : Fin 3) :
    Continuous (fun s ↦ support access strength u q s i) := by
  have hv : Continuous (fun s : State ↦ salience (mindValue s i)) :=
    salience_smooth.continuous.comp (by unfold mindValue; fun_prop)
  unfold support prediction drive
  simp only [mindActivity, mindTrace, mindRelation]
  cases access
  · simp only [Bool.false_eq_true, ite_false]
    fun_prop
  · simp only [ite_true]
    fun_prop

theorem target_continuous (access : Bool) (strength : ℝ) (u q : Fin 3 → ℝ) (i : Fin 3) :
    Continuous (fun s ↦ target access strength u q s i) := by
  have hc := support_continuous access strength u q
  have hp (s : State) : pool 1 (support access strength u q s) ≠ 0 :=
    (pool_pos 1 _ (by norm_num) (fun _ ↦ le_max_right _ _)).ne'
  unfold target normalizedTarget
  exact ((hc i).div (continuous_const.add (continuous_finsetSum _ (fun j _ ↦ hc j)))
    hp).sub continuous_const |>.max continuous_const

theorem residual_continuous (u : Fin 3 → ℝ) (b : Fin 2) :
    Continuous (fun s ↦ residual u s b) := by
  unfold residual mindActivity mindTrace mindValue
  fun_prop

theorem gain_continuous (u : Fin 3 → ℝ) : Continuous (gainAt u) := by
  have hc := (residual_continuous u 0).abs.add (residual_continuous u 1).abs
  unfold gainAt Saturation.ratio
  exact continuous_const.add (hc.div (continuous_const.add hc)
    (fun s ↦ ne_of_gt (by positivity)))

theorem field_continuous (access : Bool) (strength : ℝ) (u q : Fin 3 → ℝ) :
    Continuous (field access strength u q) := by
  apply continuous_pi
  intro c
  rcases c with ⟨i, j⟩ | (i | (⟨i, b, t⟩ | ⟨i, l⟩))
  · have hv : Continuous (fun s : State ↦ salience (mindValue s i)) :=
      salience_smooth.continuous.comp (by unfold mindValue; fun_prop)
    have hg := gain_continuous u
    unfold field drive prediction mindActivity mindTrace mindRelation
    fun_prop
  · exact (target_continuous access strength u q i).sub (by unfold mindActivity; fun_prop)
  · exact ((by unfold mindTrace; fun_prop : Continuous (fun s : State ↦ mindTrace s i ())).mul
      continuous_const).mul (residual_continuous u b)
  · unfold field mindActivity mindTrace
    fun_prop

theorem complete_field_bound (access : Bool) {strength : ℝ}
    (hs0 : 0 ≤ strength) (hs3 : strength ≤ 3) {u q : Fin 3 → ℝ}
    (hu : u ∈ inputBox) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    {s : State} (hs : s ∈ box) (c : Coord) : |field access strength u q s c| ≤ 200 := by
  rcases c with ⟨i, j⟩ | (i | (⟨i, b, t⟩ | ⟨i, l⟩))
  · exact (field_relation_bound access hs0 hs3 hu hq hs i j).trans (by norm_num)
  · have ht := normalizedTarget_bounds 1 (1 / 10) (support access strength u q s) i
      (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ le_max_right _ _)
    change |target access strength u q s i - mindActivity s i| ≤ 200
    change 0 ≤ target access strength u q s i ∧
      target access strength u q s i < 1 - 1 / 10 at ht
    rw [abs_le]
    constructor <;> linarith [(hs.1 i).1, (hs.1 i).2]
  · cases t
    exact (field_value_bound access strength hu q hs i b).trans (by norm_num)
  · cases l
    change |mindActivity s i - mindTrace s i ()| ≤ 200
    rw [abs_le]
    constructor <;> linarith [(hs.1 i).1, (hs.1 i).2,
      (hs.2.1 i ()).1, (hs.2.1 i ()).2]

def attentionScore (access : Bool) (s : State) (i : Fin 3) : ℝ :=
  mindActivity s i + (if access then 2 else 1 / 10) *
    (Real.tanh (mindValue s i 0 ()) - Real.tanh (mindValue s i 1 ()))

theorem attentionScore_continuous (access : Bool) (i : Fin 3) :
    Continuous (fun s ↦ attentionScore access s i) := by
  unfold attentionScore mindActivity mindValue
  exact (continuous_apply _).add (continuous_const.mul
    ((Saturation.tanh_lipschitz.continuous.comp (continuous_apply _)).sub
      (Saturation.tanh_lipschitz.continuous.comp (continuous_apply _))))

theorem outputSlope_continuous (strength : ℝ) : Continuous (outputSlope strength) := by
  have hf := field_continuous false strength (before false) (onlyPulse 0)
  exact (show Continuous (fun s : State ↦ outputScore s 1) by
    unfold outputScore mindActivity mindValue; fun_prop).comp hf

end
end MindFormal.A640ImaginedGoal
