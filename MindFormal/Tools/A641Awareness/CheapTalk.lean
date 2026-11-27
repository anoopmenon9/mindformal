import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory Set

def talkCut (N : ℕ) (bias : ℝ) (j : ℕ) : ℝ :=
  (j:ℝ)/N+2*bias*j*((j:ℝ)-N)
def talkWidth (N : ℕ) (bias : ℝ) (j : ℕ) : ℝ :=
  (1:ℝ)/N+2*bias*(2*j+1-N)
def talkAction (N : ℕ) (bias : ℝ) (j : ℕ) : ℝ :=
  (talkCut N bias j+talkCut N bias (j+1))/2

theorem talk_endpoints {N : ℕ} (hN : 0 < N) (bias : ℝ) :
    talkCut N bias 0=0 ∧ talkCut N bias N=1 := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  simp [talkCut,hn]

theorem talk_width (N : ℕ) (bias : ℝ) (j : ℕ) :
    talkCut N bias (j+1)-talkCut N bias j=talkWidth N bias j := by
  simp only [talkCut,talkWidth,Nat.cast_add,Nat.cast_one]
  ring

theorem talk_width_positive {N : ℕ} (hN : 0 < N) {bias : ℝ} (hb : 0 < bias) :
    (∀ j : Fin N,0 < talkWidth N bias j) ↔ 2*bias*N*((N:ℝ)-1)<1 := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hz : 0 < talkWidth N bias 0 ↔ 2*bias*N*((N:ℝ)-1)<1 := by
    unfold talkWidth
    simp only [Nat.cast_zero]
    have hmul := (mul_pos_iff_of_pos_right hn (a:=((1:ℝ)/N+2*bias*(2*0+1-N))))
    have he : (((1:ℝ)/N+2*bias*(2*0+1-N))*N)=1-2*bias*N*((N:ℝ)-1) := by
      field_simp
      ring
    rw [he] at hmul
    constructor
    · intro h
      have hh := hmul.mpr h
      linarith only [hh]
    · intro h
      apply hmul.mp
      linarith only [h]
  constructor
  · intro h
    exact hz.mp (h ⟨0,hN⟩)
  · intro h j
    have h₀ := hz.mpr h
    have hj : (0:ℝ) ≤ (j.val:ℝ) := Nat.cast_nonneg _
    unfold talkWidth at *
    nlinarith only [h₀,mul_nonneg hb.le hj]

theorem talk_cut_strict {N : ℕ} {bias : ℝ}
    (hw : ∀ j : Fin N,0 < talkWidth N bias j) :
    ∀ j k : ℕ,j < k → k ≤ N → talkCut N bias j < talkCut N bias k := by
  intro j k hjk hk
  induction k with
  | zero => omega
  | succ k ih =>
    have hstep : talkCut N bias k < talkCut N bias (k+1) := by
      have hh := hw ⟨k,by omega⟩
      rw [← talk_width] at hh
      linarith
    by_cases hj : j=k
    · simpa [hj] using hstep
    · exact (ih (by omega) (by omega)).trans hstep

theorem talk_action_strict {N : ℕ} {bias : ℝ}
    (hw : ∀ j : Fin N,0 < talkWidth N bias j)
    {j k : ℕ} (hjk : j < k) (hk : k < N) :
    talkAction N bias j < talkAction N bias k := by
  have h₁ := talk_cut_strict hw j k hjk hk.le
  have h₂ := talk_cut_strict hw (j+1) (k+1) (by omega) (by omega)
  unfold talkAction
  linarith

theorem talk_indifference (N : ℕ) (bias : ℝ) (j : ℕ) :
    (talkAction N bias j+talkAction N bias (j+1))/2=talkCut N bias (j+1)+bias := by
  simp only [talkAction,talkCut,Nat.cast_add,Nat.cast_one]
  ring

theorem talk_sender_best {N : ℕ} {bias θ : ℝ}
    (hw : ∀ j : Fin N,0 < talkWidth N bias j) (j k : Fin N)
    (hl : talkCut N bias j ≤ θ) (hu : θ ≤ talkCut N bias (j+1)) :
    (θ+bias-talkAction N bias j)^2 ≤ (θ+bias-talkAction N bias k)^2 := by
  rcases lt_trichotomy j.val k.val with hjk|heq|hkj
  · have hact := (talk_action_strict hw hjk k.isLt).le
    have hnext : talkAction N bias (j+1) ≤ talkAction N bias k := by
      by_cases hh : j.val+1=k.val
      · rw [hh]
      · exact (talk_action_strict hw (by omega) k.isLt).le
    have hm := talk_indifference N bias j
    have hmid : 0 ≤ talkAction N bias k+talkAction N bias j-2*(θ+bias) := by linarith
    have hp := mul_nonneg (sub_nonneg.mpr hact) hmid
    nlinarith only [hp]
  · have hj : j=k := Fin.ext heq
    rw [hj]
  · have hact := (talk_action_strict hw hkj j.isLt).le
    have hjpos : 0 < j.val := by omega
    have hprev : talkAction N bias k ≤ talkAction N bias (j.val-1) := by
      by_cases hh : k.val=j.val-1
      · rw [hh]
      · exact (talk_action_strict hw (by omega) (by omega)).le
    have hm := talk_indifference N bias (j.val-1)
    have hjid : j.val-1+1=j.val := by omega
    rw [hjid] at hm
    have hmid : 0 ≤ 2*(θ+bias)-(talkAction N bias k+talkAction N bias j) := by linarith
    have hp := mul_nonneg (sub_nonneg.mpr hact) hmid
    nlinarith only [hp]

theorem talk_cell_exists {N : ℕ} (hN : 0 < N) {bias θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ∃ j : Fin N,talkCut N bias j ≤ θ ∧ θ ≤ talkCut N bias (j+1) := by
  classical
  have hex : ∃ j : ℕ,j < N ∧ θ ≤ talkCut N bias (j+1) := by
    refine ⟨N-1,by omega,?_⟩
    rw [Nat.sub_add_cancel (by omega), (talk_endpoints hN bias).2]
    exact hθ₁
  let j := Nat.find hex
  have hj : j < N ∧ θ ≤ talkCut N bias (j+1) := Nat.find_spec hex
  refine ⟨⟨j,hj.1⟩,?_,hj.2⟩
  by_cases hz : j=0
  · simpa [hz,(talk_endpoints hN bias).1] using hθ₀
  · have hn := Nat.find_min hex (show j-1<j by omega)
    have hid : j-1+1=j := by omega
    have hnot : ¬ θ ≤ talkCut N bias j := by
      intro h
      exact hn ⟨by omega,by simpa [hid] using h⟩
    exact (lt_of_not_ge hnot).le

theorem uniform_cell_loss {l u a : ℝ} (hlu : l < u) :
    (u-l)⁻¹*(∫ θ in l..u,(θ-a)^2)=
      (a-(l+u)/2)^2+(u-l)^2/12 := by
  have hderiv (θ : ℝ) : HasDerivAt
      (fun z : ℝ ↦ z^3/3-a*z^2+a^2*z) ((θ-a)^2) θ := by
    convert (((((hasDerivAt_id θ).pow 3).div_const 3).sub
      (((hasDerivAt_id θ).pow 2).const_mul a)).add
      ((hasDerivAt_id θ).const_mul (a^2))) using 1
    all_goals try funext z
    all_goals dsimp
    all_goals ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hderiv θ) ((show Continuous (fun θ:ℝ ↦ (θ-a)^2) by fun_prop).intervalIntegrable l u)
  rw [hi]
  field_simp [ne_of_gt (sub_pos.mpr hlu)]
  ring

theorem uniform_cell_receiver_best {l u a : ℝ} (hlu : l < u) :
    (u-l)⁻¹*(∫ θ in l..u,(θ-(l+u)/2)^2) ≤
      (u-l)⁻¹*(∫ θ in l..u,(θ-a)^2) := by
  rw [uniform_cell_loss hlu,uniform_cell_loss hlu]
  nlinarith only [sq_nonneg (a-(l+u)/2)]

end
end MindFormal.A641Awareness
