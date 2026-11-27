import MindFormal.Example.A617Judgment.FiveSupport
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The returned deliveries strictly move the actual gain, and both complete
III kinds have positive residuals on J15's certified box. -/
namespace MindFormal.A617Judgment.FiveContent
noncomputable section
open Set
open scoped BigOperators

abbrev TightBox (s : MindState (Fin 5) 2 Unit Unit) :=
  InCorridorBox 0 (101 / 100) (101 / 100) (3077118 / 1000000000)
    (1319051 / 100000000) s

theorem reward_eq (u : Fin 5 → ℝ) (b : Fin 2) :
    mind.drift.reward u b = if b=0 then u 2 else u 3 := by
  change (∑ j : {i : Fin 5 // i ∈ data.primary},
    (data.delivery b j.val : ℝ) * u j.val) = _
  rw [← Finset.sum_subtype data.primary (fun _ ↦ Iff.rfl)
    (fun j : Fin 5 ↦ (data.delivery b j : ℝ) * u j)]
  fin_cases b <;> norm_num [data]

theorem residual_feedback {s : MindState (Fin 5) 2 Unit Unit} (hs : TightBox s)
    (u : Fin 5 → ℝ) (b : Fin 2) :
    assembledResidual mind.drift u s () b - mind.drift.reward u b =
      ∑ j, (mindActivity s j-2*mindTrace s j ())*mindValue s j b () := by
  have hid (j : Fin 5) : assembledPresenceRate mind.drift s j -
      mind.drift.presence (mindTrace s j) / mind.drift.τ () =
        mindActivity s j-2*mindTrace s j () := by
    have hd : mind.drift.presenceDerivative (mindTrace s j) () = 1 := by
      change (data.drift data_admissible).presenceDerivative (mindTrace s j) () = 1
      simpa only [data,Rat.cast_one] using data.presenceDerivative_eq data_admissible
        (mindTrace s j) (fun l ↦ (hs.2.1 j l).1) ()
    have hrate (l : Unit) : mind.drift.rate l = 1 := by
      norm_num [EquationInstance.drift,mind,RationalMind.toInstance,data]
    have htau : mind.drift.τ () = 1 := by
      norm_num [EquationInstance.drift,mind,RationalMind.toInstance,data]
    have hp : mind.drift.presence (mindTrace s j) = mindTrace s j () := by
      norm_num [EquationInstance.drift,mind,RationalMind.toInstance,data]
    unfold assembledPresenceRate
    simp_rw [hrate]
    rw [htau]
    simp only [Finset.univ_unique,Finset.sum_singleton,hd,one_mul,mul_one,div_one,hp]
    ring
  simp only [assembledResidual,add_sub_cancel_left,hid]

theorem feedback_bound {s : MindState (Fin 5) 2 Unit Unit} (hs : TightBox s)
    (u : Fin 5 → ℝ) (b : Fin 2) :
    |assembledResidual mind.drift u s () b - mind.drift.reward u b| ≤ 133225 / 1000000 := by
  rw [residual_feedback hs]
  calc
    _ ≤ ∑ j, |(mindActivity s j-2*mindTrace s j ())*mindValue s j b ()| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 5, (101 / 50:ℝ)*(1319051 / 100000000) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have hc : |mindActivity s j-2*mindTrace s j ()| ≤ 101 / 50 := by
        apply abs_le.mpr
        constructor <;> linarith [(hs.1 j).1,(hs.1 j).2,(hs.2.1 j ()).1,(hs.2.1 j ()).2]
      exact mul_le_mul hc (by simpa [mindValue] using hs.2.2.2 j b ())
        (abs_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

theorem residual_positive {s : MindState (Fin 5) 2 Unit Unit} (hs : TightBox s)
    (k : Fin 3) (hk : k = 1 ∨ k = 2) (b : Fin 2) :
    2667 / 10000 < assembledResidual mind.drift (inputVector k) s () b := by
  have hf := feedback_bound hs (inputVector k) b
  have hr : 2 / 5 ≤ mind.drift.reward (inputVector k) b := by
    rw [reward_eq]
    rcases hk with rfl | rfl <;> fin_cases b <;> norm_num [inputVector]
  linarith [(abs_le.mp hf).1]

theorem residual_step (s : MindState (Fin 5) 2 Unit Unit) (b : Fin 2) :
    assembledResidual mind.drift (inputVector 2) s () b =
      assembledResidual mind.drift (inputVector 1) s () b + 1 / 5 := by
  unfold assembledResidual
  rw [reward_eq,reward_eq]
  fin_cases b <;> norm_num [inputVector] <;> ring

theorem gain_step {s : MindState (Fin 5) 2 Unit Unit} (hs : TightBox s) :
    gain (fun a b ↦ |assembledResidual mind.drift (inputVector 1) s a b|) <
      gain (fun a b ↦ |assembledResidual mind.drift (inputVector 2) s a b|) := by
  have hp (k : Fin 3) (hk : k = 1 ∨ k = 2) (b : Fin 2) :
      0 < assembledResidual mind.drift (inputVector k) s () b :=
    (by norm_num : (0:ℝ)<2667 / 10000).trans (residual_positive hs k hk b)
  have hg (b : Fin 2) :
      Saturation.magnitude |assembledResidual mind.drift (inputVector 1) s () b| <
      Saturation.magnitude |assembledResidual mind.drift (inputVector 2) s () b| := by
    simp only [Saturation.magnitude,abs_of_pos (hp 1 (Or.inl rfl) b),
      abs_of_pos (hp 2 (Or.inr rfl) b)]
    exact Saturation.ratio_strictMono (hp 1 (Or.inl rfl) b).le
      (hp 2 (Or.inr rfl) b).le (by rw [residual_step]; linarith)
  simp only [gain,Fin.sum_univ_two]
  linarith [hg 0,hg 1]

end
end MindFormal.A617Judgment.FiveContent
