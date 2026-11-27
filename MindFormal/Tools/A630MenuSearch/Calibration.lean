import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
set_option linter.style.header false

namespace MindFormal.A630MenuSearch
noncomputable section
open Set

def terminalScore (γ θ start : ℝ) (target : ℝ → ℝ) (U : ℝ) : ℝ :=
  U + γ * (θ * start + (1 - θ) * target U)

def aspiration (bar γ θ start J P g : ℝ) : ℝ :=
  bar - γ * (θ * start + (1 - θ) * max (J / (P + J) - g) 0)

/-- A common monotone inspection creates a strictly increasing score on
the declared compact quality range; no ordering of signed drive is inferred. -/
theorem terminal_strict {γ θ start a b : ℝ} (target : ℝ → ℝ)
    (hγ : 0 < γ) (hθ : θ ≤ 1) (hT : MonotoneOn target (Icc a b)) :
    StrictMonoOn (terminalScore γ θ start target) (Icc a b) := by
  intro x hx y hy hxy
  have h := mul_le_mul_of_nonneg_left (hT hx hy hxy.le)
    (mul_nonneg hγ.le (sub_nonneg.mpr hθ))
  dsimp [terminalScore]
  nlinarith

/-- Straddling, all-accept and no-accept cases, with endpoint equality.
The cutoff is constructed by continuity, not supplied as a desired classifier. -/
theorem inspection_calibration {γ θ start a b bar : ℝ} (target : ℝ → ℝ)
    (hab : a ≤ b) (hγ : 0 < γ) (hθ : θ ≤ 1)
    (hT : MonotoneOn target (Icc a b)) (hc : ContinuousOn target (Icc a b)) :
    let F := terminalScore γ θ start target
    (F a ≤ bar → bar ≤ F b →
      ∃! cut ∈ Icc a b, F cut = bar ∧
        ∀ U ∈ Icc a b, bar ≤ F U ↔ cut ≤ U) ∧
    (bar < F a → ∀ U ∈ Icc a b, bar ≤ F U) ∧
    (F b < bar → ∀ U ∈ Icc a b, F U < bar) := by
  intro F
  have hs : StrictMonoOn F (Icc a b) := terminal_strict target hγ hθ hT
  have hcont : ContinuousOn F (Icc a b) := by
    exact continuousOn_id.add
      (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul hc)))
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hlo hhi
    obtain ⟨cut, hcut, he⟩ := intermediate_value_Icc hab hcont ⟨hlo, hhi⟩
    refine ⟨cut, ⟨hcut, he, ?_⟩, ?_⟩
    · intro U hU
      rw [← he]
      exact hs.le_iff_le hcut hU
    · intro y hy
      exact hs.injOn hy.1 hcut (hy.2.1.trans he.symm)
  · intro h U hU
    exact h.le.trans (hs.monotoneOn ha hU hU.1)
  · intro h U hU
    exact (hs.monotoneOn hU hb hU.2).trans_lt h

theorem matched_classifier (bar γ θ start J P g U : ℝ) :
    bar ≤ terminalScore γ θ start (fun _ ↦ max (J / (P + J) - g) 0) U ↔
      aspiration bar γ θ start J P g ≤ U := by
  dsimp [terminalScore, aspiration]
  constructor <;> intro h <;> linarith

/-- Exact finite aspiration change on the two positive-target branches. -/
theorem aspiration_change {bar γ θ start₀ start₁ J₀ J₁ P₀ P₁ g : ℝ}
    (hp₀ : 0 < P₀ + J₀) (hp₁ : 0 < P₁ + J₁)
    (ht₀ : g ≤ J₀ / (P₀ + J₀)) (ht₁ : g ≤ J₁ / (P₁ + J₁)) :
    aspiration bar γ θ start₁ J₁ P₁ g - aspiration bar γ θ start₀ J₀ P₀ g =
      γ * (1 - θ) * (J₀ * P₁ - J₁ * P₀) / ((P₀ + J₀) * (P₁ + J₁)) -
        γ * θ * (start₁ - start₀) := by
  simp only [aspiration, max_eq_left (sub_nonneg.mpr ht₀),
    max_eq_left (sub_nonneg.mpr ht₁)]
  field_simp
  ring

theorem own_support_lowers {bar γ θ start J₀ J₁ P g : ℝ}
    (hγ : 0 < γ) (hθ : θ < 1) (hP : 0 < P) (hJ : 0 < J₀)
    (hinc : J₀ < J₁) (ht : g ≤ J₀ / (P + J₀)) :
    aspiration bar γ θ start J₁ P g < aspiration bar γ θ start J₀ P g := by
  have hp₀ : 0 < P + J₀ := by positivity
  have hp₁ : 0 < P + J₁ := by linarith
  have hshare : J₀ / (P + J₀) < J₁ / (P + J₁) := by
    rw [div_lt_div_iff₀ hp₀ hp₁]; nlinarith
  have he := aspiration_change (bar := bar) (γ := γ) (θ := θ)
    (start₀ := start) (start₁ := start) hp₀ hp₁ ht (ht.trans hshare.le)
  have hn : J₀ * P - J₁ * P < 0 := by nlinarith
  have hneg : γ * (1 - θ) * (J₀ * P - J₁ * P) /
      ((P + J₀) * (P + J₁)) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hγ (sub_pos.mpr hθ)) hn)
      (mul_pos hp₀ hp₁)
  linarith

theorem competing_support_raises {bar γ θ start J P₀ P₁ g : ℝ}
    (hγ : 0 < γ) (hθ : θ < 1) (hP : 0 < P₀) (hJ : 0 < J)
    (hinc : P₀ < P₁) (ht : g ≤ J / (P₁ + J)) :
    aspiration bar γ θ start J P₀ g < aspiration bar γ θ start J P₁ g := by
  have hp₀ : 0 < P₀ + J := by positivity
  have hp₁ : 0 < P₁ + J := by linarith
  have hshare : J / (P₁ + J) < J / (P₀ + J) := by
    rw [div_lt_div_iff₀ hp₁ hp₀]; nlinarith
  have he := aspiration_change (bar := bar) (γ := γ) (θ := θ)
    (start₀ := start) (start₁ := start) hp₀ hp₁ (ht.trans hshare.le) ht
  have hn : 0 < J * P₁ - J * P₀ := by nlinarith
  have hpos : 0 < γ * (1 - θ) * (J * P₁ - J * P₀) /
      ((P₀ + J) * (P₁ + J)) := by positivity
  linarith

/-- With both calibrations strictly increasing and both zeros present,
these are the exact dominance tests, including all changes to the calibration. -/
theorem zero_dominance {a b cut₀ cut₁ : ℝ} (F₀ F₁ : ℝ → ℝ)
    (h₀ : cut₀ ∈ Icc a b) (h₁ : cut₁ ∈ Icc a b)
    (mono : StrictMonoOn F₁ (Icc a b)) (zero₀ : F₀ cut₀ = 0)
    (zero₁ : F₁ cut₁ = 0) :
    (cut₀ < cut₁ ↔ F₁ cut₀ - F₀ cut₀ < 0) ∧
      (cut₁ < cut₀ ↔ 0 < F₁ cut₀ - F₀ cut₀) := by
  rw [zero₀, sub_zero, ← zero₁]
  exact ⟨(mono.lt_iff_lt h₀ h₁).symm, (mono.lt_iff_lt h₁ h₀).symm⟩

end
end MindFormal.A630MenuSearch
