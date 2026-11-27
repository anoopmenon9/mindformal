import MindFormal.Tools.A630EncounterLaws.Games

set_option linter.style.header false

namespace MindFormal.A630EncounterLaws
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.decEq

variable {C : Type*} [Fintype C] [Nonempty C]

def upper (d : C → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty d
def lower (d : C → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty d
def fit (learned actual : C → ℝ) : ℝ :=
  (upper (learned-actual)-lower (learned-actual))/2

theorem lower_le (d : C → ℝ) (a : C) : lower d ≤ d a :=
  Finset.inf'_le _ (Finset.mem_univ a)
theorem le_upper (d : C → ℝ) (a : C) : d a ≤ upper d :=
  Finset.le_sup' _ (Finset.mem_univ a)
theorem lower_le_upper (d : C → ℝ) : lower d ≤ upper d :=
  (lower_le d (Classical.arbitrary C)).trans (le_upper d _)

def offsetError (d : C → ℝ) (b : ℝ) : ℝ := upper (fun a ↦ |d a-b|)

/-- The midpoint attains the exact best common-offset error, on every
finite nonempty menu, including the single-act case. -/
theorem half_range (d : C → ℝ) :
    offsetError d ((upper d+lower d)/2) = (upper d-lower d)/2 ∧
      ∀ b, (upper d-lower d)/2 ≤ offsetError d b := by
  have bound (b : ℝ) (a : C) : |d a-b| ≤ offsetError d b := le_upper (fun x ↦ |d x-b|) a
  have floor (b : ℝ) : (upper d-lower d)/2 ≤ offsetError d b := by
    have hu : upper d ≤ b+offsetError d b := by
      apply Finset.sup'_le
      intro a _
      linarith [(abs_le.mp (bound b a)).2]
    have hl : b-offsetError d b ≤ lower d := by
      apply Finset.le_inf'
      intro a _
      linarith [(abs_le.mp (bound b a)).1]
    linarith
  refine ⟨le_antisymm ?_ (floor _),floor⟩
  change upper (fun a ↦ |d a-(upper d+lower d)/2|) ≤ _
  unfold upper
  apply Finset.sup'_le
  intro a _
  change |d a-(upper d+lower d)/2| ≤ (upper d-lower d)/2
  apply abs_le.mpr
  constructor <;> linarith [lower_le d a,le_upper d a]

theorem fit_nonneg (learned actual : C → ℝ) : 0 ≤ fit learned actual :=
  div_nonneg (sub_nonneg.mpr (lower_le_upper _)) (by norm_num)

theorem fit_zero_iff (learned actual : C → ℝ) :
    fit learned actual=0 ↔ ∀ a b, learned a-learned b=actual a-actual b := by
  constructor
  · intro h a b
    have he : upper (learned-actual)=lower (learned-actual) := by
      unfold fit at h
      linarith
    have ha := lower_le (learned-actual) a
    have hb := lower_le (learned-actual) b
    have hc := le_upper (learned-actual) a
    have hd := le_upper (learned-actual) b
    simp only [Pi.sub_apply] at ha hb hc hd
    linarith
  · intro h
    obtain ⟨b,hb⟩ := (MindFormal.FiniteDecision.contrasts_iff_offset learned actual).mp h
    have he : learned-actual=fun _ ↦ b := by
      funext a
      change learned a-actual a=b
      linarith [hb a]
    unfold fit upper lower
    rw [he]
    simp

/-- On an arbitrary two-element menu the offset fit is half the
absolute error in the single payoff contrast. -/
theorem fit_two (learned actual : C → ℝ) (a b : C)
    (cover : ∀ c, c = a ∨ c = b) :
    fit learned actual=|(learned a-learned b)-(actual a-actual b)|/2 := by
  let d := learned-actual
  have hu : upper d=max (d a) (d b) := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro c _
      rcases cover c with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (le_upper d a) (le_upper d b)
  have hl : lower d=min (d a) (d b) := by
    apply le_antisymm
    · exact le_min (lower_le d a) (lower_le d b)
    · apply Finset.le_inf'
      intro c _
      rcases cover c with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
  unfold fit
  rw [hu,hl,max_sub_min_eq_abs]
  have he : (learned a-learned b)-(actual a-actual b)=d a-d b := by
    dsimp [d]
    ring
  rw [he,abs_sub_comm]

end
end MindFormal.A630EncounterLaws
