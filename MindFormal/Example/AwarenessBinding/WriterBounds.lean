import MindFormal.Example.AwarenessBinding.NativePreparation
import MindFormal.Run.OwnBox
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.AwarenessBinding
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev xCoord : Coord := .inr (.inl 0)
abbrev wCoord : Coord := .inl (0,0)
abbrev vCoord : Coord := .inr (.inr (.inl (0,0,())))
abbrev rCoord : Coord := .inr (.inr (.inr (0,())))

theorem presence_gradient (r : Unit → ℝ) (hr : 0 ≤ r) :
    mind.drift.presenceDerivative r () = 1 := by
  change (data.drift data_admissible).presenceDerivative r () = 1
  simpa only [data, Rat.cast_one] using
    data.presenceDerivative_eq data_admissible r hr ()

theorem delivery_eq (u : Fin 1 → ℝ) : mind.delivery (fun i ↦ u i.val) 0 = u 0 := by
  simp [mind, data, RationalMind.toInstance]

theorem residual_eq (s : MindState (Fin 1) 1 Unit Unit)
    (hs : PhysicalMindState s) (u : Fin 1 → ℝ) :
    assembledResidual mind.drift u s () 0 =
      u 0 + (s xCoord - 2*s rCoord)*s vCoord := by
  have hgrad := presence_gradient (mindTrace s 0) (hs.2 0)
  simp only [assembledResidual, assembledPresenceRate, Fintype.sum_unique, Fin.default_eq_zero]
  rw [hgrad]
  norm_num [mind, EquationInstance.drift, data, RationalMind.toInstance,
    mindActivity, mindTrace, mindValue]
  rw [delivery_eq]
  ring

theorem relation_eq (s : MindState (Fin 1) 1 Unit Unit) (u q : Fin 1 → ℝ) :
    assembledDrift mind.drift u q s wCoord =
      ((1/2:ℝ)*s rCoord*(drive (u 0) (q 0) (mindValue s 0)-s wCoord*s xCoord) +
        (1/2:ℝ)*s xCoord*(s rCoord-s wCoord)) *
          gain (fun a b ↦ |assembledResidual mind.drift u s a b|) := by
  norm_num [assembledDrift, mind, EquationInstance.drift, data, RationalMind.toInstance,
    mindActivity, mindRelation, mindTrace, Fin.sum_univ_one]

theorem value_eq (s : MindState (Fin 1) 1 Unit Unit)
    (hs : PhysicalMindState s) (u q : Fin 1 → ℝ) :
    assembledDrift mind.drift u q s vCoord =
      s rCoord*epsilon*(u 0+(s xCoord-2*s rCoord)*s vCoord) := by
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
  have hresp (v : Fin 1 → ℝ) : mind.drift.response v 0 = v 0 := by
    norm_num [mind, EquationInstance.drift, data, RationalMind.toInstance, Fin.sum_univ_one]
  rw [hresp, residual_eq s hs u]
  norm_num [mind, EquationInstance.drift, data, RationalMind.toInstance,
    mindTrace, epsilon, Fin.sum_univ_one]

/-- The two-element return envelope is used only to close the artificial box;
its pre-act branch is recovered from the actual native record afterwards. -/
def returnEnvelope : Set (Fin 1 → ℝ) := {u | u 0 = 1 ∨ u 0 = 2}

/-- Both complete II terms, with changing gain, are included in this cap. -/
theorem relation_cap (s : MindState (Fin 1) 1 Unit Unit)
    (hb : InCorridorBox 0 1 1 (10*epsilon) (10*epsilon) s)
    (u q : Fin 1 → ℝ) (hu : u ∈ returnEnvelope)
    (hq : ∀ i, q i ∈ ({0,1}:Set ℝ)) :
    |assembledDrift mind.drift u q s wCoord| ≤ 4*epsilon := by
  have heps := epsilon_pos
  have hx : 0 ≤ s xCoord ∧ s xCoord ≤ 1 := hb.1 0
  have hr : 0 ≤ s rCoord ∧ s rCoord ≤ 1 := hb.2.1 0 ()
  have hw : |s wCoord| ≤ 10*epsilon := by simpa [mindRelation] using hb.2.2.1 0 0
  have hu0 : 0 ≤ u 0 ∧ u 0 ≤ 2 := by rcases hu with h|h <;> rw [h] <;> norm_num
  have hd := drive_bounds hu0.1 (hq 0) (mindValue s 0)
  have hg := gain_bounds (fun a b ↦ |assembledResidual mind.drift u s a b|)
  rw [relation_eq, abs_mul]
  have he : |drive (u 0) (q 0) (mindValue s 0)-s wCoord*s xCoord| ≤ 2+12*epsilon := by
    have hmul := abs_mul (s wCoord) (s xCoord)
    have hxx : |s xCoord| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hwx := mul_le_mul hw hxx (abs_nonneg _) (by positivity : (0:ℝ) ≤ 10*epsilon)
    have haa := abs_sub (drive (u 0) (q 0) (mindValue s 0)) (s wCoord*s xCoord)
    rw [abs_of_nonneg (hu0.1.trans hd.1), hmul] at haa
    nlinarith [hd.2, hu0.2]
  have hdiff : |s rCoord-s wCoord| ≤ 1+10*epsilon := by
    have hh := abs_sub (s rCoord) (s wCoord)
    rw [abs_of_nonneg hr.1] at hh
    linarith
  have hsum := abs_add_le
    ((1/2:ℝ)*s rCoord*(drive (u 0) (q 0) (mindValue s 0)-s wCoord*s xCoord))
    ((1/2:ℝ)*s xCoord*(s rCoord-s wCoord))
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    abs_of_nonneg hr.1, abs_of_nonneg hx.1] at hsum
  have hp := mul_le_mul he hr.2 hr.1 (by positivity : (0:ℝ) ≤ 2+12*epsilon)
  have hp2 := mul_le_mul hdiff hx.2 hx.1 (by positivity : (0:ℝ) ≤ 1+10*epsilon)
  have hgg : |gain (fun a b ↦ |assembledResidual mind.drift u s a b|)| ≤ 2*epsilon :=
    (abs_of_nonneg (epsilon_pos.le.trans hg.1)).le.trans hg.2.le
  have hh := mul_le_mul (show |(1/2:ℝ)*s rCoord*
      (drive (u 0) (q 0) (mindValue s 0)-s wCoord*s xCoord)+
      (1/2:ℝ)*s xCoord*(s rCoord-s wCoord)| ≤ 3/2+11*epsilon by nlinarith)
    hgg (abs_nonneg _) (by positivity : (0:ℝ) ≤ 3/2+11*epsilon)
  norm_num [epsilon] at hh ⊢
  linarith

/-- III retains its actual signed residual and its moving trace. -/
theorem value_cap (s : MindState (Fin 1) 1 Unit Unit)
    (hb : InCorridorBox 0 1 1 (10*epsilon) (10*epsilon) s)
    (u q : Fin 1 → ℝ) (hu : u ∈ returnEnvelope) :
    |assembledDrift mind.drift u q s vCoord| ≤ 3*epsilon := by
  have heps := epsilon_pos
  have hx : 0 ≤ s xCoord ∧ s xCoord ≤ 1 := hb.1 0
  have hr : 0 ≤ s rCoord ∧ s rCoord ≤ 1 := hb.2.1 0 ()
  have hv : |s vCoord| ≤ 10*epsilon := by simpa [mindValue] using hb.2.2.2 0 0 ()
  have hs : PhysicalMindState s := ⟨fun i ↦ (hb.1 i).1, fun i l ↦ (hb.2.1 i l).1⟩
  have hu0 : |u 0| ≤ 2 := by rcases hu with h|h <;> rw [h] <;> norm_num
  have hcoef : |s xCoord-2*s rCoord| ≤ 3 := by
    apply abs_le.mpr
    constructor <;> linarith [hx.1,hx.2,hr.1,hr.2]
  have hp := mul_le_mul hcoef hv (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
  have hd := abs_add_le (u 0) ((s xCoord-2*s rCoord)*s vCoord)
  rw [abs_mul] at hd
  have hd' : |u 0+(s xCoord-2*s rCoord)*s vCoord| ≤ 2+30*epsilon := by linarith
  rw [value_eq s hs u q, abs_mul, abs_mul, abs_of_nonneg hr.1,
    abs_of_nonneg epsilon_pos.le]
  have hh := mul_le_mul hr.2 hd' (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  norm_num [epsilon] at hh ⊢
  nlinarith

end
end MindFormal.AwarenessBinding
