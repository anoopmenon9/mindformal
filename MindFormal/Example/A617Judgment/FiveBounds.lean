import MindFormal.Example.A617Judgment.FiveWorld
import MindFormal.Run.ScoreCorridor
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! J15's bounds on the complete coefficients, for every binary focus mode
and every permitted input. These are primitive estimates, not path enclosures. -/
namespace MindFormal.A617Judgment.FiveContent
noncomputable section
open Set
open scoped BigOperators

def Box (s : MindState (Fin 5) 2 Unit Unit) : Prop :=
  InCorridorBox 0 (101/100) (101/100) (1/100) (1/20) s

theorem box_activity {s : MindState (Fin 5) 2 Unit Unit} (hs : Box s) (i : Fin 5) :
    |mindActivity s i| ≤ 101/100 := by
  rw [abs_of_nonneg (hs.1 i).1]
  exact (hs.1 i).2

theorem box_trace {s : MindState (Fin 5) 2 Unit Unit} (hs : Box s) (i : Fin 5) :
    |mindTrace s i ()| ≤ 101/100 := by
  rw [abs_of_nonneg (hs.2.1 i ()).1]
  exact (hs.2.1 i ()).2

theorem box_relation {s : MindState (Fin 5) 2 Unit Unit} (hs : Box s)
    (i j : Fin 5) : |mindRelation s i j| ≤ 1/100 := by
  simpa [mindRelation] using hs.2.2.1 i j

theorem box_value {s : MindState (Fin 5) 2 Unit Unit} (hs : Box s)
    (i : Fin 5) (b : Fin 2) : |mindValue s i b ()| ≤ 1/20 := by
  simpa [mindValue] using hs.2.2.2 i b ()

/-- The full self-including prediction is bounded by all five columns. -/
theorem prediction_bound {s : MindState (Fin 5) 2 Unit Unit} (hs : Box s) (i : Fin 5) :
    |∑ j, mindRelation s i j * mindActivity s j| ≤ 101/2000 := by
  calc
    _ ≤ ∑ j, |mindRelation s i j * mindActivity s j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 5, (1/100:ℝ)*(101/100) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (box_relation hs i j) (box_activity hs j)
        (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num

set_option maxHeartbeats 800000 in
-- Evaluating the admitted five-content instance retains its full forty-source data.
/-- Both II terms are retained, with the actual nonconstant gain. -/
theorem relation_bound {s : MindState (Fin 5) 2 Unit Unit} (hs : Box s)
    (u q : Fin 5 → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 5)
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i j : Fin 5) :
    |assembledDrift mind.drift u q s (.inl (i,j))| ≤ 6134235/1000000000 := by
  have he : |drive (u i) (q i) (mindValue s i)| ≤ 5003/1000 := by
    rw [abs_of_nonneg ((hu i).1.trans (drive_bounds (hu i).1 (hq i) _).1)]
    linarith [(drive_bounds (hu i).1 (hq i) (mindValue s i)).2, (hu i).2]
  have hd := (abs_sub (drive (u i) (q i) (mindValue s i))
    (∑ l, mindRelation s i l * mindActivity s l)).trans
    (add_le_add he (prediction_bound hs i))
  have hb := (abs_sub (mindTrace s j ()) (mindRelation s i j)).trans
    (add_le_add (box_trace hs j) (box_relation hs i j))
  have hg := gain_bounds (fun a b ↦ |assembledResidual mind.drift u s a b|)
  have hm : |gain (fun a b ↦ |assembledResidual mind.drift u s a b|)| ≤ 1/500 := by
    rw [abs_of_nonneg (by linarith [hg.1])]
    exact hg.2.le
  have hfirst : |(1/2:ℝ) * mindTrace s j () *
      (drive (u i) (q i) (mindValue s i) -
        ∑ l, mindRelation s i l * mindActivity s l)| ≤
      (1/2:ℝ)*(101/100)*(10107/2000) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (box_trace hs j) (by norm_num))
      (by convert hd using 1; norm_num) (abs_nonneg _) (by norm_num)
  have hsecond : |(1/2:ℝ) * mindActivity s i *
      (mindTrace s j () - mindRelation s i j)| ≤ (1/2:ℝ)*(101/100)*(51/50) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (box_activity hs i) (by norm_num))
      (by convert hb using 1; norm_num) (abs_nonneg _) (by norm_num)
  have hbeta : mind.drift.β = (1/2:ℝ) := by
    norm_num [EquationInstance.drift,mind,RationalMind.toInstance,data]
  have hp (r : Unit → ℝ) : mind.drift.presence r = r () := by
    norm_num [EquationInstance.drift,mind,RationalMind.toInstance,data]
  change |((1-mind.drift.β) * mind.drift.presence (mindTrace s j) *
      (drive (u i) (q i) (mindValue s i) -
        ∑ l, mindRelation s i l * mindActivity s l) +
      mind.drift.β * mindActivity s i *
        (mind.drift.presence (mindTrace s j) - mindRelation s i j)) *
      gain (fun a b ↦ |assembledResidual mind.drift u s a b|)| ≤ _
  rw [hbeta,hp]
  norm_num only at ⊢
  rw [abs_mul]
  have ht := mul_le_mul ((abs_add_le _ _).trans (add_le_add hfirst hsecond)) hm
    (abs_nonneg _) (by norm_num)
  convert ht using 1; norm_num

/-- With nonnegative activity and trace in the box, the actual presence
velocity minus presence is x-2r. No signed value component is discarded. -/
theorem residual_bound {s : MindState (Fin 5) 2 Unit Unit} (hs : Box s)
    (u : Fin 5 → ℝ) (hu2 : 0 ≤ u 2 ∧ u 2 ≤ 4 / 5)
    (hu3 : 0 ≤ u 3 ∧ u 3 ≤ 4 / 5) (b : Fin 2) :
    |assembledResidual mind.drift u s () b| ≤ 261/200 := by
  have hre (b : Fin 2) : mind.drift.reward u b = if b=0 then u 2 else u 3 := by
    change (∑ j : {i : Fin 5 // i ∈ data.primary},
      (data.delivery b j.val : ℝ) * u j.val) = _
    rw [← Finset.sum_subtype data.primary (fun _ ↦ Iff.rfl)
      (fun j : Fin 5 ↦ (data.delivery b j : ℝ) * u j)]
    fin_cases b <;> norm_num [data]
  have hr : |mind.drift.reward u b| ≤ 4/5 := by
    rw [hre]
    split_ifs
    · rw [abs_of_nonneg hu2.1]; exact hu2.2
    · rw [abs_of_nonneg hu3.1]; exact hu3.2
  have hc (j : Fin 5) : |mindActivity s j - 2*mindTrace s j ()| ≤ 101/50 := by
    apply abs_le.mpr
    constructor <;> linarith [(hs.1 j).1,(hs.1 j).2,
      (hs.2.1 j ()).1,(hs.2.1 j ()).2]
  have hid (j : Fin 5) : assembledPresenceRate mind.drift s j -
      mind.drift.presence (mindTrace s j) / mind.drift.τ () =
      mindActivity s j - 2*mindTrace s j () := by
    have hd : mind.drift.presenceDerivative (mindTrace s j) () = 1 := by
      change (data.drift data_admissible).presenceDerivative (mindTrace s j) () = 1
      simpa only [data,Rat.cast_one] using data.presenceDerivative_eq data_admissible
        (mindTrace s j) (fun l ↦ (hs.2.1 j l).1) ()
    have hrate (l : Unit) : mind.drift.rate l = 1 := by
      norm_num [EquationInstance.drift,mind,RationalMind.toInstance,data]
    have htau : mind.drift.τ () = 1 := by
      norm_num [EquationInstance.drift,mind,RationalMind.toInstance,data]
    unfold assembledPresenceRate
    simp_rw [hrate]
    rw [htau]
    simp only [Finset.univ_unique,Finset.sum_singleton,hd,one_mul,mul_one,div_one]
    have hp : mind.drift.presence (mindTrace s j) = mindTrace s j () := by
      norm_num [EquationInstance.drift,mind,RationalMind.toInstance,data]
    rw [hp]
    ring
  unfold assembledResidual
  calc
    _ ≤ |mind.drift.reward u b| + ∑ j, |(assembledPresenceRate mind.drift s j -
        mind.drift.presence (mindTrace s j) / mind.drift.τ ()) * mindValue s j b ()| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ 4/5 + ∑ _j : Fin 5, (101/50:ℝ)*(1/20) := by
      apply add_le_add hr
      apply Finset.sum_le_sum
      intro j _
      rw [hid j,abs_mul]
      exact mul_le_mul (hc j) (box_value hs j b) (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num

/-- Every III kind retains its own unequal rate and the entire residual. -/
theorem value_bound {s : MindState (Fin 5) 2 Unit Unit} (hs : Box s)
    (u q : Fin 5 → ℝ) (hu2 : 0 ≤ u 2 ∧ u 2 ≤ 4 / 5)
    (hu3 : 0 ≤ u 3 ∧ u 3 ≤ 4 / 5) (i : Fin 5) (b : Fin 2) :
    |assembledDrift mind.drift u q s (.inr (.inr (.inl (i,b,()))))| ≤
      26361/1000000 := by
  have hp : |mind.drift.presence (mindTrace s i)| ≤ 101/100 := by
    simpa [EquationInstance.drift,mind,RationalMind.toInstance,data] using box_trace hs i
  have heta : |mind.drift.η b| ≤ 1/50 := by
    fin_cases b <;> norm_num [EquationInstance.drift,mind,RationalMind.toInstance,data]
  have hresp (z : Fin 2 → ℝ) : mind.drift.response z b = z b := by
    fin_cases b <;>
      norm_num [EquationInstance.drift,mind,RationalMind.toInstance,data,Fin.sum_univ_two]
  change |mind.drift.presence (mindTrace s i) * mind.drift.η b *
    mind.drift.response (assembledResidual mind.drift u s ()) b| ≤ _
  rw [hresp,abs_mul,abs_mul]
  have h := mul_le_mul (mul_le_mul hp heta (abs_nonneg _) (by norm_num))
    (residual_bound hs u hu2 hu3 b) (abs_nonneg _) (by norm_num)
  convert h using 1; norm_num

/-- The original constant loading bound holds at every coefficient argument. -/
theorem loading_sq_all (z : InstanceArguments 5 2 Unit Unit) (c : Coord) :
    (∑ j, mind.amplitude z c j ^ 2) ≤ (1/1000000:ℝ)^2 := loading_sq c

/-- The displayed numerical bounds strictly close the source's J12 box.
No path, no-exit conclusion, or high-probability read is asserted here. -/
theorem strict_box_margins :
    max (0:ℝ) (1-1/100) + 4*(1/100000) < 101/100 ∧
      (1/2:ℝ)*(6134235/1000000000)+1/100000 < 1/100 ∧
      (1/2:ℝ)*(26361/1000000)+1/100000 < 1/20 := by
  norm_num

end
end MindFormal.A617Judgment.FiveContent
