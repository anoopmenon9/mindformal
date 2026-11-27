import MindFormal.Example.A630TwoRaces.World
import MindFormal.Run.A630TwoRaces.FiniteMotion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal BigOperators

theorem race_activity (noise f bar : ℝ) :
    (raceMind noise f bar).activity.ν = 1 ∧
      (raceMind noise f bar).activity.σ = 1 ∧
      (raceMind noise f bar).activity.g = 1 / 10 := by
  norm_num [raceMind, A595Carried.Source.withGain, withRaceDrive,
    RationalMind.toInstance, raceData, A595Carried.Nonidentification.data]

theorem race_residue (noise f bar : ℝ) (r : Unit → ℝ) :
    (raceMind noise f bar).residue r = (raceSmall : ℝ) * r () := by
  simp [raceMind, A595Carried.Source.withGain, withRaceDrive,
    RationalMind.toInstance, raceData]

theorem race_attention (noise f bar : ℝ) (z : NativeReadState 2 Unit) :
    (raceMind noise f bar).reads.attention z = z.val.1 + z.val.2 1 () := by
  norm_num [raceMind, A595Carried.Source.withGain, withRaceDrive, RationalMind.toInstance,
    raceData, A595Carried.Nonidentification.data, RationalMind.readMap,
    linearRead_apply, Fin.sum_univ_two]

theorem race_output (noise f bar : ℝ) (z : NativeReadState 2 Unit) :
    (raceMind noise f bar).reads.output z =
      z.val.1 + (raceSmall : ℝ) * (z.val.2 0 () - z.val.2 1 ()) := by
  norm_num [raceMind, A595Carried.Source.withGain, withRaceDrive, RationalMind.toInstance,
    raceData, A595Carried.Nonidentification.data, RationalMind.readMap,
    linearRead_apply]
  ring

theorem race_presence (noise f bar : ℝ) (r : Unit → ℝ) :
    (raceMind noise f bar).presence r = r () := by
  simp [raceMind, A595Carried.Source.withGain, withRaceDrive,
    RationalMind.toInstance, raceData, A595Carried.Nonidentification.data]

theorem race_response (noise f bar : ℝ) (z : Fin 2 → ℝ) (b : Fin 2) :
    (raceMind noise f bar).response z b = z b := by
  fin_cases b <;>
    norm_num [raceMind, A595Carried.Source.withGain, withRaceDrive,
      RationalMind.toInstance, raceData, A595Carried.Nonidentification.data,
      Fin.sum_univ_two]

theorem race_beta (noise f bar : ℝ) : (raceMind noise f bar).β = 1 / 2 := by
  norm_num [raceMind, A595Carried.Source.withGain, withRaceDrive,
    RationalMind.toInstance, raceData, A595Carried.Nonidentification.data]

theorem race_eta (noise f bar : ℝ) (b : Fin 2) :
    |(raceMind noise f bar).η b| ≤ 2 * (raceSmall : ℝ) := by
  fin_cases b <;>
    norm_num [raceMind, A595Carried.Source.withGain, withRaceDrive,
      RationalMind.toInstance, raceData, raceSmall]

theorem race_rate (noise f bar : ℝ) (l : Unit) : (raceMind noise f bar).rate l = 1 := by
  norm_num [raceMind, A595Carried.Source.withGain, withRaceDrive,
    RationalMind.toInstance, raceData, A595Carried.Nonidentification.data]

theorem race_tau (noise f bar : ℝ) (t : Unit) : (raceMind noise f bar).τ t = 1 := by
  norm_num [raceMind, A595Carried.Source.withGain, withRaceDrive,
    RationalMind.toInstance, raceData, A595Carried.Nonidentification.data]

theorem race_gain (noise f bar : ℝ) (z : Unit → Fin 2 → ℝ) (hz : 0 ≤ z) :
    |(raceMind noise f bar).gain z| ≤ 2 * (raceSmall : ℝ) := by
  have h := PageFamily.gain_bounds (m := (raceSmall : ℝ))
    (by norm_num [raceSmall]) z hz
  change |0 + PageFamily.gain (raceSmall : ℝ) z| ≤ _
  rw [zero_add, abs_of_nonneg (by linarith [h.1])]
  exact h.2.le

theorem race_reward (noise f bar : ℝ) (u : Fin 3 → ℝ) (b : Fin 2) :
    (raceMind noise f bar).drift.reward u b = (if b = 0 then 1 else 1 / 2) * u 2 := by
  change (∑ i : {i : Fin 3 // i ∈ raceData.primary},
    (raceData.delivery b i.val : ℝ) * u i.val) = _
  rw [← Finset.sum_subtype raceData.primary (fun _ ↦ Iff.rfl)
    (fun i : Fin 3 ↦ (raceData.delivery b i : ℝ) * u i)]
  fin_cases b <;> norm_num [raceData]

abbrev RaceBox (center s : MindState (Fin 3) 2 Unit Unit) :=
  InCorridorBox center 1 1 1 1 s

theorem race_initial_value (i : Fin 3) (b : Fin 2) (t : Unit) :
    |mindValue raceInitial.val i b t| ≤ 2 := by
  fin_cases i <;> fin_cases b <;> norm_num [raceInitial, mindValue]

theorem race_box_value {center s : MindState (Fin 3) 2 Unit Unit}
    (hc : ∀ i b t, |mindValue center i b t| ≤ 2) (hs : RaceBox center s)
    (i : Fin 3) (b : Fin 2) (t : Unit) : |mindValue s i b t| ≤ 3 := by
  have ht := abs_le.mp (hs.2.2.2 i b t)
  have hv := abs_le.mp (hc i b t)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem race_prediction_bound {center s : MindState (Fin 3) 2 Unit Unit}
    {K : ℝ} (hc : ∀ i j, |mindRelation center i j| ≤ K)
    (hs : RaceBox center s) (i : Fin 3) :
    |∑ j, mindRelation s i j * mindActivity s j| ≤ 3 * (K + 1) := by
  have hK : 0 ≤ K + 1 := by linarith [abs_nonneg (mindRelation center 0 0), hc 0 0]
  calc
    _ ≤ ∑ j, |mindRelation s i j * mindActivity s j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, (K + 1) := by
      apply Finset.sum_le_sum
      intro j _
      have hw : |mindRelation s i j| ≤ K + 1 := by
        have h := abs_sub_le (mindRelation s i j) (mindRelation center i j) 0
        simp only [sub_zero] at h
        simpa only [add_comm] using h.trans (add_le_add (hs.2.2.1 i j) (hc i j))
      rw [abs_mul, abs_of_nonneg (hs.1 j).1]
      exact (mul_le_mul_of_nonneg_right hw (hs.1 j).1).trans
        (mul_le_of_le_one_right hK (hs.1 j).2)
    _ = _ := by simp; ring

/-- Both II terms, including every self and rival column, and the actual
nonconstant full-surprise gain are bounded on the centered box. -/
theorem race_relation_bound (noise f bar : ℝ)
    {center s : MindState (Fin 3) 2 Unit Unit} {K D : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hc : ∀ i j, |mindRelation center i j| ≤ K) (hs : RaceBox center s)
    (u q : Fin 3 → ℝ)
    (he : ∀ i, |raceDrive raceSmall f (u i) (q i) (mindValue s i)| ≤ D)
    (i j : Fin 3) :
    |assembledDrift (raceMind noise f bar).drift u q s (.inl (i, j))| ≤
      (D + 4 * (K + 1) + 1) * (raceSmall : ℝ) := by
  have hx : |mindActivity s i| ≤ 1 := by
    rw [abs_of_nonneg (hs.1 i).1]; exact (hs.1 i).2
  have hr : |mindTrace s j ()| ≤ 1 := by
    rw [abs_of_nonneg (hs.2.1 j ()).1]; exact (hs.2.1 j ()).2
  have hw : |mindRelation s i j| ≤ K + 1 := by
    have h := abs_sub_le (mindRelation s i j) (mindRelation center i j) 0
    simp only [sub_zero] at h
    simpa only [add_comm] using h.trans (add_le_add (hs.2.2.1 i j) (hc i j))
  have hpred := race_prediction_bound hc hs i
  have hfirst : |(1 / 2 : ℝ) * mindTrace s j () *
      (raceDrive raceSmall f (u i) (q i) (mindValue s i) -
        ∑ l, mindRelation s i l * mindActivity s l)| ≤
      (1 / 2 : ℝ) * (D + 3 * (K + 1)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num))
      ((abs_sub _ _).trans (add_le_add (he i) hpred)) (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1 / 2 * 1)
    simpa only [mul_one] using h
  have hsecond : |(1 / 2 : ℝ) * mindActivity s i *
      (mindTrace s j () - mindRelation s i j)| ≤ (1 / 2 : ℝ) * (1 + (K + 1)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num))
      ((abs_sub _ _).trans (add_le_add hr hw)) (abs_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1 / 2 * 1)
    simpa only [mul_one] using h
  change |((1 - (raceMind noise f bar).β) *
      (raceMind noise f bar).presence (mindTrace s j) *
      (raceDrive raceSmall f (u i) (q i) (mindValue s i) -
        ∑ l, mindRelation s i l * mindActivity s l) +
      (raceMind noise f bar).β * mindActivity s i *
      ((raceMind noise f bar).presence (mindTrace s j) - mindRelation s i j)) *
      (raceMind noise f bar).gain
        (fun a b ↦ |assembledResidual (raceMind noise f bar).drift u s a b|)| ≤ _
  rw [race_beta]
  simp only [race_presence]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, abs_mul]
  calc
    _ ≤ ((1 / 2 : ℝ) * (D + 3 * (K + 1)) +
        (1 / 2 : ℝ) * (1 + (K + 1))) * (2 * (raceSmall : ℝ)) :=
      mul_le_mul ((abs_add_le _ _).trans (add_le_add hfirst hsecond))
        (race_gain noise f bar
          (fun a b ↦ |assembledResidual (raceMind noise f bar).drift u s a b|)
          (fun _ _ ↦ abs_nonneg _))
        (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem race_presence_rate (noise f bar : ℝ)
    {center s : MindState (Fin 3) 2 Unit Unit} (hs : RaceBox center s) (i : Fin 3) :
    assembledPresenceRate (raceMind noise f bar).drift s i =
      mindActivity s i - mindTrace s i () := by
  have hd : (raceMind noise f bar).drift.presenceDerivative (mindTrace s i) () = 1 := by
    change (raceData.drift raceData_admissible).presenceDerivative (mindTrace s i) () = 1
    simpa only [raceData, A595Carried.Nonidentification.data, Rat.cast_one] using
      raceData.presenceDerivative_eq raceData_admissible (mindTrace s i)
        (fun l ↦ (hs.2.1 i l).1) ()
  unfold assembledPresenceRate
  simp only [Finset.univ_unique, Finset.sum_singleton]
  change (raceMind noise f bar).drift.presenceDerivative (mindTrace s i) () *
    (raceMind noise f bar).rate () * (mindActivity s i - mindTrace s i ()) = _
  rw [hd, race_rate]
  ring

/-- The complete value residual includes both delivered elements and all
three value banks, with the trace derivative and every value's own rate. -/
theorem race_value_bound (noise f bar : ℝ)
    {center s : MindState (Fin 3) 2 Unit Unit}
    (hc : ∀ i b t, |mindValue center i b t| ≤ 2) (hs : RaceBox center s)
    (u q : Fin 3 → ℝ) (hu : |u 2| ≤ 1) (i : Fin 3) (b : Fin 2) (t : Unit) :
    |assembledDrift (raceMind noise f bar).drift u q s
      (.inr (.inr (.inl (i, b, t))))| ≤ 38 * (raceSmall : ℝ) := by
  have hre : |(raceMind noise f bar).drift.reward u b| ≤ 1 := by
    rw [race_reward, abs_mul]
    fin_cases b <;> norm_num at ⊢ <;> nlinarith [abs_nonneg (u 2)]
  have hres : |assembledResidual (raceMind noise f bar).drift u s t b| ≤ 19 := by
    unfold assembledResidual
    calc
      _ ≤ |(raceMind noise f bar).drift.reward u b| + ∑ j,
          |(assembledPresenceRate (raceMind noise f bar).drift s j -
            (raceMind noise f bar).presence (mindTrace s j) /
              (raceMind noise f bar).τ t) * mindValue s j b t| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ 1 + ∑ _j : Fin 3, (2 : ℝ) * 3 := by
        apply add_le_add hre
        apply Finset.sum_le_sum
        intro j _
        rw [race_presence_rate noise f bar hs, race_presence, race_tau, div_one, abs_mul]
        apply mul_le_mul _ (race_box_value hc hs j b t) (abs_nonneg _) (by norm_num)
        exact abs_le.mpr ⟨by linarith [(hs.1 j).1, (hs.2.1 j ()).2],
          by linarith [(hs.1 j).2, (hs.2.1 j ()).1]⟩
      _ = 19 := by norm_num
  change |(raceMind noise f bar).presence (mindTrace s i) *
    (raceMind noise f bar).η b *
      (raceMind noise f bar).response
        (assembledResidual (raceMind noise f bar).drift u s t) b| ≤ _
  rw [race_response, race_presence, abs_mul, abs_mul,
    abs_of_nonneg (hs.2.1 i ()).1]
  have h := mul_le_mul
    (mul_le_mul (hs.2.1 i ()).2 (race_eta noise f bar b) (abs_nonneg _) (by norm_num))
    hres (abs_nonneg _) (by norm_num [raceSmall])
  exact h.trans_eq (by ring)

end
end MindFormal.A630TwoRaces
