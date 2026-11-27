import MindFormal.Example.A630TwoRaces.Parameters
import MindFormal.Run.A630TwoRaces.BoxMotion
import MindFormal.Run.A630TwoRaces.FiniteScores
import MindFormal.Run.A630TwoRaces.SinglePulse
import MindFormal.Run.A630TwoRaces.Quiet
import MindFormal.Tools.A630TwoRaces.TwoStage
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def raceEW (f : ℝ) (switched : Bool) : ℝ := raceWriterBudget f switched + 1/1000000
def raceEv : ℝ := 38 * (raceSmall : ℝ) + 1/1000000
def raceQ (f : ℝ) (switched : Bool) : ℝ :=
  3 * (2 * (raceSmall : ℝ) * (raceInputCap switched + f) +
    (raceSmall : ℝ) + 3 * raceEW f switched)
def raceError (f : ℝ) (switched : Bool) : ℝ := 2/1000000 + raceQ f switched

theorem raceQ_nonneg {f : ℝ} (hf : 0 < f) (switched : Bool) :
    0 ≤ raceQ f switched := by
  have hw := raceWriterBudget_nonneg hf switched
  cases switched <;> dsimp [raceQ, raceEW, raceInputCap] <;>
    norm_num [raceSmall] <;> positivity

theorem raceDrive_error {f U u q : ℝ} (hf : 0 ≤ f) (hU : u ≤ U)
    (hu : 0 ≤ u) (hq : q ∈ ({0,1} : Set ℝ)) (v : RaceValues) :
    |raceDrive raceSmall f u q v - (u+f*q)| ≤
      2 * (raceSmall : ℝ) * (U+f) := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | hq <;> simp_all
  have hv := magnitudeSum_bounds v
  have he : (0 : ℝ) ≤ (raceSmall : ℝ) := by norm_num [raceSmall]
  have hq0 := hq'.1
  have hv0 := hv.1
  have hh : raceDrive raceSmall f u q v - (u+f*q) =
      (u+f*q) * (raceSmall : ℝ) * magnitudeSum v := by unfold raceDrive; ring
  rw [hh, abs_of_nonneg (by positivity)]
  have h0 : 0 ≤ u+f*q := by positivity
  have h1 : u+f*q ≤ U+f := by nlinarith [mul_le_mul_of_nonneg_left hq'.2 hf]
  calc
    _ ≤ (u+f*q) * (raceSmall : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hv.2.le (mul_nonneg h0 he)
    _ ≤ (U+f) * (raceSmall : ℝ) * 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 he) (by norm_num)
    _ = _ := by ring

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  {noise f : ℝ} (hn : 0 < noise) (hf : 0 < f) (hf100 : f ≤ 100)
  (bar : ℝ) (switched : Bool)

abbrev RacePath (ω : Ω) :=
  CertifiedPath (raceParameters hB hnull hn hf hf100 bar switched 1 (by norm_num)) ω

variable {hB hnull hn hf hf100 bar switched} {ω : Ω}
  (G : RacePath hB hnull hn hf hf100 bar switched ω)

include G in
theorem race_start :
    (raceExperiment hB hnull hn hf bar switched).observed.path () 0 ω = raceInitial.val :=
  G.stream

include G in
theorem race_relation (t : ℝ≥0) (ht : t ≤ 1) (i j : Fin 3) :
    |mindRelation ((raceExperiment hB hnull hn hf bar switched).observed.path () t ω) i j| ≤
      raceEW f switched := by
  have hh := G.relation_displacement t ht (le_top) i j
  rw [race_start G] at hh
  simp only [mindRelation, raceInitial, sub_zero] at hh
  exact hh.trans (add_le_add
    (mul_le_of_le_one_right (raceWriterBudget_nonneg hf switched) (show (t : ℝ) ≤ 1 from ht))
    le_rfl)

include G in
theorem race_value (t : ℝ≥0) (ht : t ≤ 1) (i : Fin 3) (b : Fin 2) :
    |mindValue ((raceExperiment hB hnull hn hf bar switched).observed.path () t ω) i b () -
      mindValue raceInitial.val i b ()| ≤ raceEv := by
  have hh := G.value_displacement t ht (le_top) i b ()
  rw [race_start G] at hh
  exact hh.trans (add_le_add
    (mul_le_of_le_one_right (by norm_num [raceSmall] :
      0 ≤ 38 * (raceSmall : ℝ)) (show (t : ℝ) ≤ 1 from ht)) le_rfl)

theorem race_path_input (t : ℝ) :
    G.realization.path.input t = raceInput switched t.toNNReal := by
  rw [G.realization.input]
  rfl

theorem race_path_pulse (t : ℝ) :
    G.realization.path.pulse t =
      (raceExperiment hB hnull hn hf bar switched).observed.rawMode t.toNNReal ω () :=
  G.realization.mode t

theorem race_target_error (t : ℝ) (ht : t ∈ Icc 0 1) (i : Fin 3) :
    |G.realization.path.target i t - normalizedTarget 1 (1/10)
      (fun j ↦ raceInput switched t.toNNReal j + f * G.realization.path.pulse t j) i| ≤
      raceQ f switched := by
  let s := G.realization.path.state t
  let u := raceInput switched t.toNNReal
  let q := G.realization.path.pulse t
  have hb : RaceBox raceInitial.val s := G.box_real (t := 1) le_rfl le_top ht
  have hu := raceInput_region switched t.toNNReal
  have hq (j) : q j ∈ ({0,1} : Set ℝ) := G.realization.path.pulse_mem t j
  have hq0 (j) : 0 ≤ q j := by rcases hq j with hh | hh <;> simp_all
  have hw (j k) : |mindRelation s j k| ≤ raceEW f switched := by
    rw [show s = (raceExperiment hB hnull hn hf bar switched).observed.path () t.toNNReal ω
      from G.realization.state t]
    exact race_relation G _ (Real.toNNReal_le_iff_le_coe.mpr ht.2) j k
  have hp (j) : |∑ k, mindRelation s j k * mindActivity s k| ≤ 3 * raceEW f switched := by
    calc
      _ ≤ ∑ k, |mindRelation s j k * mindActivity s k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin 3, raceEW f switched := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, abs_of_nonneg (hb.1 k).1]
        exact (mul_le_mul_of_nonneg_right (hw j k) (hb.1 k).1).trans
          (mul_le_of_le_one_right (by
            dsimp [raceEW]; have := raceWriterBudget_nonneg hf switched; positivity) (hb.1 k).2)
      _ = _ := by simp
  have he (j) :
      |assembledInputs (raceMind noise f bar).drift u q s j - (u j + f*q j)| ≤
        2 * (raceSmall : ℝ) * (raceInputCap switched+f) +
          (raceSmall : ℝ) + 3 * raceEW f switched := by
    have hd := raceDrive_error hf.le (hu.1 j).2 (hu.1 j).1 (hq j) (mindValue s j)
    have hr : |(raceSmall : ℝ) * mindTrace s j ()| ≤ (raceSmall : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by norm_num [raceSmall]), abs_of_nonneg (hb.2.1 j ()).1]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb.2.1 j ()).2
        (by norm_num [raceSmall] : 0 ≤ (raceSmall : ℝ))
    have hn : 0 ≤ u j + f*q j := by have := (hu.1 j).1; have := hq0 j; positivity
    unfold assembledInputs rawInput
    change |(raceMind noise f bar).transform.ψ
      ((raceMind noise f bar).drive (u j) (q j) (mindValue s j) +
        (raceMind noise f bar).residue (mindTrace s j) +
          ∑ k, mindRelation s j k * mindActivity s k) - (u j+f*q j)| ≤ _
    rw [race_residue]
    change |max (raceDrive raceSmall f (u j) (q j) (mindValue s j) +
      (raceSmall : ℝ) * mindTrace s j () +
        ∑ k, mindRelation s j k * mindActivity s k) 0 - (u j+f*q j)| ≤ _
    calc
      _ = |max (raceDrive raceSmall f (u j) (q j) (mindValue s j) +
          (raceSmall : ℝ) * mindTrace s j () +
            ∑ k, mindRelation s j k * mindActivity s k) 0 - max (u j+f*q j) 0| := by
              rw [max_eq_left hn]
      _ ≤ |(raceDrive raceSmall f (u j) (q j) (mindValue s j) +
          (raceSmall : ℝ) * mindTrace s j () +
            ∑ k, mindRelation s j k * mindActivity s k) - (u j+f*q j)| :=
              abs_max_sub_max_le_abs _ _ 0
      _ = |(raceDrive raceSmall f (u j) (q j) (mindValue s j) - (u j+f*q j)) +
          (raceSmall : ℝ) * mindTrace s j () +
            ∑ k, mindRelation s j k * mindActivity s k| := by
              congr 1
              ring
      _ ≤ _ := ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
        (add_le_add (add_le_add hd hr) (hp j))
  have hl := normalizedTarget_lipschitz (g := (1/10 : ℝ)) (by norm_num : (0:ℝ)<1)
    (assembledInputs (raceMind noise f bar).drift u q s) (fun j ↦ u j+f*q j)
    (fun j ↦ (raceMind noise f bar).transform.nonneg _)
    (fun j ↦ by have := (hu.1 j).1; have := hq0 j; positivity) i
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ he j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hdata := G.realization.data
  change G.realization.path.data = (raceMind noise f bar).drift at hdata
  unfold SharpPath.target
  rw [hdata, race_path_input G]
  rw [show (raceMind noise f bar).drift.activity.σ = 1 from (race_activity noise f bar).2.1,
    show (raceMind noise f bar).drift.activity.g = 1/10 from (race_activity noise f bar).2.2]
  simpa only [one_div_one, one_mul, s, u, q, raceQ] using hl.trans (by simpa using hs)

theorem race_activity_twoStage {a b F t : ℝ} (hF : 0 ≤ F) (ht : t ∈ Icc 0 1)
    (i : Fin 3)
    (hbefore : ∀ s ∈ Ioo 0 (min t F), normalizedTarget 1 (1 / 10)
      (fun j ↦ raceInput switched s.toNNReal j + f * G.realization.path.pulse s j) i = a)
    (hafter : ∀ s ∈ Ioo (min t F) t, normalizedTarget 1 (1 / 10)
      (fun j ↦ raceInput switched s.toNNReal j + f * G.realization.path.pulse s j) i = b) :
    |mindActivity ((raceExperiment hB hnull hn hf bar switched).observed.path () t.toNNReal ω) i -
      twoStage 1 a b F t| ≤ raceError f switched := by
  have he := twoStage_error (by norm_num : (0:ℝ)<1) hF ht.1 (raceQ_nonneg hf switched)
    (G.realization.path.target_integrable i ht.1)
    (fun s hs ↦ by
      have hh := race_target_error G s ⟨hs.1.le, (hs.2.trans_le (min_le_left _ _)).le.trans ht.2⟩ i
      rwa [hbefore s hs] at hh)
    (fun s hs ↦ by
      have hh := race_target_error G s ⟨(le_min ht.1 hF).trans hs.1.le, hs.2.le.trans ht.2⟩ i
      rwa [hafter s hs] at hh)
  have ha := G.realization.path.activity_near_targetConv i
    (fun s hs ↦ G.noise _ s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht.2)) le_top)
    t ⟨ht.1, le_rfl⟩
  have hd := G.realization.data
  change G.realization.path.data = (raceMind noise f bar).drift at hd
  have hstart : mindActivity (G.realization.path.state 0) i = 0 := by
    rw [G.realization.state, Real.toNNReal_zero, race_start G]
    rfl
  unfold SharpPath.targetConv at ha
  rw [hd, show (raceMind noise f bar).drift.activity.ν = 1 from (race_activity noise f bar).1,
    hstart, G.realization.state] at ha
  exact (abs_sub_le _ _ _).trans ((add_le_add ha he).trans_eq (by
    change 2 * (1/1000000 : ℝ) + raceQ f switched = raceError f switched
    unfold raceError
    ring))

end
end MindFormal.A630TwoRaces
