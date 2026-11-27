import MindFormal.Example.UnconfinedLearning.Analytic
import MindFormal.Equations.RationalMind
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Exact J15 primitives. This module proves admission; it deliberately has
no clause tag until the native history and finite read have been constructed. -/
namespace MindFormal.A617Judgment.FiveContent
noncomputable section
open Set
open scoped NNReal BigOperators

abbrev Values := Fin 2 → Unit → ℝ
abbrev Noise := (Fin 5 × Fin 5) ⊕ (Fin 5 ⊕ (Fin 5 × Fin 2 × Unit))
abbrev Coord := CoordinateIndex (Fin 5) 2 Unit Unit

def coordinate : Noise → Coord
  | .inl ij => .inl ij
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr ibt) => .inr (.inr (.inl ibt))

def drive (u q : ℝ) (v : Values) : ℝ :=
  u+q/1000+(u/(1+u))/1000*∑ b, UnconfinedLearning.squareSat (v b ())

def gain (z : Unit → Fin 2 → ℝ) : ℝ :=
  (1+(1/2:ℝ)*∑ b, Saturation.magnitude (z () b))/1000

theorem drive_bounds {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ ({0, 1} : Set ℝ))
    (v : Values) : u ≤ drive u q v ∧ drive u q v ≤ u+3/1000 := by
  have hr := Saturation.ratio_bounds hu
  have h0 := UnconfinedLearning.squareSat_bounds (v 0 ())
  have h1 := UnconfinedLearning.squareSat_bounds (v 1 ())
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | hq <;> simp_all
  change 0 ≤ u/(1+u) ∧ u/(1+u) < 1 at hr
  simp only [drive, Fin.sum_univ_two]
  constructor
  · have hs : 0 ≤ (u/(1+u))/1000 *
        (UnconfinedLearning.squareSat (v 0 ())+UnconfinedLearning.squareSat (v 1 ())) :=
      mul_nonneg (by positivity) (add_nonneg h0.1 h1.1)
    linarith
  · nlinarith [mul_le_mul (show u/(1+u) ≤ 1 from hr.2.le)
      (show UnconfinedLearning.squareSat (v 0 ())+
        UnconfinedLearning.squareSat (v 1 ()) ≤ 2 by linarith)
      (by linarith : 0 ≤ UnconfinedLearning.squareSat (v 0 ()) +
        UnconfinedLearning.squareSat (v 1 ()))
      (by norm_num : (0:ℝ) ≤ 1)]

theorem drive_regular : LipschitzOnBalls
    (fun z : ℝ × ℝ × Values ↦ drive z.1 z.2.1 z.2.2)
    {z | 0 ≤ z.1 ∧ z.2.1 ∈ ({0, 1} : Set ℝ)} := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦
      UnconfinedLearning.squareSat (z.2.2 b ())) :=
    UnconfinedLearning.squareSat_regular.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
        (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  apply UnconfinedLearning.physical_balls_of_extension
    ((hu.add (localLipschitz_real_mul hq (LocallyLipschitz.const (1000:ℝ)⁻¹))).add
      (localLipschitz_real_mul
        (localLipschitz_real_mul (UnconfinedLearning.ratio_positive_regular.comp hu)
          (LocallyLipschitz.const (1000:ℝ)⁻¹)) ((hv 0).add (hv 1))))
  intro z hz
  simp only [drive, Fin.sum_univ_two, div_eq_mul_inv, Function.comp_def, max_eq_left hz.1]

theorem drive_branch_regular (q : ℝ) : LipschitzOnBalls
    (fun z : ℝ × Values ↦ drive z.1 q z.2) {z | 0 ≤ z.1} := by
  have hu : LocallyLipschitz (fun z : ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × Values ↦
      UnconfinedLearning.squareSat (z.2 b ())) :=
    UnconfinedLearning.squareSat_regular.comp
      ((LipschitzWith.eval ()).comp
        ((LipschitzWith.eval b).comp LipschitzWith.prod_snd)).locallyLipschitz
  apply UnconfinedLearning.physical_balls_of_extension
    ((hu.add (LocallyLipschitz.const (q/1000))).add
      (localLipschitz_real_mul
        (localLipschitz_real_mul (UnconfinedLearning.ratio_positive_regular.comp hu)
          (LocallyLipschitz.const (1000:ℝ)⁻¹)) ((hv 0).add (hv 1))))
  intro z hz
  simp only [drive, Fin.sum_univ_two, div_eq_mul_inv, Function.comp_def,
    max_eq_left (show 0 ≤ z.1 from hz)]

theorem drive_input_mono (q : ℝ) (v : Values) :
    MonotoneOn (fun u ↦ drive u q v) (Ici 0) := by
  intro u hu w hw huw
  have hr := Saturation.ratio_strictMono.monotoneOn hu hw huw
  have hs : 0 ≤ ∑ b, UnconfinedLearning.squareSat (v b ()) :=
    Finset.sum_nonneg fun b _ ↦ (UnconfinedLearning.squareSat_bounds _).1
  exact add_le_add (add_le_add huw le_rfl)
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr (by norm_num)) hs)

theorem drive_magnitude {u q : ℝ} (hu : 0 ≤ u) (v w : Values)
    (h : ∀ b t, |v b t| ≤ |w b t|) : drive u q v ≤ drive u q w := by
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun b _ ↦ UnconfinedLearning.squareSat_abs_mono (h b ()))
    (by positivity : 0 ≤ (u/(1+u))/1000))

theorem drive_focus (u : ℝ) (v : Values) : drive u 0 v < drive u 1 v := by
  dsimp [drive]
  linarith

theorem gain_bounds (z : Unit → Fin 2 → ℝ) :
    (1/1000:ℝ) ≤ gain z ∧ gain z < 1/500 := by
  have h0 := Saturation.ratio_bounds (abs_nonneg (z () 0))
  have h1 := Saturation.ratio_bounds (abs_nonneg (z () 1))
  change 0 ≤ Saturation.magnitude (z () 0) ∧ Saturation.magnitude (z () 0) < 1 at h0
  change 0 ≤ Saturation.magnitude (z () 1) ∧ Saturation.magnitude (z () 1) < 1 at h1
  simp only [gain, Fin.sum_univ_two]
  constructor <;> linarith

theorem gain_regular : LipschitzOnBalls gain {z | 0 ≤ z} := by
  have hv (b : Fin 2) : LocallyLipschitz (fun z : Unit → Fin 2 → ℝ ↦
      Saturation.magnitude (z () b)) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval b).comp (LipschitzWith.eval ())).locallyLipschitz
  have hg : LocallyLipschitz gain := by
    convert (localLipschitz_real_mul ((LocallyLipschitz.const 1).add
      (localLipschitz_real_mul (LocallyLipschitz.const (1/2)) ((hv 0).add (hv 1))))
      (LocallyLipschitz.const (1000:ℝ)⁻¹)) using 1
    funext z
    simp only [gain, Fin.sum_univ_two, div_eq_mul_inv]
  exact lipschitzOnBalls_of_locallyLipschitz hg _

theorem gain_monotone : MonotoneOn gain {z | 0 ≤ z} := by
  intro z hz w hw hzw
  have hs : (∑ b, Saturation.magnitude (z () b)) ≤ ∑ b, Saturation.magnitude (w () b) := by
    apply Finset.sum_le_sum
    intro b _
    change Saturation.ratio |z () b| ≤ Saturation.ratio |w () b|
    rw [abs_of_nonneg (hz () b), abs_of_nonneg (hw () b)]
    exact Saturation.ratio_strictMono.monotoneOn (hz () b) (hw () b) (hzw () b)
  dsimp only [gain]
  linarith

/-- Forty independent original source coordinates; D4 has no source. -/
def data : RationalMind 5 2 Unit Unit Noise where
  horizons := [()]
  rates := [()]
  ν := 10
  σ := 1
  g := 1/100
  β := 1/2
  η := fun b ↦ (b.val+1)/100
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1/1000
  residue := fun _ ↦ 1/1000
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if i.val = b.val+2 then 1 else 0
  response := fun b c ↦ if b=c then 1 else 0
  gainFloor := 1/1000
  gainWeight := fun _ _ ↦ 1/2000
  gainCap := 1
  sensed := Finset.univ
  primary := {2,3}
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun i ↦ i=4
  awarenessBar := 0
  attentionBar := 0
  actionBar := 0
  pause := fun c ↦ if c then 1/5 else 1/4
  loading := fun c j ↦ if c=coordinate j then 1 else 0
  start := fun _ ↦ 0
  schedule := []

set_option maxHeartbeats 800000 in
-- The finite kernel check covers forty original rows and all five contents.
theorem data_admissible : data.Admissible := by
  constructor <;> decide +kernel

def mind : EquationInstance 5 2 Unit Unit Noise :=
  {data.toInstance data_admissible (1/1000000) with drive := drive, gain := gain}

theorem regular : PresenceIndependentRegularity mind.drift := by
  let A := data.admission data_admissible (by norm_num : (0:ℝ)<1/1000000)
  refine {A.regular with
    drive := fun q _ ↦ drive_branch_regular q
    gain := gain_regular
    drive_growth := ?_
    gain_bound := ?_}
  · refine ⟨1, by norm_num, fun u hu q hq v ↦ ?_⟩
    change |drive u q v| ≤ _
    rw [abs_of_nonneg (hu.trans (drive_bounds hu hq v).1)]
    have hb := (drive_bounds hu hq v).2
    nlinarith [norm_nonneg v]
  · refine ⟨1/500, by norm_num, fun z _ ↦ ?_⟩
    change |gain z| ≤ _
    rw [abs_of_nonneg (by have h := (gain_bounds z).1; linarith : 0 ≤ gain z)]
    exact (gain_bounds z).2.le

theorem admitted : InstanceAdmission mind := by
  let A := data.admission data_admissible (by norm_num : (0:ℝ)<1/1000000)
  refine {A with
    regular := regular
    drive_bounded_lipschitz := drive_regular
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (drive_bounds hu hq v).1
    drive_input_monotone := fun q _ v ↦ drive_input_mono q v
    drive_attended := fun u _ v ↦ drive_focus u v
    drive_magnitude_monotone := fun u hu q _ v w h ↦ drive_magnitude hu v w h
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by norm_num [mind,drive]
    gain_positive := fun z _ ↦ by have h := (gain_bounds z).1; change 0 < gain z; linarith
    gain_monotone := gain_monotone}
  intro u hu q hq v b t
  refine ⟨u+3/1000, fun r ↦ ?_⟩
  change |drive u q _| ≤ _
  rw [abs_of_nonneg (hu.trans (drive_bounds hu hq _).1)]
  exact (drive_bounds hu hq _).2

/-- Strict surprise growth at both positive coordinates strictly raises M. -/
theorem gain_strict {z w : Unit → Fin 2 → ℝ} (hz : 0 ≤ z)
    (hzw : ∀ b, z () b < w () b) : gain z < gain w := by
  have hw (b) : 0 ≤ w () b := (hz () b).trans (hzw b).le
  have h b := Saturation.ratio_strictMono (hz () b) (hw b) (hzw b)
  dsimp only [gain]
  simp only [Fin.sum_univ_two, Saturation.magnitude, abs_of_nonneg (hz () 0),
    abs_of_nonneg (hz () 1), abs_of_nonneg (hw 0), abs_of_nonneg (hw 1)]
  linarith [h 0, h 1]

end
end MindFormal.A617Judgment.FiveContent
