import MindFormal.Example.A617Judgment.EpisodeFamily
import MindFormal.Example.A595Carried.SourceGain
import MindFormal.Example.A595Trade.Functions

set_option linter.style.header false
set_option linter.style.whitespace false

/-! LM1.7's live primitives. The second value uses the neutral family's
unused trace-source channel. All nontrace coordinates therefore retain
independent positive original innovations on the same finite ground. -/
namespace MindFormal.A695LogicPaper.Live
noncomputable section
open Set A617Judgment.EpisodeFamily
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev LiveCoord (N : ℕ) := CoordinateIndex (Fin N) 2 Unit Unit

variable {N : ℕ}

def delivery : (Fin N → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun u b := (if b=0 then 1 else 2)*(∑ i, u i)
  map_add' u v := by ext b; simp [Finset.sum_add_distrib,mul_add]
  map_smul' a u := by
    ext b
    change (if b=0 then 1 else 2)*(∑ i,a*u i) = a*((if b=0 then 1 else 2)*(∑ i,u i))
    rw [← Finset.mul_sum]
    ring

def page (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α) :
    PageFamily.Parameters N where
  activity := P.activity
  a := ε
  m := P.m
  s := 1
  rate := P.rate
  β := P.β
  awareness := α
  attention := α/2
  action := α/2
  pause := fun _ ↦ 1/8
  outputs := fun _ ↦ true
  saturated := false
  κ := delivery
  a_pos := hε
  m_pos := P.m_pos
  s_pos := by norm_num
  rate_pos := P.rate_pos
  β_pos := P.β_pos
  β_lt_one := P.β_lt_one
  awareness_nonneg := hα.le
  attention_nonneg := by positivity
  action_nonneg := by positivity
  pause_pos := fun _ ↦ by norm_num
  κ_nonnegative := by
    intro u hu b
    change 0 ≤ (if b=0 then 1 else 2)*(∑ i,u i)
    exact mul_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun i _ ↦ hu i)

def liveSource : LiveCoord N → Coord N
  | .inl ij => .inl ij
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr (.inl (i,b,t))) =>
      if b=0 then .inr (.inr (.inl (i,0,t))) else .inr (.inr (.inr (i,())))
  | .inr (.inr (.inr il)) => .inr (.inr (.inr il))

def liveScale (P : Parameters) : LiveCoord N → ℝ
  | .inl _ => P.sW
  | .inr (.inl _) => P.sx
  | .inr (.inr (.inl _)) => P.sv
  | .inr (.inr (.inr _)) => 0

def liveMatrix (P : Parameters) (c : LiveCoord N) (j : Coord N) : ℝ :=
  if j=liveSource c then liveScale P c else 0

def liveDrive (ε u q : ℝ) (v : PageFamily.Values) : ℝ :=
  PageFamily.drive (ε/2) u q v+(ε/2)*q

theorem liveDrive_formula (ε u q : ℝ) (v : PageFamily.Values) :
    liveDrive ε u q v = u+ε*q+(ε/2)*Saturation.ratio u*
      (Saturation.magnitude (v 0 ())+Saturation.magnitude (v 1 ())) := by
  dsimp [liveDrive,PageFamily.drive]
  ring

private theorem balls_of_extension {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [PseudoMetricSpace F] {f g : E → F} {S : Set E}
    (hg : LocallyLipschitz g) (he : EqOn f g S) : LipschitzOnBalls f S := by
  intro R hR
  obtain ⟨K,hK⟩ := lipschitzOnBalls_of_locallyLipschitz hg S R hR
  refine ⟨K,LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [he hx.1,he hy.1]
  exact hK.dist_le_mul x hx y hy

def liveDriveExtension (ε : ℝ) (z : ℝ × ℝ × PageFamily.Values) : ℝ :=
  z.1+ε*z.2.1+(ε/2)*Saturation.ratio (max z.1 0)*
    (Saturation.magnitude (z.2.2 0 ())+Saturation.magnitude (z.2.2 1 ()))

theorem liveDrive_extension (ε : ℝ) : LocallyLipschitz (liveDriveExtension ε) := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × PageFamily.Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × PageFamily.Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × ℝ × PageFamily.Values ↦
      Saturation.magnitude (z.2.2 b ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
        (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  exact (hu.add (localLipschitz_real_mul (LocallyLipschitz.const ε) hq)).add
    (localLipschitz_real_mul
      (localLipschitz_real_mul (LocallyLipschitz.const (ε/2))
        (A595Trade.Exclusion.ratio_extension.comp hu)) ((hv 0).add (hv 1)))

theorem liveDrive_regular (ε : ℝ) : LipschitzOnBalls
    (fun z : ℝ × ℝ × PageFamily.Values ↦ liveDrive ε z.1 z.2.1 z.2.2)
    {z | 0 ≤ z.1 ∧ z.2.1 ∈ ({0,1} : Set ℝ)} := by
  apply balls_of_extension (liveDrive_extension ε)
  intro z hz
  dsimp only
  rw [liveDrive_formula]
  simp only [liveDriveExtension,max_eq_left hz.1]

theorem liveDrive_branch (ε q : ℝ) : LipschitzOnBalls
    (fun z : ℝ × PageFamily.Values ↦ liveDrive ε z.1 q z.2) {z | 0 ≤ z.1} := by
  apply balls_of_extension ((liveDrive_extension ε).comp
    (LipschitzWith.prod_fst.locallyLipschitz.prodMk
      ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz)))
  intro z hz
  dsimp only [Function.comp_def]
  rw [liveDrive_formula]
  simp only [liveDriveExtension,max_eq_left (show 0 ≤ z.1 from hz)]

theorem liveDrive_bounds {ε u q : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u)
    (hq : q ∈ ({0,1} : Set ℝ)) (v : PageFamily.Values) :
    u ≤ liveDrive ε u q v ∧ liveDrive ε u q v ≤ u+2*ε := by
  have h := PageFamily.drive_bounds (a:=ε/2)
    (div_nonneg hε (by norm_num : (0:ℝ) ≤ 2)) hu hq v
  have hqb : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | h <;> simp_all
  have hl := mul_nonneg (div_nonneg hε (by norm_num : (0:ℝ) ≤ 2)) hqb.1
  have hh := mul_le_mul_of_nonneg_left hqb.2
    (div_nonneg hε (by norm_num : (0:ℝ) ≤ 2))
  dsimp [liveDrive]
  constructor <;> linarith

def primitive (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α) :
    EquationInstance N 2 Unit Unit (Coord N) :=
  { PageFamily.mind (page (N := N) P ε α hε hα) with
    drive := liveDrive ε
    residue := fun _ ↦ 0
    amplitude := fun _ ↦ liveMatrix P }

theorem primitive_admission (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α) :
    InstanceAdmission (primitive (N := N) P ε α hε hα) := by
  have A := PageFamily.admission (page (N := N) P ε α hε hα)
  have hres : LipschitzOnBalls (fun _ : Unit → ℝ ↦ (0:ℝ)) {r | 0 ≤ r} :=
    fun _ _ ↦ ⟨0,(LipschitzWith.const 0).lipschitzOnWith⟩
  have growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ u,0 ≤ u → ∀ q ∈ ({0,1}:Set ℝ),∀ v,
      |liveDrive ε u q v| ≤ K*(1+u+‖v‖) := by
    refine ⟨1+2*ε,by positivity,fun u hu q hq v ↦ ?_⟩
    have hb := liveDrive_bounds hε.le hu hq v
    rw [abs_of_nonneg (hu.trans hb.1)]
    nlinarith [norm_nonneg v,mul_nonneg hε.le hu,mul_nonneg hε.le (norm_nonneg v)]
  refine { A with
    regular := { A.regular with
      drive := fun q _ ↦ liveDrive_branch ε q
      residue := hres
      drive_growth := growth }
    drive_bounded_lipschitz := liveDrive_regular ε
    residue_growth := ⟨0,le_rfl,fun _ _ ↦ by simp [primitive]⟩
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (liveDrive_bounds hε.le hu hq v).1
    drive_input_monotone := ?_
    drive_attended := ?_
    drive_magnitude_monotone := ?_
    drive_magnitude_bounded := ?_
    drive_zero := ?_
    amplitude_lipschitz := fun _ _ ↦ ⟨0,(LipschitzWith.const _).lipschitzOnWith⟩
    amplitude_growth := primitiveGrowth_of_lipschitz (LipschitzWith.const _) _
    activity_amplitude_bounded := ?_
    activity_noise_present := ?_
    relation_noise_present := ?_
    value_noise_present := ?_
    trace_noise_zero := ?_ }
  · intro q hq v u hu w hw huw
    exact add_le_add (PageFamily.drive_input_mono (a:=ε/2) (by positivity) q v hu hw huw) le_rfl
  · intro u hu v
    change liveDrive ε u 0 v < liveDrive ε u 1 v
    rw [liveDrive_formula,liveDrive_formula]
    linarith
  · intro u hu q hq v w hvw
    exact add_le_add (PageFamily.drive_magnitude_mono (a:=ε/2) (by positivity) hu q v w hvw) le_rfl
  · intro u hu q hq v b t
    have hall (w : PageFamily.Values) : |(primitive (N := N) P ε α hε hα).drive u q w| ≤ u+2*ε := by
      have h := liveDrive_bounds hε.le hu hq w
      change |liveDrive ε u q w| ≤ _
      rw [abs_of_nonneg (hu.trans h.1)]
      exact h.2
    exact ⟨u+2*ε,fun _ ↦ hall _⟩
  · intro v
    simp [primitive,liveDrive,PageFamily.drive,Saturation.ratio]
  · refine ⟨P.sx,fun z hz i ↦ (pi_norm_le_iff_of_nonneg P.sx_pos.le).mpr fun j ↦ ?_⟩
    change ‖if j=.inr (.inl i) then P.sx else 0‖ ≤ P.sx
    split_ifs <;> simp [abs_of_pos P.sx_pos,P.sx_pos.le]
  · intro z hz i he
    have hh := congrFun he (.inr (.inl i))
    simp only [primitive,liveMatrix,liveSource,liveScale,ite_true,Pi.zero_apply] at hh
    exact P.sx_pos.ne' hh
  · intro z hz i j he
    have hh := congrFun he (.inl (i,j))
    have hs : P.sW = 0 := by simpa [primitive,liveMatrix,liveSource,liveScale] using hh
    exact P.sW_pos.ne' hs
  · intro z hz i t he
    have hh := congrFun (congrFun he 0) (.inr (.inr (.inl (i,0,t))))
    have hs : P.sv = 0 := by simpa [primitive,liveMatrix,liveSource,liveScale] using hh
    exact P.sv_pos.ne' hs
  · intro z i l j
    simp only [primitive,liveMatrix,liveScale,ite_self]

def liveMind (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α) :
    EquationInstance N 2 Unit Unit (Coord N) :=
  A595Carried.Source.withGain (primitive (N := N) P ε α hε hα) (P.m*(1-ε)) (P.m*ε)

theorem live_admission (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hα : 0 < α) : InstanceAdmission (liveMind (N := N) P ε α hε hα) :=
  A595Carried.Source.withGain_admitted _ (primitive_admission (N := N) P ε α hε hα)
    (mul_nonneg P.m_pos.le (by linarith)) (mul_pos P.m_pos hε)

theorem live_gain_formula (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α)
    (z : Unit → Fin 2 → ℝ) :
    (liveMind (N := N) P ε α hε hα).gain z = P.m*(1+ε*Saturation.ratio (z () 0+z () 1)) := by
  dsimp [liveMind,A595Carried.Source.withGain,PageFamily.gain]
  ring

def liveConstant (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α) :
    ConstantInstanceNoise (liveMind (N := N) P ε α hε hα) := ⟨liveMatrix P,fun _ ↦ rfl⟩

end
end MindFormal.A695LogicPaper.Live
