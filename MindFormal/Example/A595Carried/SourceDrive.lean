import MindFormal.Example.PageFamily

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Source
noncomputable section
open Set
open scoped NNReal
abbrev Values := PageFamily.Values

/-- The printed RC9/RC10 drives: the focus coefficient and the input/focus
arguments of the capped value term vary between their declared instances. -/
def drive (f a k l u q : ℝ) (v : Values) : ℝ :=
  u+f*q+a*min (k*u+l*q) 1*
    (Saturation.magnitude (v 0 ())+Saturation.magnitude (v 1 ()))

theorem drive_joint (f a k l : ℝ) : LocallyLipschitz
    (fun z : ℝ × ℝ × Values ↦ drive f a k l z.1 z.2.1 z.2.2) := by
  have hu : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hv (b : Fin 2) : LocallyLipschitz (fun z : ℝ × ℝ × Values ↦
      Saturation.magnitude (z.2.2 b ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
        (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  exact (hu.add (localLipschitz_real_mul (LocallyLipschitz.const f) hq)).add
    (localLipschitz_real_mul
      (localLipschitz_real_mul (LocallyLipschitz.const a)
        (((localLipschitz_real_mul (LocallyLipschitz.const k) hu).add
          (localLipschitz_real_mul (LocallyLipschitz.const l) hq)).min_const 1))
      ((hv 0).add (hv 1)))

theorem drive_branch (f a k l q : ℝ) : LocallyLipschitz
    (fun z : ℝ × Values ↦ drive f a k l z.1 q z.2) := by
  exact (drive_joint f a k l).comp
    (LipschitzWith.prod_fst.locallyLipschitz.prodMk
      ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz))

theorem drive_bounds {f a k l u q : ℝ} (hf : 0 ≤ f) (ha : 0 ≤ a)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hu : 0 ≤ u) (hq : q ∈ ({0,1} : Set ℝ))
    (v : Values) : u ≤ drive f a k l u q v ∧ drive f a k l u q v ≤ u+f+2*a := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | hq <;> simp_all
  have hm0 : 0 ≤ min (k*u+l*q) 1 :=
    le_min (add_nonneg (mul_nonneg hk hu) (mul_nonneg hl hq'.1)) (by norm_num)
  have hm1 := min_le_right (k*u+l*q) (1:ℝ)
  have hv := PageFamily.value_bounds v
  have hprod := mul_le_mul hm1 hv.2.le hv.1 (by norm_num : (0:ℝ) ≤ 1)
  have hp0 := mul_nonneg hm0 hv.1
  have hpa := mul_le_mul_of_nonneg_left hprod ha
  have hqf := mul_le_mul_of_nonneg_left hq'.2 hf
  dsimp only [drive]
  constructor <;> nlinarith

theorem drive_input_mono {f a k l : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k)
    (q : ℝ) (v : Values) : MonotoneOn (fun u ↦ drive f a k l u q v) (Ici 0) := by
  intro u _ w _ huw
  have hm : min (k*u+l*q) 1 ≤ min (k*w+l*q) 1 :=
    min_le_min (add_le_add (mul_le_mul_of_nonneg_left huw hk) le_rfl) (le_refl (1:ℝ))
  have hh := mul_le_mul_of_nonneg_left hm (mul_nonneg ha (PageFamily.value_bounds v).1)
  dsimp only [drive]
  nlinarith

theorem drive_focus {f a k l u : ℝ} (hf : 0 < f) (ha : 0 ≤ a) (hl : 0 ≤ l)
    (v : Values) : drive f a k l u 0 v < drive f a k l u 1 v := by
  have hm : min (k*u+l*0) 1 ≤ min (k*u+l*1) 1 :=
    min_le_min (by linarith) le_rfl
  have hh := mul_le_mul_of_nonneg_left hm (mul_nonneg ha (PageFamily.value_bounds v).1)
  dsimp only [drive]
  nlinarith

theorem drive_magnitude {f a k l u q : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (hq : q ∈ ({0,1} : Set ℝ)) (v w : Values)
    (h : ∀ b t, |v b t| ≤ |w b t|) : drive f a k l u q v ≤ drive f a k l u q w := by
  have hq0 : 0 ≤ q := by rcases hq with rfl | hq <;> simp_all
  have hm0 : 0 ≤ min (k*u+l*q) 1 := le_min (by positivity) (by norm_num)
  have hv (b) := Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v b ()))
    (abs_nonneg (w b ())) (h b ())
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (hv 0) (hv 1))
    (mul_nonneg ha hm0))

theorem drive_zero (f a k l : ℝ) (v : Values) : drive f a k l 0 0 v=0 := by
  norm_num [drive]

/-- Changing primitive drive coefficients changes no other equation or
source catalogue. All admission fields for this source formula are proved. -/
def withDrive {N : ℕ} {J : Type*} (I : EquationInstance N 2 Unit Unit J)
    (f a k l : ℝ) : EquationInstance N 2 Unit Unit J :=
  {I with drive := drive f a k l}

theorem withDrive_admitted {N : ℕ} {J : Type*} [Fintype J]
    (I : EquationInstance N 2 Unit Unit J) (A : InstanceAdmission I)
    {f a k l : ℝ} (hf : 0 < f) (ha : 0 ≤ a) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    InstanceAdmission (withDrive I f a k l) := by
  have growth : ∃ C : ℝ,0 ≤ C ∧ ∀ u,0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ),∀ v,
      |drive f a k l u q v| ≤ C*(1+u+‖v‖) := by
    refine ⟨1+f+2*a,by positivity,fun u hu q hq v ↦ ?_⟩
    have hb := drive_bounds hf.le ha hk hl hu hq v
    rw [abs_of_nonneg (hu.trans hb.1)]
    nlinarith [norm_nonneg v,mul_nonneg (by positivity : 0 ≤ f+2*a) hu,
      mul_nonneg (by positivity : 0 ≤ f+2*a) (norm_nonneg v)]
  refine {A with
    regular := {A.regular with
      drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz (drive_branch f a k l q) _
      drive_growth := growth}
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz (drive_joint f a k l) _
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (drive_bounds hf.le ha hk hl hu hq v).1
    drive_input_monotone := fun q _ v ↦ drive_input_mono ha hk q v
    drive_attended := fun _ _ v ↦ drive_focus hf ha hl v
    drive_magnitude_monotone := fun _ hu _ hq v w h ↦ drive_magnitude ha hk hl hu hq v w h
    drive_magnitude_bounded := ?_
    drive_zero := drive_zero f a k l}
  intro u hu q hq v b t
  have hb (w : Values) : |drive f a k l u q w| ≤ u+f+2*a := by
    have h := drive_bounds hf.le ha hk hl hu hq w
    rw [abs_of_nonneg (hu.trans h.1)]
    exact h.2
  exact ⟨u+f+2*a,fun _ ↦ hb _⟩

end
end MindFormal.A595Carried.Source
