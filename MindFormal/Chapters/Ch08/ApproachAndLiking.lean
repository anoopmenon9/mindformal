import MindFormal.Chapters.Ch08.ValueTransfer
import MindFormal.Chapters.Ch04.ValueWrites
import MindFormal.Chapters.Ch08.SurpriseRace
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! VI5: full moving targets bound approach, while a different value read
retains liking. All native slots are excluded by qualification, without
preventing the other actions from returning inputs. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology
namespace ApproachAndLiking

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- A calibrated hedonic projection at its declared horizon. -/
def liking (s : MindState (Fin N) n T Λ) (i : Fin N) (a : T) (ell : Fin n → ℝ) : ℝ :=
  ∑ b, ell b * mindValue s i b a

theorem liking_error (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (hz : z ∈ C.good)
    (i : Fin N) (a : T) (ell : Fin n → ℝ) {t : ℝ} (ht : t ∈ Icc 0 (C.horizon : ℝ)) :
    |liking ((C.data.toPhysicalNoiseData.globalData z).state t) i a ell -
      liking (C.refState z t) i a ell| ≤ (∑ b, |ell b|) * C.control.error :=
  read_of_margin ell _ _ (fun _b ↦ learningRun_coordinate_distance C z hz _ t ht)

/-- VI5.2 upper line: bounded full target and bounded continuing value
projection imply a uniform bound on the approach reference score. -/
theorem approach_upper (C : LearningRun Ω N n T Λ J 𝒩)
    (z : Ω) (i : Fin N) (a : T) (ell : Fin n → ℝ)
    {gamma Tcap Lcap : ℝ} (hg : 0 ≤ gamma)
    (h_target : ∀ t ∈ Ioc 0 (C.horizon : ℝ), (C.reference z).target i t ≤ Tcap)
    (h_liking : ∀ t ∈ Icc 0 (C.horizon : ℝ), liking (C.refState z t) i a ell ≤ Lcap) :
    ∀ t ∈ Icc 0 (C.horizon : ℝ),
      C.refAct z i t + gamma * liking (C.refState z t) i a ell ≤
        max (C.refAct z i 0) Tcap + gamma * Lcap := by
  intro t ht
  have hx := learningRun_refAct_upper C z i (t0 := 0) (t := t) (c := Tcap)
    (z0 := C.refAct z i 0) le_rfl ht.1 ht.2 le_rfl
    (fun s hs ↦ h_target s ⟨hs.1,hs.2.trans ht.2⟩)
  have he : Real.exp (-C.data.toPhysicalNoiseData.data.activity.ν * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [ht.1, C.data.toPhysicalNoiseData.data.activity.ν_pos])
  have hp := Real.exp_pos (-C.data.toPhysicalNoiseData.data.activity.ν * t)
  have hc : referenceActivity C.data.toPhysicalNoiseData.data.activity.ν Tcap
      (C.refAct z i 0) (t - 0) ≤ max (C.refAct z i 0) Tcap := by
    unfold referenceActivity
    simp only [sub_zero]
    rcases le_total (C.refAct z i 0) Tcap with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith
  exact add_le_add (hx.trans hc) (mul_le_mul_of_nonneg_left (h_liking t ht) hg)

/-- VI5.2 lower line: the normal arm's complete target and value bounds
give the lower score curve, without holding either of those functions fixed. -/
theorem approach_lower (C : LearningRun Ω N n T Λ J 𝒩)
    (z : Ω) (i : Fin N) (a : T) (ell : Fin n → ℝ)
    {gamma Tmin Lmin : ℝ} (hg : 0 ≤ gamma)
    (h_target : ∀ t ∈ Ioc 0 (C.horizon : ℝ), Tmin ≤ (C.reference z).target i t)
    (h_liking : ∀ t ∈ Icc 0 (C.horizon : ℝ), Lmin ≤ liking (C.refState z t) i a ell) :
    ∀ t ∈ Icc 0 (C.horizon : ℝ),
      referenceActivity C.data.toPhysicalNoiseData.data.activity.ν Tmin (C.refAct z i 0) t +
        gamma * Lmin ≤ C.refAct z i t + gamma * liking (C.refState z t) i a ell := by
  intro t ht
  have hx := learningRun_refAct_lower C z i (t0 := 0) (t := t) (c := Tmin)
    (z0 := C.refAct z i 0) le_rfl ht.1 ht.2 le_rfl
    (fun s hs ↦ h_target s ⟨hs.1,hs.2.trans ht.2⟩)
  simpa only [sub_zero] using
    add_le_add hx (mul_le_mul_of_nonneg_left (h_liking t ht) hg)

/-- The calibrated activity-plus-value score has error (1+gamma*||ell||1)E. -/
theorem score_error (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (hz : z ∈ C.good)
    (i : Fin N) (a : T) (ell : Fin n → ℝ) {gamma : ℝ} (hg : 0 ≤ gamma)
    {t : ℝ} (ht : t ∈ Icc 0 (C.horizon : ℝ)) :
    |(mindActivity ((C.data.toPhysicalNoiseData.globalData z).state t) i +
        gamma * liking ((C.data.toPhysicalNoiseData.globalData z).state t) i a ell) -
      (C.refAct z i t + gamma * liking (C.refState z t) i a ell)| ≤
        (1 + gamma * ∑ b, |ell b|) * C.control.error := by
  have hx := learningRun_coordinate_distance C z hz (.inr (.inl i)) t ht
  have hv := liking_error C z hz i a ell ht
  have hgv : |gamma * (liking ((C.data.toPhysicalNoiseData.globalData z).state t) i a ell -
      liking (C.refState z t) i a ell)| ≤ gamma * ((∑ b, |ell b|) * C.control.error) := by
    rw [abs_mul, abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left hv hg
  have h := (abs_add_le
    (mindActivity ((C.data.toPhysicalNoiseData.globalData z).state t) i - C.refAct z i t)
    (gamma * (liking ((C.data.toPhysicalNoiseData.globalData z).state t) i a ell -
      liking (C.refState z t) i a ell))).trans (add_le_add hx hgv)
  convert h using 1 <;> congr 1 <;> ring

/-- Every actual action search must qualify at its attained time. Thus
the uniform reference target/read margin excludes eating in every slot. -/
theorem excluded (C : StateLearning Ω N n T Λ J) (hC : C.Contained)
    (hu : C.control.εu = 0) (i : Fin N) (a : T) (ell : Fin n → ℝ)
    {gamma Tcap Lcap : ℝ} (hg : 0 ≤ gamma)
    (h_read : ∀ r : NativeReadState n T,
      C.run.data.reads.output r = r.val.1 + gamma * ∑ b, ell b * r.val.2 b a)
    (h_target : ∀ z ∈ C.run.good, ∀ t ∈ Ioc 0 (C.horizon : ℝ),
      (C.reference z).target i t ≤ Tcap)
    (h_liking : ∀ z ∈ C.run.good, ∀ t ∈ Icc 0 (C.horizon : ℝ),
      liking (C.run.refState z t) i a ell ≤ Lcap)
    (margin : ∀ z ∈ C.run.good,
      max (C.run.refAct z i 0) Tcap + gamma * Lcap +
        (1 + gamma * ∑ b, |ell b|) * C.run.control.error < C.run.data.reads.actionBar) :
    MeasurableSet C.run.good ∧
    1 - C.run.control.failure ≤ C.run.data.μ.real C.run.good ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good → C.experiment.OnOwnNoise z C.horizon) ∧
    ∀ z ∈ C.run.good, ∀ k t, ((C.run.schedule z).search k).event ≠ some (t,i) := by
  obtain ⟨hm,hp,ho,_⟩ := C.own_tube hC hu
  refine ⟨hm,hp,ho,fun z hz k t he ↦ ?_⟩
  have ha := ((C.run.schedule z).search k).attained t i he
  have ht : t ∈ Icc 0 (C.horizon : ℝ) :=
    ⟨(mul_nonneg (Nat.cast_nonneg _) (C.run.schedule z).positive_pause.le).trans
      (native_event_time_lower (C.run.schedule z) k t i he),ha.2.1⟩
  have hx := approach_upper C.run z i a ell hg (h_target z hz) (h_liking z hz) t ht
  have hd := (abs_le.mp (score_error C.run z hz i a ell hg ht)).2
  have hbelow : mindActivity ((C.run.data.toPhysicalNoiseData.globalData z).state t) i +
      gamma * liking ((C.run.data.toPhysicalNoiseData.globalData z).state t) i a ell <
        C.run.data.reads.actionBar := by linarith [margin z hz]
  have hguard := ha.2.2
  change 0 ≤ C.run.data.reads.guards false _ i at hguard
  simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, Bool.false_eq_true,
    ite_false] at hguard
  split_ifs at hguard
  · rw [h_read] at hguard
    exact (not_le_of_gt hbelow) (by exact sub_nonneg.mp hguard)
  · norm_num at hguard

/-- VI5.4: two separate moving-bank errors pay once each. This is the
same observation window, and positivity is established in both histories. -/
theorem preserved (D C : StateLearning Ω N n T Λ J)
    (s : Fin N) (a : T) (ell : Fin n → ℝ) (window : Ω → Set ℝ)
    (withinD : ∀ z, window z ⊆ Icc 0 (D.horizon : ℝ))
    (withinC : ∀ z, window z ⊆ Icc 0 (C.horizon : ℝ)) {cutoff tolerance : ℝ}
    (positiveD : ∀ z ∈ D.run.good ∩ C.run.good, ∀ t ∈ window z,
      cutoff + (∑ b, |ell b|) * D.run.control.error < liking (D.run.refState z t) s a ell)
    (positiveC : ∀ z ∈ D.run.good ∩ C.run.good, ∀ t ∈ window z,
      cutoff + (∑ b, |ell b|) * C.run.control.error < liking (C.run.refState z t) s a ell)
    (close : ∀ z ∈ D.run.good ∩ C.run.good, ∀ t ∈ window z,
      |liking (D.run.refState z t) s a ell - liking (C.run.refState z t) s a ell| +
        (∑ b, |ell b|) * D.run.control.error + (∑ b, |ell b|) * C.run.control.error < tolerance) :
    ∀ z ∈ D.run.good ∩ C.run.good, ∀ t ∈ window z,
      cutoff < liking ((D.run.data.toPhysicalNoiseData.globalData z).state t) s a ell ∧
      cutoff < liking ((C.run.data.toPhysicalNoiseData.globalData z).state t) s a ell ∧
      |liking ((D.run.data.toPhysicalNoiseData.globalData z).state t) s a ell -
        liking ((C.run.data.toPhysicalNoiseData.globalData z).state t) s a ell| < tolerance := by
  intro z hz t ht
  have hd := liking_error D.run z hz.1 s a ell (withinD z ht)
  have hc := liking_error C.run z hz.2 s a ell (withinC z ht)
  have hd' := abs_le.mp hd
  have hc' := abs_le.mp hc
  refine ⟨by linarith [positiveD z hz t ht],by linarith [positiveC z hz t ht],?_⟩
  have hb := (abs_add_le
    (liking ((D.run.data.toPhysicalNoiseData.globalData z).state t) s a ell -
      liking (D.run.refState z t) s a ell)
    (liking (D.run.refState z t) s a ell - liking (C.run.refState z t) s a ell)).trans
    (add_le_add hd le_rfl)
  have hh := (abs_sub _ (liking ((C.run.data.toPhysicalNoiseData.globalData z).state t) s a ell -
    liking (C.run.refState z t) s a ell)).trans (add_le_add hb hc)
  have heq : liking ((D.run.data.toPhysicalNoiseData.globalData z).state t) s a ell -
      liking (D.run.refState z t) s a ell +
      (liking (D.run.refState z t) s a ell - liking (C.run.refState z t) s a ell) -
      (liking ((C.run.data.toPhysicalNoiseData.globalData z).state t) s a ell -
        liking (C.run.refState z t) s a ell) =
      liking ((D.run.data.toPhysicalNoiseData.globalData z).state t) s a ell -
        liking ((C.run.data.toPhysicalNoiseData.globalData z).state t) s a ell := by ring
  rw [heq] at hh
  linarith [close z hz t ht]

end ApproachAndLiking
end
end MindFormal
