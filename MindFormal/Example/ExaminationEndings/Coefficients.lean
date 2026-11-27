import MindFormal.Example.ExaminationEndings.CausalPair
import MindFormal.Run.OwnBox
set_option linter.style.header false
set_option linter.style.whitespace false

/-! The particular finite ending candidate's coefficient enclosure.
All binary IV modes and all histories are included. Both II terms and
both III elements are bounded before any path enclosure is concluded. -/
namespace MindFormal.ExaminationEndings.EndingCandidate
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def rate : ℚ := 1/100000000
def small : ℝ := 1/100000000
def noise : ℝ := 1/10000000000

theorem rate_pos : 0 < rate := by norm_num [rate]
theorem small_pos : 0 < small := by norm_num [small]
theorem noise_pos : 0 < noise := by norm_num [noise]

def mind := endingMind rate_pos rate_pos small small noise

theorem admission : InstanceAdmission mind :=
  endingMind_admission rate_pos rate_pos small_pos small_pos noise_pos

theorem presence (r : Unit → ℝ) : mind.presence r = r () :=
  (endingMind_writers rate_pos rate_pos small small noise r 0).1

theorem response (z : Fin 2 → ℝ) : mind.response z = z :=
  (endingMind_writers rate_pos rate_pos small small noise 0 z).2.1

theorem reward (u : Fin 1 → ℝ) (b : Fin 2) : mind.drift.reward u b = u 0 := by
  simp [mind, endingMind, endingData, RationalMind.toInstance, EquationInstance.drift,
    ]

theorem presence_rate (s : MindState (Fin 1) 2 Unit Unit)
    (hr : 0 ≤ mindTrace s 0 ()) :
    assembledPresenceRate mind.drift s 0 =
      small*(mindActivity s 0-mindTrace s 0 ()) := by
  have hd := (endingData rate rate).presenceDerivative_eq
    (endingData_admissible rate_pos rate_pos) (mindTrace s 0)
    (fun l ↦ by cases l; exact hr) ()
  have he : mind.drift.presenceDerivative (mindTrace s 0) () = 1 := by
    simpa [mind, endingMind, RationalMind.drift, EquationInstance.drift,
      RationalMind.toInstance, endingData] using hd
  simp only [assembledPresenceRate, Fintype.sum_unique, he]
  norm_num [mind, endingMind, EquationInstance.drift, RationalMind.toInstance,
    endingData, small, rate]

theorem residual (u : Fin 1 → ℝ) (s : MindState (Fin 1) 2 Unit Unit)
    (hr : 0 ≤ mindTrace s 0 ()) (b : Fin 2) :
    assembledResidual mind.drift u s () b = u 0+
      (small*(mindActivity s 0-mindTrace s 0 ())-mindTrace s 0 ())*mindValue s 0 b () := by
  rw [assembledResidual, reward, Fintype.sum_unique]
  change u 0+(assembledPresenceRate mind.drift s 0-
    mind.drift.presence (mindTrace s 0)/mind.drift.τ ())*mindValue s 0 b () = _
  rw [presence_rate s hr]
  change _+(_-mind.presence (mindTrace s 0)/mind.τ ())*_ = _
  rw [presence]
  norm_num [mind, endingMind, endingData, RationalMind.toInstance]

theorem box_values {s : MindState (Fin 1) 2 Unit Unit}
    (hs : InCorridorBox endingStart.val (10001/10000) (10001/10000) 1 20 s)
    (b : Fin 2) : |mindValue s 0 b ()| ≤ 21 := by
  have he : mindValue endingStart.val 0 b () = 1 := rfl
  have hb := hs.2.2.2 0 b ()
  rw [he] at hb
  calc
    _ = |(mindValue s 0 b ()-1)+1| := by rw [sub_add_cancel]
    _ ≤ |mindValue s 0 b ()-1|+|1| := abs_add_le _ _
    _ ≤ 21 := by norm_num; linarith

theorem box_residual {s : MindState (Fin 1) 2 Unit Unit}
    (hs : InCorridorBox endingStart.val (10001/10000) (10001/10000) 1 20 s)
    {u : Fin 1 → ℝ} (hu : u 0 ∈ Icc (1/10:ℝ) (1/2+small)) (b : Fin 2) :
    |assembledResidual mind.drift u s () b| ≤ 22 := by
  have hx := hs.1 0
  have hr := hs.2.1 0 ()
  rw [residual u s hr.1 b]
  have hc : |small*(mindActivity s 0-mindTrace s 0 ())-mindTrace s 0 ()| ≤
      10002/10000 := by
    apply abs_le.mpr
    norm_num [small] at *
    constructor <;> nlinarith
  have hv := box_values hs b
  have hp := mul_le_mul hc hv (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 10002/10000)
  have ht := abs_add_le (u 0)
    ((small*(mindActivity s 0-mindTrace s 0 ())-mindTrace s 0 ())*mindValue s 0 b ())
  rw [abs_mul] at ht
  rw [abs_of_nonneg (show 0 ≤ u 0 by linarith [hu.1])] at ht
  norm_num [small] at hu
  linarith [hu.2]

theorem box_value_drift {s : MindState (Fin 1) 2 Unit Unit}
    (hs : InCorridorBox endingStart.val (10001/10000) (10001/10000) 1 20 s)
    (u q : Fin 1 → ℝ) (hu : u 0 ∈ Icc (1/10:ℝ) (1/2+small))
    (i : Fin 1) (b : Fin 2) (t : Unit) :
    |assembledDrift mind.drift u q s (.inr (.inr (.inl (i,b,t))))| ≤ 5 := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  cases t
  change |mind.presence (mindTrace s 0)*mind.η b*
    mind.response (assembledResidual mind.drift u s ()) b| ≤ _
  rw [presence, response, abs_mul, abs_mul, abs_of_nonneg (hs.2.1 0 ()).1]
  have he : |mind.η b| ≤ 1/5 := by
    fin_cases b <;> norm_num [mind, endingMind, endingData, RationalMind.toInstance]
  have hd := box_residual hs hu b
  have hp := mul_le_mul (mul_le_mul (hs.2.1 0 ()).2 he (abs_nonneg _)
    (by norm_num : (0:ℝ) ≤ 10001/10000)) hd (abs_nonneg _)
      (by norm_num : (0:ℝ) ≤ (10001/10000)*(1/5))
  linarith

theorem box_relation_drift {s : MindState (Fin 1) 2 Unit Unit}
    (hs : InCorridorBox endingStart.val (10001/10000) (10001/10000) 1 20 s)
    (u q : Fin 1 → ℝ) (hu : u 0 ∈ Icc (1/10:ℝ) (1/2+small))
    (hq : ∀ i, q i ∈ ({0,1}:Set ℝ)) (i j : Fin 1) :
    |assembledDrift mind.drift u q s (.inl (i,j))| ≤ 1/1000000 := by
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i
  subst j
  have hx := hs.1 0
  have hr := hs.2.1 0 ()
  have hW : |mindRelation s 0 0| ≤ 1 := by
    simpa [endingStart, mindRelation] using hs.2.2.1 0 0
  have hd := PageFamily.drive_bounds small_pos.le
    (show 0 ≤ u 0 by linarith [hu.1]) (hq 0)
    (mindValue s 0)
  have he : |PageFamily.drive small (u 0) (q 0) (mindValue s 0)-
      mindRelation s 0 0*mindActivity s 0| ≤ 2 := by
    have hpred := mul_le_mul hW hx.2 hx.1 (by norm_num : (0:ℝ) ≤ 1)
    have habs := abs_sub (PageFamily.drive small (u 0) (q 0) (mindValue s 0))
      (mindRelation s 0 0*mindActivity s 0)
    rw [abs_mul, abs_of_nonneg hx.1,
      abs_of_nonneg (show 0 ≤ PageFamily.drive small (u 0) (q 0) (mindValue s 0)
        from (by linarith [hu.1, hd.1]))] at habs
    norm_num [small] at *
    linarith [hu.2]
  have hb : |mindTrace s 0 ()-mindRelation s 0 0| ≤ 3 := by
    have h := abs_sub (mindTrace s 0 ()) (mindRelation s 0 0)
    rw [abs_of_nonneg hr.1] at h
    linarith [hr.2]
  have hg := PageFamily.gain_bounds small_pos
    (fun t b ↦ |assembledResidual mind.drift u s t b|) (fun _ _ ↦ abs_nonneg _)
  change |((1-mind.β)*mind.presence (mindTrace s 0)*
    (PageFamily.drive small (u 0) (q 0) (mindValue s 0)-
      ∑ l, mindRelation s 0 l*mindActivity s l)+
    mind.β*mindActivity s 0*(mind.presence (mindTrace s 0)-mindRelation s 0 0))*
    PageFamily.gain small (fun t b ↦ |assembledResidual mind.drift u s t b|)| ≤ _
  rw [presence, Fintype.sum_unique]
  simp only [show (default:Fin 1) = 0 from rfl]
  have hβ : mind.β = 1/2 := by
    norm_num [mind, endingMind, endingData, RationalMind.toInstance]
  rw [hβ, abs_mul, abs_of_pos (small_pos.trans_le hg.1)]
  have hleft : |(1-(1/2:ℝ))*mindTrace s 0 ()*
      (PageFamily.drive small (u 0) (q 0) (mindValue s 0)-
        mindRelation s 0 0*mindActivity s 0)| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr.1]
    norm_num
    nlinarith [mul_le_mul hr.2 he (abs_nonneg _)
      (by norm_num : (0:ℝ) ≤ 10001/10000)]
  have hright : |(1/2:ℝ)*mindActivity s 0*(mindTrace s 0 ()-mindRelation s 0 0)| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hx.1]
    norm_num
    nlinarith [mul_le_mul hx.2 hb (abs_nonneg _)
      (by norm_num : (0:ℝ) ≤ 10001/10000)]
  have hs' := (abs_add_le _ _).trans (add_le_add hleft hright)
  have hp := mul_le_mul hs' hg.2.le (small_pos.trans_le hg.1).le
    (by norm_num : (0:ℝ) ≤ 2+2)
  norm_num [small] at hp ⊢
  linarith

end
end MindFormal.ExaminationEndings.EndingCandidate
