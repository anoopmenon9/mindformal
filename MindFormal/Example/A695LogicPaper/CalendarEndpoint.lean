import MindFormal.Example.A695LogicPaper.CalendarTeaching
import MindFormal.Example.A695LogicPaper.NaturalBank
import MindFormal.Example.A695LogicPaper.MovingQuery
import MindFormal.Tools.A695LogicPaper.FadingDisplay

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open Set MeasureTheory Matrix A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators

namespace Bank
variable {Q : Generator (Fin 4)} {d : Fin 4 → ℝ} {q : ℝ≥0} {allow : ℝ}
    (A : Bank Q d q allow)

def queryRate : ℝ := VectorQuery.rate 4 A.C.P.activity.σ 2

theorem query_rate : A.queryRate=10/sigma := by
  simp only [queryRate,VectorQuery.rate,A.sigma_eq]
  norm_num

theorem query_gap : 1/2 < 1-A.queryRate := by
  rw [A.query_rate]
  norm_num [sigma]

theorem short_relaxation :
    A.C.J.X*Real.exp (-A.C.P.activity.ν*(1-A.queryRate)*readWindow) < 1/10^28 := by
  have ha : 0 < 1-A.queryRate := lt_trans (by norm_num) A.query_gap
  have hp : 0 < A.C.P.activity.ν*((1-A.queryRate)*readWindow) :=
    mul_pos A.C.P.activity.ν_pos (mul_pos ha readWindow_pos)
  have hh : A.C.P.activity.ν*((1-A.queryRate)*readWindow) ≤
      Real.exp (A.C.P.activity.ν*((1-A.queryRate)*readWindow)) := by
    linarith [Real.add_one_le_exp (A.C.P.activity.ν*((1-A.queryRate)*readWindow))]
  have hi := (inv_le_inv₀
    (Real.exp_pos (A.C.P.activity.ν*((1-A.queryRate)*readWindow))) hp).mpr hh
  rw [show -A.C.P.activity.ν*(1-A.queryRate)*readWindow=
    -(A.C.P.activity.ν*((1-A.queryRate)*readWindow)) by ring,Real.exp_neg]
  have hb : (A.C.P.activity.ν*((1-A.queryRate)*readWindow))⁻¹=
      A.C.P.activity.ν⁻¹/((1-A.queryRate)*readWindow) := by
    simp only [_root_.mul_inv_rev,div_eq_mul_inv,mul_comm]
  rw [hb] at hi
  have hu := div_le_div_of_nonneg_right A.fast.le (mul_pos ha readWindow_pos).le
  have hsmall : fastGoal/((1-A.queryRate)*readWindow) < 1/10^29 := by
    apply (div_lt_iff₀ (mul_pos ha readWindow_pos)).mpr
    norm_num [readWindow,fastGoal] at *
    linarith [A.query_gap]
  rw [A.query_X]
  have hx := mul_le_mul_of_nonneg_left (hi.trans hu) (by norm_num : (0:ℝ) ≤ 3/2)
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (hir : Q.Irreducible) (hd : d ᵥ* Q.Q=0) (hds : ∑ i,d i=1)
    (hdpos : ∀ i,0 < d i) (hq : 0 < (q:ℝ))
    (hcap : ∀ i,-(q:ℝ) ≤ Q.Q i i)
    (clock : ClockRealization B q (Q.markLaw q hq hcap))
    (u : ℝ → Fin 4 → ℝ) (hum : ∀ i,Measurable (fun t ↦ u t i))
    (hu0 : ∀ t i,0 ≤ u t i) (hu : ∀ t i,u t i ≤ 4*A.C.P.activity.σ)

include hir hd hds hdpos
set_option maxHeartbeats 800000 in
-- The statement retains the solver histories and every continued row bound.
/-- Finite acquisition and the complete continued-write event pay a
moving endpoint query. Its primitive input error is charged explicitly;
no learned bank, native mask or successful event is supplied. -/
theorem calendar_endpoint_event (target : Fin 4 → ℝ)
    (hquery : ∀ t ∈ Icc ((CalendarRead.horizon A.C:ℝ)-readWindow)
        (CalendarRead.horizon A.C:ℝ),∀ i,
      |u t i-target i| ≤ A.C.P.activity.σ*(3/10^28)) :
    let E := CalendarRead.experiment B hB Q d q hq hcap clock A.C 0 u hum hu0 hu
    ∃ S : Set Ω,MeasurableSet S ∧ 1-A.C.price q ≤ B.μ.real S ∧
      ∀ ω ∈ S,
        (∀ t ∈ Icc (0:ℝ) (CalendarRead.horizon A.C),
          ‖NativeCore.coreState ((E.supportHistory ω).state t)‖ ≤ 4) ∧
        (∀ t ∈ Icc (0:ℝ) (CalendarRead.horizon A.C),(E.supportHistory ω).pulse t=0) ∧
        (∃ z : Fin 4 → ℝ,
          VectorQuery.field A.C.P.activity.σ A.C.P.activity.g A.C.G target z=z ∧
          (∀ i,0 ≤ z i ∧ z i ≤ 1-A.C.P.activity.g) ∧
          ∀ i,|mindActivity ((E.supportHistory ω).state (CalendarRead.horizon A.C)) i-z i|
            < 1/10^26) ∧
        ∃ i,A.scale/8-1/160 ≤ mindActivity
          ((E.supportHistory ω).state (A652Semantic.teachingTime A.C.P.activity.ν)) i := by
  intro E
  have hL : VectorQuery.rate 4 A.C.P.activity.σ 2 < 1 := by
    change A.queryRate < 1
    linarith [A.query_gap]
  obtain ⟨z,hz,hzb,_⟩ := VectorQuery.fixed_point A.C.P.activity.σ_pos
    A.C.P.activity.g_pos A.C.P.activity.g_lt_one (by norm_num : (0:ℝ) ≤ 2)
    A.C.G target A.row_bound hL
  obtain ⟨S,hSm,hSp,hS⟩ := CalendarRead.controlled_event B hB Q hir d hd hds hdpos
    q hq hcap clock A.C 0 u hum hu0 hu (by rw [A.training_K]; norm_num)
    (by rw [A.query_K]) (by rw [A.query_X]; norm_num) A.wide
  refine ⟨S,hSm,hSp,?_⟩
  intro ω hω
  obtain ⟨hg,hsimple,_,hnoise,hcore,hquiet,hmove,hnew,_,hact,_⟩ := hS ω hω
  let R := E.supportHistory ω
  let H : ℝ := CalendarRead.horizon A.C
  let a := H-readWindow
  have hHa : H=a+readWindow := by dsimp [a]; ring
  have hstart : (A.C.T:ℝ)+A.C.J.Lq < a := by
    have hh : readWindow < 1 := by norm_num [readWindow]
    dsimp only [a,H,CalendarRead.horizon,NNReal.coe_add]
    rw [A.duration]
    simp only [NNReal.coe_one]
    linarith
  have haT : (A.C.T:ℝ) ≤ a := by linarith [A.C.J.Lq.coe_nonneg]
  have ha0 : 0 ≤ a := A.C.T.coe_nonneg.trans haT
  have haH : a ≤ H := by linarith [readWindow_pos]
  have hsub {t : ℝ} (ht : t ∈ Icc a H) : t ∈ Icc (A.C.T:ℝ) H :=
    ⟨haT.trans ht.1,ht.2⟩
  let D := CalendarRead.matrixError (N := 4) A.C.P A.C.delta
    (A.C.J.Lq+A.C.J.H) A.C.J.X A.C.J.K1 A.C.J.bw
  have hD : 0 ≤ D := (abs_nonneg _).trans (hmove a ⟨haT,haH⟩ 0 0)
  have hxa (i : Fin 4) : |mindActivity (R.state a) i-z i| ≤ A.C.J.X := by
    have hx := (hact a ⟨ha0,haH⟩ i)
    have hz' := hzb i
    rw [A.query_X] at hx ⊢
    exact abs_le.mpr ⟨by linarith [A.C.P.activity.g_pos],by linarith⟩
  have hn (t : ℝ) (ht : t ∈ Icc a (a+readWindow)) (i : Fin 4) :
      |R.driver t.toNNReal (.inr (.inl i))-R.driver a.toNNReal (.inr (.inl i))| ≤
        2*A.C.J.bq := by
    have ht' : t ∈ Icc a H := by simpa only [← hHa] using ht
    have h₁ := hnew t (hsub ht') i
    have h₂ := hnew a ⟨haT,haH⟩ i
    change |R.driver t.toNNReal (.inr (.inl i))-R.driver A.C.T (.inr (.inl i))| ≤ _ at h₁
    change |R.driver a.toNNReal (.inr (.inl i))-R.driver A.C.T (.inr (.inl i))| ≤ _ at h₂
    linarith [abs_sub_le (R.driver t.toNNReal (.inr (.inl i)))
      (R.driver A.C.T (.inr (.inl i))) (R.driver a.toNNReal (.inr (.inl i))),
      abs_sub_comm (R.driver A.C.T (.inr (.inl i))) (R.driver a.toNNReal (.inr (.inl i)))]
  have hi (t : ℝ) (ht : t ∈ Ioc a (a+readWindow)) (i : Fin 4) :
      |R.input t i-target i| ≤ A.C.P.activity.σ*(3/10^28) := by
    have htH : t ≤ H := by linarith [ht.2,hHa]
    have ht0 : 0 ≤ t := ha0.trans ht.1.le
    have htT : ¬t ≤ A.C.T := by linarith [ht.1]
    have htq : ¬t ≤ (A.C.T:ℝ)+A.C.J.Lq := by linarith [ht.1]
    have hh := CalendarRead.input_native B hB Q d q hq hcap clock A.C 0
      u hum hu0 hu ω hg ht0
    change R.input t=_ at hh
    rw [hh]
    simp only [CalendarProgram.input,ite_eq_right htT,ite_eq_right htq]
    exact hquery t ⟨ht.1.le,htH⟩ i
  have hc := MovingQuery.contraction A.C.P R rfl ha0 readWindow_pos.le
    (by rw [A.query_X]; norm_num) hD (by norm_num : (0:ℝ) ≤ 2)
    (mul_nonneg (by norm_num) A.C.J.bq_pos.le) (by rw [A.query_X]; norm_num)
    (mul_nonneg A.C.P.activity.σ_pos.le (by norm_num)) A.C.G target A.row_bound hL z hz hxa hn hi
    (fun t ht ↦ hquiet t ⟨ha0.trans ht.1.le,by linarith [ht.2,hHa]⟩)
    (fun t ht i ↦ (hact t ⟨ha0.trans ht.1,by linarith [ht.2,hHa]⟩ i).2)
    (fun t ht i j ↦ hmove t ⟨haT.trans ht.1,by linarith [ht.2,hHa]⟩ i j)
  have hrelax := A.short_relaxation
  have hden : 0 < 1-A.queryRate := lt_trans (by norm_num) A.query_gap
  have hformula : WideRead.error A.C=
      A.C.J.X*Real.exp (-A.C.P.activity.ν*(1-A.queryRate)*A.C.J.H)+
        (20*A.C.J.X*D/A.C.P.activity.σ+4*A.C.J.bq)/(1-A.queryRate) := by
    norm_num [WideRead.error,D,CalendarRead.matrixError,queryRate,VectorQuery.rate,
      PageReductions.Query.rate,A.query_M]
  have hpart : (20*A.C.J.X*D/A.C.P.activity.σ+4*A.C.J.bq)/(1-A.queryRate) ≤
      WideRead.error A.C := by
    rw [hformula]
    have hX : 0 ≤ A.C.J.X := by rw [A.query_X]; norm_num
    have hh : 0 ≤ A.C.J.X*Real.exp
        (-A.C.P.activity.ν*(1-A.queryRate)*A.C.J.H) :=
      mul_nonneg hX (Real.exp_pos _).le
    linarith
  have huerr : (4*(A.C.P.activity.σ*(3/10^28))/A.C.P.activity.σ)/(1-A.queryRate) <
      1/10^26-1/10^27-1/10^28 := by
    have hs := A.C.P.activity.σ_pos.ne'
    rw [mul_div_assoc,mul_div_cancel_left₀ _ hs]
    apply (div_lt_iff₀ hden).mpr
    norm_num at *
    linarith [A.query_gap]
  refine ⟨hcore,hquiet,⟨z,hz,hzb,?_⟩,?_⟩
  · intro i
    have hh := hc readWindow ⟨readWindow_pos.le,le_rfl⟩ i
    rw [← hHa] at hh
    norm_num only [Nat.cast_ofNat] at hh
    have hid : (20*A.C.J.X*D/A.C.P.activity.σ+
        4*(A.C.P.activity.σ*(3/10^28))/A.C.P.activity.σ+2*(2*A.C.J.bq))/(1-A.queryRate)=
        (20*A.C.J.X*D/A.C.P.activity.σ+4*A.C.J.bq)/(1-A.queryRate)+
          (4*(A.C.P.activity.σ*(3/10^28))/A.C.P.activity.σ)/(1-A.queryRate) := by ring
    norm_num only [queryRate,Nat.cast_ofNat] at hid hrelax hpart huerr
    rw [hid] at hh
    change |mindActivity (R.state H) i-z i| < 1/10^26
    have hread : WideRead.error A.C < 1/10^27 := A.read_error
    linarith
  · have hh := CalendarRead.teaching_lower B hB Q d q hq hcap clock A.C 0
      u hum hu0 hu A.input_rate A.training_time A.fast_teaching
      (by norm_num only [Nat.cast_ofNat]; exact A.raw) ω hg hsimple hcore hnoise
    norm_num only [Nat.cast_ofNat] at hh
    exact hh

end Bank
end
end MindFormal.A695LogicPaper.Natural
