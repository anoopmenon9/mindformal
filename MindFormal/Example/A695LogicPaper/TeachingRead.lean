import MindFormal.Example.A695LogicPaper.NeutralRead
import MindFormal.Tools.A695LogicPaper.Teaching

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.NativeRead
noncomputable section
open Set MeasureTheory Matrix A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators
variable {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (q : ℝ≥0) (hq : 0 < (q:ℝ)) (hcap : ∀ i,-(q:ℝ) ≤ Q.Q i i)
    (clock : ClockRealization B q (Q.markLaw q hq hcap))
    (C : TrainingRead Q d) (initial : Fin N) (u : Fin N → ℝ)
    (hu0 : ∀ i,0 ≤ u i) (hu : ∀ i,u i ≤ C.P.activity.σ)

/-- The actual early teaching stream supplies the positive activity used
by the live native-event constructor, even for an empty later query. -/
theorem teaching_qualification
    (hU : C.D.U=C.P.activity.ν) (hT : 1 < (C.T:ℝ))
    (hfast : C.P.activity.ν⁻¹ < 1/(1024*((N:ℝ)+1)^3))
    (hraw : C.D.bx+C.J.bq < 1/(1024*((N:ℝ)+1)))
    (hA : (3/8:ℝ) ≤ amplitude C.P C.D.U)
    {α : ℝ} (hα : α ≤ 1/(16*((N:ℝ)+1))) (ω : Ω)
    (hg :
      (experiment B hB Q d q hq hcap clock C initial u hu0 hu).own.data.toPhysicalNoiseData.Good ω)
    (hsimple : Clock.Simple (clock.sample ω))
    (hcore : ∀ s ∈ Icc (0:ℝ) (horizon C),
      ‖NativeCore.coreState
        (((experiment B hB Q d q hq hcap clock C initial u hu0 hu).supportHistory ω).state s)‖ ≤ 4)
    (hnoise : ∀ s ∈ Icc (0:ℝ) (horizon C),∀ i,
      |((experiment B hB Q d q hq hcap clock C initial u hu0 hu).supportHistory ω).driver
        s.toNNReal (.inr (.inl i))| ≤ C.D.bx+C.J.bq) :
    ∃ i,α+2*(α/4) ≤ mindActivity
      (((experiment B hB Q d q hq hcap clock C initial u hu0 hu).supportHistory ω).state
        (A652Semantic.teachingTime C.P.activity.ν)) i := by
  let E := experiment B hB Q d q hq hcap clock C initial u hu0 hu
  let W := world B Q d q hq hcap clock C initial u hu0 hu
  let R := E.supportHistory ω
  let n : ℝ := N+1
  let b := C.D.bx+C.J.bq
  let t := A652Semantic.teachingTime C.P.activity.ν
  let received := Clock.world (clock.sample ω) (episodeCap C) initial
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hn : 0 < n := by dsimp [n]; positivity
  have hn1 : 1 ≤ n := by dsimp [n]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hb : 0 ≤ b := add_nonneg C.D.bx_pos.le C.J.bq_pos.le
  have hν : 1024*n^3 < C.P.activity.ν := by
    have hh := mul_lt_mul_of_pos_left hfast C.P.activity.ν_pos
    rw [mul_inv_cancel₀ C.P.activity.ν_pos.ne'] at hh
    have hd : 0 < 1024*n^3 := by positivity
    have hh' : 1 < C.P.activity.ν/(1024*n^3) := by simpa only [n,mul_one_div] using hh
    simpa only [one_mul] using (lt_div_iff₀ hd).mp hh'
  have hinvhalf : C.P.activity.ν⁻¹ < 1/2 := by
    have hh : 1/(1024*n^3) ≤ (1/2:ℝ) := by
      apply (div_le_iff₀ (by positivity : 0 < 1024*n^3)).mpr
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hn1 3]
    exact hfast.trans_le hh
  have ht0 : 0 ≤ t := (A652Semantic.teachingTime_pos C.P.activity.ν_pos).le
  have htsmall : t < 1/2 := by
    have hl : Real.log (2:ℝ) ≤ 1 := by
      convert Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2) using 1
      norm_num
    have hh := div_le_div_of_nonneg_right hl C.P.activity.ν_pos.le
    exact hh.trans_lt (by simpa only [one_div] using hinvhalf)
  have htT : t ≤ C.T := by linarith
  have hTH : C.T ≤ horizon C :=
    (le_add_of_nonneg_right C.J.Lq.coe_nonneg).trans (le_add_of_nonneg_right C.J.H.coe_nonneg)
  have htH : t ≤ horizon C := htT.trans (by exact_mod_cast hTH)
  have hm (i : Fin N) : MeasurableSet {s | received s=i} :=
    (measurableSet_singleton i).preimage
      (Clock.world_measurable (clock.sample ω) (episodeCap C) initial)
  have hbsmall : b < 1/8 := by
    have hh := (lt_div_iff₀ (show 0 < 1024*n by positivity)).mp hraw
    have hm := mul_le_mul_of_nonneg_left hn1 hb
    nlinarith
  have hX : 1-C.P.activity.g+2*b ≤ (3/2:ℝ) := by linarith [C.P.activity.g_pos]
  have hpoly : 384*(N:ℝ)*n^2+6*N < 1024*n^3 := by
    dsimp [n]
    nlinarith [sq_nonneg (N:ℝ),pow_nonneg hN.le 3]
  have hclear : (N:ℝ)*4*(3/2) < C.D.U := by
    rw [hU]
    nlinarith [mul_nonneg hN.le (sq_nonneg n)]
  have hden : 0 < C.P.activity.σ+C.D.U-(N:ℝ)*4*(3/2) := by
    linarith [C.P.activity.σ_pos]
  have hgeom : (N+1:ℝ)*((N:ℝ)*4*(3/2))/
      (C.P.activity.σ+C.D.U-(N:ℝ)*4*(3/2)) < 1/(64*n) := by
    apply (div_lt_iff₀ hden).mpr
    rw [one_div_mul_eq_div]
    apply (lt_div_iff₀ (by positivity : 0 < 64*n)).mpr
    rw [hU]
    change n*((N:ℝ)*4*(3/2))*(64*n) < _
    nlinarith [C.P.activity.σ_pos]
  have herror : (N+1:ℝ)*((N:ℝ)*4*(3/2))/
      (C.P.activity.σ+C.D.U-(N:ℝ)*4*(3/2))+2*b < 1/(32*n) := by
    have hid : 1/(64*n)+2*(1/(1024*n)) < 1/(32*n) := by
      field_simp
      nlinarith
    linarith
  have hbase := baseline_errors C.P B hB (horizon C) W ω C.D.U_pos
    (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (0:ℝ) ≤ 3/2) hb hX
    (by norm_num : (3/2:ℝ) < 2) hclear C.D.amplitude_pos received hm (by
      intro s hst
      have hsT : s ≤ C.T := hst.2.trans htT
      have hh := input_native B hB Q d q hq hcap clock C initial u hu0 hu ω hg hst.1
      change R.input s=_ at hh
      change R.input s=_
      rw [hh]
      simp only [RandomVectorProgram.input,ite_eq_left hsT]
      unfold trainInput portSignal
      simp only [Clock.stoppedWorld_eq_world (episodeCap C) C.T initial
        (clock.sample ω) hsimple hsT]
      funext i
      by_cases hi : received s=i
      · subst i; simp [received]
      · simp [received] at hi
        simp [received,hi,Ne.symm hi]) (by
      intro s hst i j
      exact (norm_le_pi_norm (NativeCore.coreState (R.state s)) (.inl (i,j))).trans
        (hcore s ⟨hst.1,hst.2.trans htH⟩))
    (fun s hst i ↦ hnoise s ⟨hst.1,hst.2.trans htH⟩ i)
  obtain ⟨i,hi⟩ := A695LogicPaper.teaching_coordinate C.P.activity.ν_pos
    (amplitude C.P C.D.U) received hm
  change amplitude C.P C.D.U/(2*(N:ℝ)) ≤
    baselineX C.P.activity.ν (amplitude C.P C.D.U) received i t at hi
  have he := (hbase t ⟨ht0,le_rfl⟩ i).1
  change |mindActivity (R.state t) i-baselineX C.P.activity.ν
    (amplitude C.P C.D.U) received i t| ≤ _ at he
  have hl : 3/(16*n) ≤ amplitude C.P C.D.U/(2*(N:ℝ)) := by
    calc
      _ = (3/8)/(2*n) := by field_simp; ring
      _ ≤ (3/8)/(2*(N:ℝ)) := by gcongr; dsimp [n]; linarith
      _ ≤ _ := div_le_div_of_nonneg_right hA (by positivity)
  have hid : 3/(16*n)=6*(1/(32*n)) := by field_simp; ring
  have hbarid : 1/(16*n)=2*(1/(32*n)) := by field_simp; ring
  rw [hid] at hl
  change α ≤ 1/(16*n) at hα
  rw [hbarid] at hα
  refine ⟨i,?_⟩
  change α+2*(α/4) ≤ mindActivity (R.state t) i
  have hc : 0 < 1/(32*n) := by positivity
  linarith only [hc,hi,hl,hα,herror,(abs_le.mp he).1]

end
end MindFormal.A695LogicPaper.NativeRead
