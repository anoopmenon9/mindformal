import MindFormal.Chapters.Ch02.ListLearningBounds
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The actual complete study writer; rectangular comparisons are used only inside integrals. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal BigOperators

def studyL (A ν H dT bx e0 : ℝ) : ℝ := 2*A/ν+H*(dT+4*bx)+H*e0
def studyQ (ac R L A d er0 lam : ℝ) : ℝ := ac*(R*L+A*d*(er0+lam*L))
def studyJ (ac A lam d : ℝ) : ℝ := ac*A^2/lam*(1-Real.exp (-lam*d))^2
def studyDW (m β J D0 Q wp A d L p E H bW : ℝ) : ℝ :=
  m*β*J-D0-2*m*β*Q-2*m*β*wp*(A*d+L)-2*m*(1-β)*p*E*H-2*bW

/-- Full (15.2) on a physical global run. The only path conditions are the
entry's target, initial, domain, gain, presence and innovation conditions.
Both II writers are integrated from the actual coordinate equations. -/
theorem study_pair_run {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (l : Λ)
    {H A a d e0 dT bx er0 ac R m D0 wp p E bW : ℝ}
    (hH : 0 ≤ H) (hA : 0 ≤ A) (ha : 0 ≤ a) (hd : 0 ≤ d) (hend : a+2*d ≤ H)
    (hlam : 0 < G.data.rate l) (hac : 0 ≤ ac) (hm : 0 < m)
    (hβ : 0 < G.data.β) (hβ1 : G.data.β < 1) (hwp : 0 ≤ wp)
    (hstart : ∀ b : Bool, |mindActivity (G.state 0) (if b then j else i)| ≤ e0)
    (htraceStart : ∀ b : Bool, |mindTrace (G.state 0) (if b then j else i) l| ≤ er0)
    (hinit : -D0 ≤ mindRelation (G.state 0) j i-mindRelation (G.state 0) i j)
    (htarget : ∀ b : Bool, ∀ t ∈ Icc 0 H,
      |G.target (if b then j else i) t-studyPulse A (if b then a+d else a) d t| ≤ dT)
    (hξx : ∀ b : Bool, ∀ t ∈ Icc 0 H,
      |G.driver t.toNNReal (.inr (.inl (if b then j else i)))| ≤ bx)
    (hξW : ∀ b : Bool, |G.driver H.toNNReal
      (.inl (if b then (i,j) else (j,i)))| ≤ bW)
    (hgain : ∀ t ∈ Icc 0 H, actualGain G t = m)
    (hpresence : ∀ b : Bool, ∀ t ∈ Icc 0 H,
      actualPresence G (if b then j else i) t =
        ac*mindTrace (G.state t) (if b then j else i) l)
    (hR : ∀ b : Bool, ∀ t ∈ Icc 0 H,
      |mindTrace (G.state t) (if b then j else i) l| ≤ R)
    (hW : ∀ b : Bool, ∀ t ∈ Icc 0 H,
      |mindRelation (G.state t) (if b then i else j) (if b then j else i)| ≤ wp)
    (hP : ∀ b : Bool, ∀ t ∈ Icc 0 H, |actualPresence G (if b then j else i) t| ≤ p)
    (hE : ∀ b : Bool, ∀ t ∈ Icc 0 H, |actualError G (if b then j else i) t| ≤ E) :
    let L := studyL A G.data.activity.ν H dT bx e0
    let Q := studyQ ac R L A d er0 (G.data.rate l)
    (∀ b : Bool, (∫ t in (0 : ℝ)..H,
      |mindActivity (G.state t) (if b then j else i)-
        studyPulse A (if b then a+d else a) d t|) ≤ L) ∧
    (∀ b : Bool, ∀ t ∈ Icc 0 H,
      |mindTrace (G.state t) (if b then j else i) l-
        pulseTrace (G.data.rate l) (studyPulse A (if b then a+d else a) d) t| ≤
          er0+G.data.rate l*L) ∧
    (∀ b : Bool,
      |(∫ t in (0 : ℝ)..H, ac*mindActivity (G.state t) (if b then i else j)*
          mindTrace (G.state t) (if b then j else i) l)-
        (∫ t in (0 : ℝ)..H, ac*studyPulse A (if b then a else a+d) d t*
          pulseTrace (G.data.rate l) (studyPulse A (if b then a+d else a) d) t)| ≤ Q) ∧
    studyDW m G.data.β (studyJ ac A (G.data.rate l) d) D0 Q wp A d L p E H bW ≤
      mindRelation (G.state H) j i-mindRelation (G.state H) i j := by
  let idx : Bool → Fin N := fun b ↦ if b then j else i
  let cut : Bool → ℝ := fun b ↦ if b then a+d else a
  let z : Bool → ℝ → ℝ := fun b ↦ studyPulse A (cut b) d
  let L := studyL A G.data.activity.ν H dT bx e0
  let Q := studyQ ac R L A d er0 (G.data.rate l)
  have hcut (b) : 0 ≤ cut b := by cases b <;> dsimp [cut] <;> linarith
  have hzend (b) : cut b+d ≤ H := by cases b <;> dsimp [cut] <;> linarith
  have hx (b) : Continuous (fun t ↦ mindActivity (G.state t) (idx b)) := by
    unfold mindActivity; fun_prop
  have hr (b) : Continuous (fun t ↦ mindTrace (G.state t) (idx b) l) := by
    unfold mindTrace; fun_prop
  have hxa : Continuous (fun t ↦ mindActivity (G.state t) i) := hx false
  have hxb : Continuous (fun t ↦ mindActivity (G.state t) j) := hx true
  have hra : Continuous (fun t ↦ mindTrace (G.state t) i l) := hr false
  have hrb : Continuous (fun t ↦ mindTrace (G.state t) j l) := hr true
  have hz (b) : IntervalIntegrable (z b) volume 0 H := studyPulse_integrable _ _ _ _ _
  have hLi : ∀ b : Bool, (∫ t in (0 : ℝ)..H,
      |mindActivity (G.state t) (idx b)-z b t|) ≤ L := fun b ↦
    study_activity_l1 G (idx b) hH hA (hcut b) hd (hstart b) (htarget b) (hξx b)
  have htr : ∀ b : Bool, ∀ t ∈ Icc 0 H,
      |mindTrace (G.state t) (idx b) l-pulseTrace (G.data.rate l) (z b) t| ≤
        er0+G.data.rate l*L := by
    intro b t ht
    have hsub : uIcc 0 t ⊆ uIcc 0 H := by
      rw [uIcc_of_le ht.1, uIcc_of_le hH]; exact Icc_subset_Icc le_rfl ht.2
    apply study_trace_error G (idx b) l ht.1 hlam (z b) ((hz b).mono_set hsub)
      (htraceStart b)
    exact (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun s ↦ abs_nonneg _) (((hx b).intervalIntegrable 0 H).sub (hz b)).abs).trans
      (hLi b)
  have hq (b) : ContinuousOn (pulseTrace (G.data.rate l) (z b)) (Icc 0 H) := by
    have he : EqOn (pulseTrace (G.data.rate l) (z b))
        (expConv (G.data.rate l) 0 (z b)) (Icc 0 H) := by
      intro t _; rw [expConv_eq]; simp [pulseTrace]
    have hc : ContinuousOn (expConv (G.data.rate l) 0 (z b)) (Icc 0 H) := by
      simpa only [uIcc_of_le hH] using
        (expConv_integral (ν := G.data.rate l) (x₀ := 0) hH (hz b)).1.continuousOn
    exact hc.congr he
  have hQi : ∀ b : Bool,
      |(∫ t in (0 : ℝ)..H, ac*mindActivity (G.state t) (idx (!b))*
          mindTrace (G.state t) (idx b) l)-
        (∫ t in (0 : ℝ)..H, ac*z (!b) t*pulseTrace (G.data.rate l) (z b) t)| ≤ Q := by
    intro b
    exact integral_product_error hH hac (hx (!b)).continuousOn (hr b).continuousOn (hq b)
      (hz (!b)) (fun t _ ↦ (studyPulse_bounds hA _ _ _).1) (hR b) (htr b) (hLi (!b))
      (studyPulse_integral (hcut (!b)) hd (hzend (!b)))
  have harea (b) : (∫ t in (0 : ℝ)..H, mindActivity (G.state t) (idx b)) ≤ A*d+L := by
    have hi := intervalIntegral.integral_mono_on hH ((hx b).intervalIntegrable 0 H)
      ((hz b).add ((((hx b).intervalIntegrable 0 H).sub (hz b)).abs))
      (fun t _ ↦ by linarith [le_abs_self (mindActivity (G.state t) (idx b)-z b t)])
    rw [intervalIntegral.integral_add (hz b) ((((hx b).intervalIntegrable 0 H).sub (hz b)).abs),
      studyPulse_integral (hcut b) hd (hzend b)] at hi
    exact hi.trans (add_le_add le_rfl (hLi b))
  refine ⟨hLi, htr, ?_, ?_⟩
  · intro b
    cases b
    · simpa only [idx, z, cut, Bool.not_false, Bool.false_eq_true, ↓reduceIte] using hQi false
    · simpa only [idx, z, cut, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using hQi true
  · have hprod : IntervalIntegrable (fun t ↦
        actualPresence G i t*mindActivity (G.state t) j-
          actualPresence G j t*mindActivity (G.state t) i) volume 0 H := by
      apply ((((hr false).const_mul ac).mul (hx true)).sub
        (((hr true).const_mul ac).mul (hx false))).intervalIntegrable 0 H |>.congr
      intro t ht
      rw [uIoc_of_le hH] at ht
      have ht' : t ∈ Icc 0 H := ⟨ht.1.le,ht.2⟩
      simp only [idx, Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, Pi.mul_apply]
      have hp0 : actualPresence G i t = ac*mindTrace (G.state t) i l := hpresence false t ht'
      have hp1 : actualPresence G j t = ac*mindTrace (G.state t) j l := hpresence true t ht'
      rw [hp0,hp1]
    apply pair_writer_integrated_lower G i j hH hm.le hβ.le hβ1.le hwp hinit
      (fun c hc ↦ by
        rcases hc with rfl | rfl
        · exact hξW false
        · exact hξW true) hprod
    · have h1 := (abs_le.mp (hQi false)).1
      have h2 := (abs_le.mp (hQi true)).2
      have he := studyPulse_product_gap (ac := ac) (A := A) hlam ha hd hend
      have hp : (∫ t in (0 : ℝ)..H,
          actualPresence G i t*mindActivity (G.state t) j-
            actualPresence G j t*mindActivity (G.state t) i) =
          (∫ t in (0 : ℝ)..H, ac*mindActivity (G.state t) j*mindTrace (G.state t) i l)-
            ∫ t in (0 : ℝ)..H, ac*mindActivity (G.state t) i*mindTrace (G.state t) j l := by
        have hi1 : IntervalIntegrable (fun t ↦ ac*mindActivity (G.state t) j*
            mindTrace (G.state t) i l) volume 0 H :=
          ((hxb.const_mul ac).mul hra).intervalIntegrable 0 H
        have hi2 : IntervalIntegrable (fun t ↦ ac*mindActivity (G.state t) i*
            mindTrace (G.state t) j l) volume 0 H :=
          ((hxa.const_mul ac).mul hrb).intervalIntegrable 0 H
        rw [← intervalIntegral.integral_sub hi1 hi2]
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hH] at ht
        have hp0 : actualPresence G i t = ac*mindTrace (G.state t) i l := hpresence false t ht
        have hp1 : actualPresence G j t = ac*mindTrace (G.state t) j l := hpresence true t ht
        dsimp only
        rw [hp0,hp1]
        ring
      rw [hp]
      dsimp [idx, z, cut] at h1 h2
      dsimp [studyJ]
      linarith
    · rw [intervalIntegral.integral_add (hxa.intervalIntegrable 0 H) (hxb.intervalIntegrable 0 H)]
      have ha0 := harea false
      have ha1 := harea true
      dsimp [idx] at ha0 ha1
      change _ ≤ 2*(A*d+L)
      linarith
    · intro t ht
      have hd := pair_writer_drift_lower G i j l t hm.le hβ.le hβ1.le (hgain t ht)
        (hpresence false t ht) (hpresence true t ht) (hW false t ht) (hW true t ht)
        (hP false t ht) (hP true t ht) (hE false t ht) (hE true t ht)
        ((G.realPath t).property.1 i) ((G.realPath t).property.1 j)
      have hp0 : actualPresence G i t = ac*mindTrace (G.state t) i l := hpresence false t ht
      have hp1 : actualPresence G j t = ac*mindTrace (G.state t) j l := hpresence true t ht
      rw [hp0,hp1]
      convert hd using 1 ; ring

namespace StateExperiment
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- (15.2) on the common, derived own-noise event. Domain conditions are the
entry's named bounds evaluated whenever the primitive coefficient box holds.
No activity distance, trace error, product error or learned gap is supplied. -/
theorem study_pair_event (E : StateExperiment Ω N n T Λ J)
    {Ht : ℝ≥0} (B : OwnBox E Ht) (hHt : Ht ≤ E.horizon)
    (i j : Fin N) (l : Λ) {H hR A a d e0 dT er0 ac R m D0 wp p Estar : ℝ}
    (hH : 0 ≤ H) (hhR : 0 ≤ hR) (hrec : H+hR ≤ Ht)
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hd : 0 ≤ d) (hend : a+2*d ≤ H)
    (hlam : 0 < E.mind.drift.rate l) (hac : 0 ≤ ac) (hm : 0 < m)
    (hβ : 0 < E.mind.drift.β) (hβ1 : E.mind.drift.β < 1) (hwp : 0 ≤ wp)
    (hstart : ∀ ω ∈ B.stream, ∀ b : Bool,
      |mindActivity (E.start.state ω).val (if b then j else i)| ≤ e0)
    (htraceStart : ∀ ω ∈ B.stream, ∀ b : Bool,
      |mindTrace (E.start.state ω).val (if b then j else i) l| ≤ er0)
    (hinit : ∀ ω ∈ B.stream, -D0 ≤
      mindRelation (E.start.state ω).val j i-mindRelation (E.start.state ω).val i j)
    (htarget : ∀ ω ∈ B.stream, ∀ t ∈ Icc 0 H,
      InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv ((E.supportHistory ω).state t) →
      ∀ b : Bool, |(E.supportHistory ω).target (if b then j else i) t-
        studyPulse A (if b then a+d else a) d t| ≤ dT)
    (hgain : ∀ δ, E.mind.drift.gain δ = m)
    (hpresence : ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s → ∀ b : Bool,
      E.mind.drift.presence (mindTrace s (if b then j else i)) =
        ac*mindTrace s (if b then j else i) l)
    (hRcap : ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s → ∀ b : Bool,
      |mindTrace s (if b then j else i) l| ≤ R)
    (hW : ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s → ∀ b : Bool,
      |mindRelation s (if b then i else j) (if b then j else i)| ≤ wp)
    (hP : ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s → ∀ b : Bool,
      |E.mind.drift.presence (mindTrace s (if b then j else i))| ≤ p)
    (hError : ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s → ∀ u q : Fin N → ℝ,
      0 ≤ u → u ∈ B.inputs → (∀ k, q k ∈ ({0,1} : Set ℝ)) → ∀ b : Bool,
      |E.mind.drift.drive (u (if b then j else i)) (q (if b then j else i))
          (mindValue s (if b then j else i))-
        ∑ k, mindRelation s (if b then j else i) k*mindActivity s k| ≤ Estar) :
    let L := studyL A E.mind.activity.ν H dT B.ϖx e0
    let Q := studyQ ac R L A d er0 (E.mind.drift.rate l)
    let DW := studyDW m E.mind.drift.β (studyJ ac A (E.mind.drift.rate l) d)
      D0 Q wp A d L p Estar H B.ϖW
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.errorProbability ≤ E.ground.μ.real good ∧ ∀ ω ∈ good,
      let G := E.supportHistory ω
      (∀ b : Bool, (∫ t in (0 : ℝ)..H,
        |mindActivity (G.state t) (if b then j else i)-
          studyPulse A (if b then a+d else a) d t|) ≤ L) ∧
      (∀ b : Bool, ∀ t ∈ Icc 0 H,
        |mindTrace (G.state t) (if b then j else i) l-
          pulseTrace (G.data.rate l) (studyPulse A (if b then a+d else a) d) t| ≤
            er0+G.data.rate l*L) ∧
      (∀ b : Bool,
        |(∫ t in (0 : ℝ)..H, ac*mindActivity (G.state t) (if b then i else j)*
            mindTrace (G.state t) (if b then j else i) l)-
          (∫ t in (0 : ℝ)..H, ac*studyPulse A (if b then a else a+d) d t*
            pulseTrace (G.data.rate l) (studyPulse A (if b then a+d else a) d) t)| ≤ Q) ∧
      DW ≤ mindRelation (G.state H) j i-mindRelation (G.state H) i j ∧
      ∀ t ∈ Icc H (H+hR), DW-2*hR*B.KW-4*B.ϖW ≤
        mindRelation (G.state t) j i-mindRelation (G.state t) i j := by
  obtain ⟨good,hgm,hsub,hmass,hg⟩ := B.event hHt
  refine ⟨good,hgm,hsub,hmass,?_⟩
  intro ω hω
  let G := E.supportHistory ω
  have hs0 := B.start_mem ω (hsub hω)
  have hbox (t) (ht : t ∈ Icc (0 : ℝ) Ht) := ((hg ω hω).2 t ht).1
  have htime {t : ℝ} (ht : t ∈ Icc 0 H) : t ∈ Icc (0 : ℝ) Ht :=
    ⟨ht.1, by linarith [ht.2]⟩
  have hzero : G.state 0 = (E.start.state ω).val := physicalGlobal_state_zero G
  have hnoise (t) (ht : t ∈ Icc (0 : ℝ) Ht) (c) := (((hg ω hω).2 t ht).2 c).le
  have h := study_pair_run G i j l hH hA ha hd hend hlam hac hm hβ hβ1 hwp
    (by rw [hzero]; exact hstart ω (hsub hω))
    (by rw [hzero]; exact htraceStart ω (hsub hω))
    (by rw [hzero]; exact hinit ω (hsub hω))
    (fun b t ht ↦ htarget ω (hsub hω) t ht (hbox t (htime ht)) b)
    (fun b t ht ↦ (hnoise t (htime ht) _).trans (B.allowance_x _))
    (fun b ↦ (hnoise H (htime ⟨hH,le_rfl⟩) _).trans (B.allowance_W _ _))
    (fun _ _ ↦ hgain _)
    (fun b t ht ↦ hpresence _ hs0 _ (hbox t (htime ht)) b)
    (fun b t ht ↦ hRcap _ hs0 _ (hbox t (htime ht)) b)
    (fun b t ht ↦ hW _ hs0 _ (hbox t (htime ht)) b)
    (fun b t ht ↦ hP _ hs0 _ (hbox t (htime ht)) b)
    (fun b t ht ↦ hError _ hs0 _ (hbox t (htime ht)) _ _ (G.input_nonneg _)
      (B.input_mem (hg ω hω).1 (hsub hω) (htime ht)) (G.pulse_mem _) b)
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
  intro t ht
  have htH : t ∈ Icc (0 : ℝ) Ht := ⟨hH.trans ht.1, ht.2.trans hrec⟩
  have hr := relation_gap_retained G i j hH ht.1 h.2.2.2
    (fun s hs c hc ↦ by
      have hb := hbox s ⟨hH.trans hs.1, hs.2.trans htH.2⟩
      have hd := B.relation_cap _ hs0 _ hb _ _ (G.input_nonneg s)
        (B.input_mem (hg ω hω).1 (hsub hω) ⟨hH.trans hs.1, hs.2.trans htH.2⟩)
        (G.pulse_mem s)
      rcases hc with rfl | rfl
      · exact hd j i
      · exact hd i j)
    (fun s hs c hc ↦ by
      have hst : s ∈ Icc (0 : ℝ) Ht := by
        rcases hs with rfl | rfl
        · exact htime ⟨hH,le_rfl⟩
        · exact htH
      rcases hc with rfl | rfl
      · exact (hnoise s hst _).trans (B.allowance_W _ _)
      · exact (hnoise s hst _).trans (B.allowance_W _ _))
  have hthR : t-H ≤ hR := by linarith [ht.2]
  have hmul := mul_le_mul_of_nonneg_right hthR B.KW_nonneg
  let D := studyDW m E.mind.drift.β (studyJ ac A (E.mind.drift.rate l) d) D0
    (studyQ ac R (studyL A E.mind.activity.ν H dT B.ϖx e0) A d er0 (E.mind.drift.rate l))
    wp A d (studyL A E.mind.activity.ν H dT B.ϖx e0) p Estar H B.ϖW
  change D-2*(t-H)*B.KW-4*B.ϖW ≤
    mindRelation ((E.supportHistory ω).state t) j i-
      mindRelation ((E.supportHistory ω).state t) i j at hr
  change D-2*hR*B.KW-4*B.ϖW ≤ _
  linarith

end StateExperiment
end
end MindFormal
