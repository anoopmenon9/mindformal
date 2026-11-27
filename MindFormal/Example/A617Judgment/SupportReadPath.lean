import MindFormal.Example.A617Judgment.SupportReadCertificate
import MindFormal.Example.A617Judgment.SupportPhaseActivity
import MindFormal.Example.A617Judgment.SupportContinuationNoise
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.Parameters
noncomputable section
open Set MeasureTheory Episodes
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] (P : Parameters d) (D : Curriculum P)
    {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord d)) (hB : CompletedEquationGround B)
    (Htotal : ℝ≥0) (W : ConstructedWorld P.mind B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (P.experimentWorld B hB Htotal W) ω

omit [NeZero d]

/-- Native mode agreement and both continuation cap closures follow
from the finite phase allowances. No focus, blank trajectory or acquired
terminal bank is supplied as a hypothesis. -/
theorem read_path (Q : Generator (Fin d)) (π : Fin d → ℝ)
    (T Lb H : ℝ≥0) (M : Finset (Fin d)) {background : ℝ} (hb : 0 ≤ background)
    (C : AcquisitionCertificate P D Q π T)
    (J : ReadCertificate P D Q π T Lb H background C)
    (htrainNoise : ∀ s ∈ Icc (0 : ℝ) T, ∀ c,
      |(G).driver s.toNNReal c| ≤ trainingAllowance C.bx C.bw C.bv c)
    (htrainCap : ∀ c, |slowState ((G).state T) c| < slowCeiling C.K C.V c)
    (htrainError : ∀ c, |slowState ((G).state T) c -
      (P.slowParameters D).reference D.reward Q π P.activity.ν (1 - P.activity.g) T c| ≤ C.error)
    (hinputB : ∀ s ∈ Ioc (T : ℝ) (T + Lb), (G).input s = 0)
    (hinputQ : ∀ s ∈ Ioc (T + Lb : ℝ) (T + Lb + H), (G).input s = P.queryInput M background)
    (hnB : ∀ s ∈ Icc (T : ℝ) (T + Lb), ∀ c,
      |(G).driver s.toNNReal c - (G).driver T c| ≤ trainingAllowance J.bxB J.bwB J.bvB c)
    (hnQ : ∀ s ∈ Icc (T + Lb : ℝ) (T + Lb + H), ∀ c,
      |(G).driver s.toNNReal c - (G).driver (T + Lb) c| ≤ trainingAllowance J.bxQ J.bwQ J.bvQ c) :
    (∀ t ∈ Icc 0 (Lb+H : ℝ),∀ c,|slowState ((G).state (T+t)) c| < slowCeiling C.K C.V c) ∧
    (∀ t ∈ Icc 0 (Lb+H : ℝ),∀ c,|slowState ((G).state (T+t)) c-
      (P.slowParameters D).reference D.reward Q π P.activity.ν (1-P.activity.g) T c| ≤
        slowCeiling J.relationError J.valueError c) ∧
    (∀ i,mindActivity ((G).state (T+Lb)) i ≤ P.blankError C.X C.K J.bxB Lb) ∧
    (∀ s ∈ Icc (0 : ℝ) (T+Lb+H),∀ i,mindActivity ((G).state s) i ≤ C.X) ∧
    (∀ s ∈ Icc (0 : ℝ) (T+Lb+H),(G).pulse s=0) := by
  have hX : 0 < C.X := by linarith [C.activity_cap,P.activity.g_lt_one,C.bx_pos]
  have hA : 0 ≤ 1-P.activity.g := sub_nonneg.mpr P.activity.g_lt_one.le
  have hTact := P.activity_trace_caps B hB Htotal W ω C.bx_pos.le
    (le_rfl : 1-P.activity.g+2*C.bx ≤ 1-P.activity.g+2*C.bx)
    (fun s hs i ↦ htrainNoise s hs (.inr (.inl i)))
  have hstartx (i : Port d) : mindActivity ((G).state T) i ≤ C.X :=
    ((hTact T ⟨T.coe_nonneg,le_rfl⟩ i).1.2).trans C.activity_cap
  have hstartr (i : Port d) : mindTrace ((G).state T) i () ≤ C.X :=
    ((hTact T ⟨T.coe_nonneg,le_rfl⟩ i).2.2).trans C.activity_cap
  have hnBx (s : ℝ) (hs : s ∈ Icc (T : ℝ) (T+Lb)) (i : Port d) :
      |(G).driver s.toNNReal (.inr (.inl i))-(G).driver (T : ℝ).toNNReal (.inr (.inl i))| ≤ J.bxB
          := by
    simpa only [Real.toNNReal_coe,trainingAllowance] using hnB s hs (.inr (.inl i))
  have hBact := P.phase_activity_cap (G) rfl T.coe_nonneg Lb.coe_nonneg J.bxB_pos.le
    (fun i ↦ (hTact T ⟨T.coe_nonneg,le_rfl⟩ i).1.2) hnBx
  have hBceil : max (1-P.activity.g+2*C.bx) (1-P.activity.g)+2*J.bxB ≤ C.X := by
    rw [max_eq_left (by linarith [C.bx_pos])]
    exact J.blank_activity.le
  have hactB : ∀ s ∈ Icc (0 : ℝ) (T+Lb),∀ i,mindActivity ((G).state s) i ≤ C.X := by
    intro s hs i
    by_cases hst : s ≤ T
    · exact ((hTact s ⟨hs.1,hst⟩ i).1.2).trans C.activity_cap
    · have hh := hBact (s-T) ⟨by linarith,by linarith [hs.2]⟩ i
      rw [add_sub_cancel] at hh
      exact hh.trans hBceil
  have hzero : (G).state 0=0 := by rw [physicalGlobal_state_zero]; rfl
  have htraceB : ∀ s ∈ Icc (0 : ℝ) (T+Lb),∀ i,mindTrace ((G).state s) i () ≤ C.X := by
    intro s hs i
    exact (G).trace_le hs.1 le_rfl (fun j l ↦ by rw [hzero]; exact hX.le)
      (fun r hr ↦ hactB r ⟨hr.1,hr.2.trans hs.2⟩) i ()
  have hpulseB := P.quiet_pulse_of_activity B hB Htotal W ω C.focus_cap hactB
  let ref := (P.slowParameters D).reference D.reward Q π P.activity.ν (1-P.activity.g) T
  have href : ∀ c,|ref c| ≤ slowCeiling C.Kbar C.Vbar c := by
    rintro (⟨i,j⟩|⟨i,b⟩)
    · exact C.relation_reference T ⟨T.coe_nonneg,le_rfl⟩ i j
    · exact C.value_reference T ⟨T.coe_nonneg,le_rfl⟩ i b
  have hrate := P.query_rates_nonneg C.X_nonneg C.K_pos.le C.V_pos.le
    (mul_nonneg P.R_pos.le (by linarith [J.Qu_one] : 0 ≤ J.Qu))
  have hWBlank : C.Kbar+(C.error+P.blankRelationError C.X C.K J.bxB J.bwB Lb) < C.K := by
    have hp := mul_nonneg H.coe_nonneg hrate.1
    linarith [J.relation_close,J.bwQ_pos]
  have hvBlank : C.Vbar+(C.error+P.blankValueError C.X C.K C.V J.bxB J.bvB Lb) < C.V := by
    have hp := mul_nonneg H.coe_nonneg hrate.2
    linarith [J.value_close,J.bvQ_pos]
  have hblank := P.continuation_path (G) rfl (a:=T) (Lb:=Lb) (H:=0)
    (X:=C.X) (K:=C.K) (V:=C.V) (UQ:=0)
    (bxB:=J.bxB) (bwB:=J.bwB) (bvB:=J.bvB) (bwQ:=0) (bvQ:=0) (Δ:=C.error)
    T.coe_nonneg Lb.coe_nonneg le_rfl hX C.K_pos C.V_pos le_rfl
    J.bxB_pos.le le_rfl le_rfl J.blank_contraction ref href htrainCap htrainError
    hstartx hstartr
    (by intro t ht; exact hactB (T+t) ⟨by linarith [T.coe_nonneg,ht.1],by linarith [ht.2]⟩)
    (by intro t ht; exact htraceB (T+t) ⟨by linarith [T.coe_nonneg,ht.1],by linarith [ht.2]⟩)
    (by intro s hs; exact hpulseB s ⟨by linarith [T.coe_nonneg,hs.1],by linarith [hs.2]⟩)
    hinputB 0 (by simp) (by simp)
    (by intro s hs; exact False.elim (by linarith [hs.1,hs.2]))
    hnBx
    (by intro s hs i j; simpa only [Real.toNNReal_coe,trainingAllowance] using hnB s hs (.inl
        (i,j)))
    (by intro s hs i b; simpa only [Real.toNNReal_coe,trainingAllowance] using
      hnB s hs (.inr (.inr (.inl (i,b,())))))
    (by
      intro s hs i j
      have he : s=T+Lb := by linarith [hs.1,hs.2]
      rw [he]
      simp only [sub_self,abs_zero,le_refl])
    (by
      intro s hs i b
      have he : s=T+Lb := by linarith [hs.1,hs.2]
      rw [he]
      simp only [sub_self,abs_zero,le_refl])
    (by simpa only [zero_mul,add_zero] using hWBlank)
    (by simpa only [zero_mul,add_zero] using hvBlank)
  have hd0 : ∀ i,mindActivity ((G).state (T+Lb)) i ≤ P.blankError C.X C.K J.bxB Lb := by
    apply P.blank_enclosure (G) rfl T.coe_nonneg Lb.coe_nonneg C.X_nonneg C.K_pos.le
      J.bxB_pos.le J.blank_contraction hstartx
      (fun s hs i j ↦ by
        have hh := hblank.1 (s-T) ⟨by linarith [hs.1],by linarith [hs.2]⟩ (.inl (i,j))
        simpa only [add_sub_cancel,slowState,slowCeiling] using hh.le)
      hinputB (fun s hs ↦ hpulseB s ⟨by linarith [hs.1,T.coe_nonneg],hs.2⟩) hnBx
      Lb ⟨Lb.coe_nonneg,le_rfl⟩
  have hnQx (s : ℝ) (hs : s ∈ Icc (T+Lb : ℝ) (T+Lb+H)) (i : Port d) :
      |(G).driver s.toNNReal (.inr (.inl i))-
        (G).driver (T+Lb : ℝ).toNNReal (.inr (.inl i))| ≤ J.bxQ := by
    simpa only [Real.toNNReal_coe,Real.toNNReal_add T.coe_nonneg Lb.coe_nonneg,
      trainingAllowance] using hnQ s hs (.inr (.inl i))
  have hQact := P.phase_activity_cap (G) rfl
    (add_nonneg T.coe_nonneg Lb.coe_nonneg) H.coe_nonneg J.bxQ_pos.le hd0 hnQx
  have hact : ∀ s ∈ Icc (0 : ℝ) (T+Lb+H),∀ i,mindActivity ((G).state s) i ≤ C.X := by
    intro s hs i
    by_cases hsb : s ≤ T+Lb
    · exact hactB s ⟨hs.1,hsb⟩ i
    · have hh := hQact (s-(T+Lb)) ⟨by linarith,by linarith [hs.2]⟩ i
      rw [add_sub_cancel] at hh
      exact hh.trans J.query_activity.le
  have htrace : ∀ s ∈ Icc (0 : ℝ) (T+Lb+H),∀ i,mindTrace ((G).state s) i () ≤ C.X := by
    intro s hs i
    exact (G).trace_le hs.1 le_rfl (fun j l ↦ by rw [hzero]; exact hX.le)
      (fun r hr ↦ hact r ⟨hr.1,hr.2.trans hs.2⟩) i ()
  have hpulse := P.quiet_pulse_of_activity B hB Htotal W ω C.focus_cap hact
  have hfull := P.continuation_path (G) rfl (a:=T) (Lb:=Lb) (H:=H)
    (X:=C.X) (K:=C.K) (V:=C.V) (UQ:=P.R*J.Qu)
    (bxB:=J.bxB) (bwB:=J.bwB) (bvB:=J.bvB) (bwQ:=J.bwQ) (bvQ:=J.bvQ) (Δ:=C.error)
    T.coe_nonneg Lb.coe_nonneg H.coe_nonneg hX C.K_pos C.V_pos
    (mul_nonneg P.R_pos.le (by linarith [J.Qu_one]))
    J.bxB_pos.le J.bwQ_pos.le J.bvQ_pos.le J.blank_contraction ref href htrainCap htrainError
    hstartx hstartr
    (fun t ht ↦ hact (T+t) ⟨by linarith [T.coe_nonneg,ht.1],by linarith [ht.2]⟩)
    (fun t ht ↦ htrace (T+t) ⟨by linarith [T.coe_nonneg,ht.1],by linarith [ht.2]⟩)
    (fun s hs ↦ hpulse s ⟨by linarith [T.coe_nonneg,hs.1],by linarith [hs.2]⟩)
    hinputB (P.queryInput M background) (P.queryInput_bound M hb J.Qu_one J.background_le)
    (P.queryInput_primary M background)
    (fun s hs ↦ hinputQ s ⟨hs.1,by linarith [hs.2]⟩)
    hnBx
    (by intro s hs i j; simpa only [Real.toNNReal_coe,trainingAllowance] using hnB s hs (.inl
        (i,j)))
    (by intro s hs i b; simpa only [Real.toNNReal_coe,trainingAllowance] using
      hnB s hs (.inr (.inr (.inl (i,b,())))))
    (by intro s hs i j; simpa only [Real.toNNReal_coe,Real.toNNReal_add T.coe_nonneg Lb.coe_nonneg,
      trainingAllowance] using hnQ s ⟨hs.1,by linarith [hs.2]⟩ (.inl (i,j)))
    (by intro s hs i b; simpa only [Real.toNNReal_coe,Real.toNNReal_add T.coe_nonneg Lb.coe_nonneg,
      trainingAllowance] using hnQ s ⟨hs.1,by linarith [hs.2]⟩ (.inr (.inr (.inl (i,b,())))))
    J.relation_close J.value_close
  exact ⟨hfull.1,hfull.2,hd0,hact,hpulse⟩

end
end MindFormal.A617Judgment.SupportLearning.Parameters
