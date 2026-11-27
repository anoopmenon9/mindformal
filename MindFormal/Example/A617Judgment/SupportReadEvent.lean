import MindFormal.Example.A617Judgment.SupportAcquisitionEvent
import MindFormal.Example.A617Judgment.SupportReadPath
import MindFormal.Example.A617Judgment.SupportLikelihoodPath
import MindFormal.Tools.A617Judgment.SupportPhaseTimes
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory Episodes Matrix
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] {P : Parameters d} {D : Curriculum P}
    {Q : Generator (Fin d)} {π : Fin d → ℝ} {T Lb H : ℝ≥0} {background : ℝ}
    {C : AcquisitionCertificate P D Q π T}

omit [NeZero d]

namespace ReadCertificate
variable (J : ReadCertificate P D Q π T Lb H background C)

def failure (q : ℝ≥0) (M : Finset (Fin d)) : ℝ :=
  min 1 (P.trainingPrice D Q π T q C+P.phaseNoisePrice 0 Lb J.bxB J.bwB J.bvB+
    P.phaseNoisePrice (P.queryInput M background) H J.bxQ J.bwQ J.bvQ)

def NativeRead {Ω : Type*} [MeasurableSpace Ω]
    (E : StateExperiment Ω (d + 3) 2 Unit Unit (Coord d)) (M : Finset (Fin d)) (ω : Ω) : Prop :=
  E.own.data.toPhysicalNoiseData.Good ω ∧
  (∀ t ∈ Icc (0 : ℝ) T,∀ c,|slowState ((E.supportHistory ω).state t) c-
    (P.slowParameters D).reference D.reward Q π P.activity.ν (1-P.activity.g) t c| ≤ C.error) ∧
  (∀ t ∈ Icc 0 (Lb+H : ℝ),∀ c,
    |slowState ((E.supportHistory ω).state (T+t)) c| < slowCeiling C.K C.V c) ∧
  (∀ t ∈ Icc 0 (Lb+H : ℝ),∀ c,|slowState ((E.supportHistory ω).state (T+t)) c-
    (P.slowParameters D).reference D.reward Q π P.activity.ν (1-P.activity.g) T c| ≤
      slowCeiling J.relationError J.valueError c) ∧
  (∀ t ∈ Icc (0 : ℝ) H,∀ i,
    |mindActivity ((E.supportHistory ω).state (T+Lb+t)) i-J.curve M t i| ≤ J.activityError) ∧
  (∀ t ∈ Icc (0 : ℝ) H,∀ i,
    |(mindActivity ((E.supportHistory ω).state (T+Lb+t)) i+
      P.cv*mindValue ((E.supportHistory ω).state (T+Lb+t)) i 1 ())-J.score M t i| ≤ J.scoreError)

end ReadCertificate

namespace Parameters
variable (P : Parameters d) (D : Curriculum P)
    {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord d)) (hB : CompletedEquationGround B) (Htotal : ℝ≥0)

/-- The full separately scoped SH4 likelihood transfer on one original
event: zero-start learning, live blank and live read. The price includes
the clock occupation, every W and both value kinds in every phase.
Input-dependent activity loading is used without replacing the ground. -/
theorem native_read_event
    (Q : Generator (Fin d)) (hir : Q.Irreducible) (π : Fin d → ℝ)
    (hπ : π ᵥ* Q.Q = 0) (hπ1 : ∑ i, π i = 1)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (clock : ClockRealization B q (Q.markLaw q hq hcap))
    (T Lb H : ℝ≥0) (hT : 0 < T) (hLb : 0 < Lb) (hH : 0 < H)
    (htotal : T + Lb + H ≤ Htotal) (K : ℕ) (hTK : (T : ℝ) < K)
    (initial : Fin d) (M : Finset (Fin d)) {background : ℝ} (hb : 0 ≤ background)
    (C : AcquisitionCertificate P D Q π T)
    (J : ReadCertificate P D Q π T Lb H background C) :
    let W := P.programWorld B q (Q.markLaw q hq hcap) clock D K
      (show 0 < (T : ℝ) from hT) hTK Lb initial M hb
    let E := P.experimentWorld B hB Htotal W
    ∃ A : Set Ω,MeasurableSet A ∧ 1-J.failure q M ≤ B.μ.real A ∧
      ∀ ω ∈ A,J.NativeRead E M ω := by
  intro W E
  have := B.probability
  have hTH : T ≤ Htotal :=
    (le_add_of_nonneg_right (show 0 ≤ Lb from bot_le)).trans
      ((le_add_of_nonneg_right (show 0 ≤ H from bot_le)).trans htotal)
  have hBH : T+Lb ≤ Htotal :=
    (le_add_of_nonneg_right (show 0 ≤ H from bot_le)).trans htotal
  have hinputB (ω : Ω) (hg : E.own.data.toPhysicalNoiseData.Good ω)
      (s : ℝ) (hs : s ∈ Ioc (T : ℝ) (T+Lb)) : (E.supportHistory ω).input s=0 := by
    rw [P.program_input_native B q (Q.markLaw q hq hcap) clock D hB Htotal K
      (show 0 < (T : ℝ) from hT) hTK Lb initial M hb ω hg (T.coe_nonneg.trans hs.1.le)]
    change (if s ≤ T then _ else if s ≤ T+Lb then 0 else _)=0
    rw [ite_eq_right (not_le.mpr hs.1),ite_eq_left hs.2]
  have hinputQ (ω : Ω) (hg : E.own.data.toPhysicalNoiseData.Good ω)
      (s : ℝ) (hs : s ∈ Ioc (T+Lb : ℝ) (T+Lb+H)) :
      (E.supportHistory ω).input s=P.queryInput M background := by
    have hs0 : 0 ≤ s := by linarith [T.coe_nonneg,Lb.coe_nonneg,hs.1]
    rw [P.program_input_native B q (Q.markLaw q hq hcap) clock D hB Htotal K
      (show 0 < (T : ℝ) from hT) hTK Lb initial M hb ω hg hs0]
    change (if s ≤ T then _ else if s ≤ T+Lb then _ else _)=_
    rw [ite_eq_right (by linarith [Lb.coe_nonneg,hs.1]),ite_eq_right (not_le.mpr hs.1)]
  obtain ⟨At,hAt,hμt,hgt⟩ := P.acquisition_event D B hB Htotal Q hir π hπ hπ1 q hq hcap
    clock T hT hTH K hTK C Lb initial M hb
  obtain ⟨Ab,hAb,hμb,hgb⟩ := P.phase_noise_event B hB Htotal W T Lb hLb hBH 0
    J.bxB_pos J.bwB_pos J.bvB_pos (by
      intro ω hg s hs
      exact hinputB ω hg s ⟨by exact_mod_cast hs.1,by exact_mod_cast hs.2⟩)
  obtain ⟨Aq,hAq,hμq,hgq⟩ := P.phase_noise_event B hB Htotal W (T+Lb) H hH htotal
    (P.queryInput M background) J.bxQ_pos J.bwQ_pos J.bvQ_pos (by
      intro ω hg s hs
      exact hinputQ ω hg s ⟨by exact_mod_cast hs.1,by exact_mod_cast hs.2⟩)
  let A := (At∩Ab)∩Aq
  have hμtb := pair_event_mass B.μ At Ab hAt hAb hμt hμb
  have hμ := pair_event_mass B.μ (At∩Ab) Aq (hAt.inter hAb) hAq hμtb hμq
  refine ⟨A,(hAt.inter hAb).inter hAq,?_,?_⟩
  · have hh := min_le_right 1
      (P.trainingPrice D Q π T q C+P.phaseNoisePrice 0 Lb J.bxB J.bwB J.bvB)
    have hm := min_le_min (le_rfl : (1 : ℝ) ≤ 1)
      (add_le_add hh (le_rfl :
        P.phaseNoisePrice (P.queryInput M background) H J.bxQ J.bwQ J.bvQ ≤ _))
    exact (sub_le_sub_left hm 1).trans hμ
  · intro ω hω
    obtain ⟨hg,_,hnt,hw,hv,ht⟩ := hgt ω hω.1.1
    have hnb := phase_bound_real (E.supportHistory ω).driver T Lb
      (trainingAllowance J.bxB J.bwB J.bvB) (hgb ω hω.1.2).2
    have hnq := phase_bound_real (E.supportHistory ω).driver (T+Lb) H
      (trainingAllowance J.bxQ J.bwQ J.bvQ) (hgq ω hω.2).2
    have hnq' : ∀ s ∈ Icc (T+Lb : ℝ) (T+Lb+H),∀ c,
        |(E.supportHistory ω).driver s.toNNReal c-(E.supportHistory ω).driver (T+Lb) c| ≤
          trainingAllowance J.bxQ J.bwQ J.bvQ c := by
      simpa only [NNReal.coe_add] using hnq
    obtain ⟨hc,he,hd0,hx,hp⟩ := P.read_path D B hB Htotal W ω Q π T Lb H M hb C J hnt
      (fun c ↦ by
        rcases c with ⟨i,j⟩|⟨i,b⟩
        · exact hw T ⟨T.coe_nonneg,le_rfl⟩ i j
        · exact hv T ⟨T.coe_nonneg,le_rfl⟩ i b)
      (ht T ⟨T.coe_nonneg,le_rfl⟩) (hinputB ω hg) (hinputQ ω hg) hnb hnq'
    have hl := P.likelihood_path D (E.supportHistory ω) rfl Q π T Lb H M hb C J
      (hinputQ ω hg)
      (fun s hs ↦ hp s ⟨by linarith [T.coe_nonneg,Lb.coe_nonneg,hs.1],hs.2⟩)
      (fun s hs ↦ hx s ⟨by linarith [T.coe_nonneg,Lb.coe_nonneg,hs.1],hs.2⟩)
      (fun s hs i j ↦ by
        have hh := hc (s-T) ⟨by linarith [Lb.coe_nonneg,hs.1],by linarith [hs.2]⟩ (.inl (i,j))
        simpa only [add_sub_cancel,slowState,slowCeiling] using hh.le)
      (fun s hs i b ↦ by
        have hh := he (s-T) ⟨by linarith [Lb.coe_nonneg,hs.1],by linarith [hs.2]⟩ (.inr (i,b))
        simpa only [add_sub_cancel,slowState,slowCeiling,AcquisitionCertificate.terminal] using hh)
      hd0 (by
        intro s hs i
        simpa only [Real.toNNReal_add T.coe_nonneg Lb.coe_nonneg,Real.toNNReal_coe,
          trainingAllowance] using hnq' s hs (.inr (.inl i)))
    exact ⟨hg,ht,hc,he,hl.1,hl.2⟩

end Parameters
end
end MindFormal.A617Judgment.SupportLearning
