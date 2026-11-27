import MindFormal.Example.A617Judgment.SupportReadTarget
import MindFormal.Example.A617Judgment.SupportReadComparison
import MindFormal.Run.A617Judgment.SupportReadActivity
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.Parameters
noncomputable section
open Set MeasureTheory Episodes
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] (P : Parameters d) (D : Curriculum P)

omit [NeZero d]

theorem likelihood_path (G : PhysicalGlobalData (d + 3) 2 Unit Unit)
    (hdata : G.data = canonicalPresenceData P.mind.drift)
    (Q : Generator (Fin d)) (π : Fin d → ℝ) (T Lb H : ℝ≥0)
    (M : Finset (Fin d)) {background : ℝ} (hb : 0 ≤ background)
    (C : AcquisitionCertificate P D Q π T)
    (J : ReadCertificate P D Q π T Lb H background C)
    (hin : ∀ s ∈ Ioc (T + Lb : ℝ) (T + Lb + H), G.input s = P.queryInput M background)
    (hpulse : ∀ s ∈ Ioc (T + Lb : ℝ) (T + Lb + H), G.pulse s = 0)
    (hx : ∀ s ∈ Ioc (T + Lb : ℝ) (T + Lb + H), ∀ i, mindActivity (G.state s) i ≤ C.X)
    (hW : ∀ s ∈ Ioc (T + Lb : ℝ) (T + Lb + H), ∀ i j, |mindRelation (G.state s) i j| ≤ C.K)
    (hv : ∀ s ∈ Icc (T + Lb : ℝ) (T + Lb + H), ∀ i b,
      |mindValue (G.state s) i b () - C.terminal i b| ≤ J.valueError)
    (hstart : ∀ i, mindActivity (G.state (T + Lb)) i ≤ P.blankError C.X C.K J.bxB Lb)
    (hn : ∀ s ∈ Icc (T + Lb : ℝ) (T + Lb + H), ∀ i,
      |G.driver s.toNNReal (.inr (.inl i)) -
        G.driver (T + Lb : ℝ).toNNReal (.inr (.inl i))| ≤ J.bxQ) :
    (∀ t ∈ Icc (0 : ℝ) H,∀ i,
      |mindActivity (G.state (T+Lb+t)) i-J.curve M t i| ≤ J.activityError) ∧
    (∀ t ∈ Icc (0 : ℝ) H,∀ i,
      |(mindActivity (G.state (T+Lb+t)) i+P.cv*mindValue (G.state (T+Lb+t)) i 1 ())-
        J.score M t i| ≤ J.scoreError) := by
  have hΔ : 0 ≤ J.valueError :=
    (abs_nonneg _).trans (hv (T+Lb) ⟨le_rfl,by linarith [H.coe_nonneg]⟩ 0 0)
  have hd0 : 0 ≤ P.blankError C.X C.K J.bxB Lb :=
    (show 0 ≤ mindActivity (G.state (T+Lb)) 0 from (G.realPath _).property.1 0).trans (hstart 0)
  have hQu : 0 ≤ J.Qu := by linarith [J.Qu_one]
  have he : 0 ≤ J.targetError := by
    have hR := P.R_pos
    have hσ := P.activity.σ_pos
    have hK := C.K_pos
    have hX := C.X_nonneg
    unfold ReadCertificate.targetError
    positivity
  have htarget (s : ℝ) (hs : s ∈ Ioc (T+Lb : ℝ) (T+Lb+H)) (i : Port d) :
      |G.target i s-J.target M i| ≤ J.targetError := by
    change |normalizedTarget G.data.activity.σ G.data.activity.g
      (assembledInputs G.data (G.input s) (G.pulse s) (G.state s)) i-J.target M i| ≤ _
    rw [hdata,hin s hs,hpulse s hs]
    exact P.read_target_error (G.state s) (G.realPath s).property
      (P.queryInput M background) (fun i ↦ C.terminal i 0)
      hQu C.K_pos.le C.X_nonneg hΔ (P.queryInput_bound M hb J.Qu_one J.background_le)
      C.terminal_branch (hx s hs) (hW s hs) (fun j ↦ hv s ⟨hs.1.le,hs.2⟩ j 0) i
  have ha : 0 ≤ (T+Lb : ℝ) := add_nonneg T.coe_nonneg Lb.coe_nonneg
  have hact := native_read_activity G ha H.coe_nonneg hd0 he J.bxQ_pos.le
    (J.target M) (fun _ ↦ le_max_right _ _) hstart hn htarget
  have hact' : ∀ t ∈ Icc (0 : ℝ) H,∀ i,
      |mindActivity (G.state (T+Lb+t)) i-J.curve M t i| ≤ J.activityError := by
    intro t ht i
    have hh := hact t ht i
    rw [hdata] at hh
    exact hh
  refine ⟨hact',?_⟩
  intro t ht i
  have hv' := hv (T+Lb+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ i 1
  have hid : (mindActivity (G.state (T+Lb+t)) i+P.cv*mindValue (G.state (T+Lb+t)) i 1 ())-
      J.score M t i=(mindActivity (G.state (T+Lb+t)) i-J.curve M t i)+
        P.cv*(mindValue (G.state (T+Lb+t)) i 1 ()-C.terminal i 1) := by
    unfold ReadCertificate.score
    ring
  rw [hid]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos P.cv_pos]
  exact add_le_add (hact' t ht i) (mul_le_mul_of_nonneg_left hv' P.cv_pos.le)

end
end MindFormal.A617Judgment.SupportLearning.Parameters
