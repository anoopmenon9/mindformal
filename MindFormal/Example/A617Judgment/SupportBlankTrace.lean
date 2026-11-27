import MindFormal.Example.A617Judgment.SupportBlankActivity
import MindFormal.Run.A617Judgment.SupportTraceFrom
import MindFormal.Tools.A617Judgment.SupportTraceEnvelope
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.Parameters
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] (P : Parameters d)

omit [NeZero d]

theorem blank_trace_enclosure (G : PhysicalGlobalData (d + 3) 2 Unit Unit)
    (hdata : G.data = canonicalPresenceData P.mind.drift)
    {a h X K b : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hX : 0 ≤ X) (hK : 0 ≤ K)
    (hb : 0 ≤ b) (hL : P.blankRate K < 1)
    (hstart : ∀ i, mindActivity (G.state a) i ≤ X)
    (hrstart : ∀ i, mindTrace (G.state a) i () ≤ X)
    (hW : ∀ t ∈ Ioc a (a + h), ∀ i j, |mindRelation (G.state t) i j| ≤ K)
    (hu : ∀ t ∈ Ioc a (a + h), G.input t = 0)
    (hq : ∀ t ∈ Ioc a (a + h), G.pulse t = 0)
    (hnoise : ∀ t ∈ Icc a (a + h), ∀ i,
      |G.driver t.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ t ∈ Icc 0 h,∀ i,mindTrace (G.state (a+t)) i () ≤
      blankREnvelope X P.rate (min P.rate (P.activity.ν*(1-P.blankRate K)))
        (P.blankFloor K b) t := by
  have he : 0 ≤ P.blankFloor K b := by unfold blankFloor; positivity
  have hx := P.blank_enclosure G hdata ha hh hX hK hb hL hstart hW hu hq hnoise
  intro t ht i
  rw [native_trace_convolution_from G i () ha ht.1,hdata]
  apply trace_envelope P.rate_pos ht.1 (min_le_left _ _) (min_le_right _ _)
    hX he (hrstart i) (fun s ↦ mindActivity (G.state (a+s)) i)
    (by dsimp only [mindActivity]; fun_prop)
  intro s hs
  simpa only [blankError,blankXEnvelope,neg_mul] using hx s ⟨hs.1,hs.2.trans ht.2⟩ i

end
end MindFormal.A617Judgment.SupportLearning.Parameters
