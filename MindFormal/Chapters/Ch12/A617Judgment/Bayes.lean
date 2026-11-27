import MindFormal.Example.A617Judgment.EpisodeLastEvidence
import MindFormal.Example.A617Judgment.EpisodePulseBayesBound
import MindFormal.Tools.A617Judgment.EpisodeRevealingLaw
import MindTag
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory Matrix Episodes EpisodeFamily
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω G : Type*} [MeasurableSpace Ω] [Fintype G] [Nonempty G]
    {N : ℕ} [NeZero N]
local instance : DecidableEq (G ⊕ G) := Classical.decEq _

/-- 15.9.55; L620. PN4's constructive B3 corner retains the full finite
NC1/PN1 acquisition and uninterrupted PN3 update. The physical finite case
law has joint E,H mass P(E,H)/n, F is H itself, and an independent fair
selector chooses the reported feature type. Its observed evidence/outcome
table is P followed by I, with l=2n, N=3n and balanced exposures. On every
queried positive-mass pair E=e,F=j, B1 is exactly the indicator of H=j.
For every positive accuracy and failure allowance, finite native settings
are constructed from zero with both II writers, positive original noises,
the complete normalization pool, full occupation counts and continuing
writes throughout the blank and both pulses. No posterior coefficient,
successful read or erasure is assumed. The returned read is the fixed
positive PN1 unit. The additional universally certified B5 event pays the
actual preceding state, exponential contraction and live matrix/noise bill;
its frozen-rest error omits settling and live-read costs exactly as printed.
Accepted information obstructions and optional independence tests are
retained separately; this positive construction uses F=H, not independence
of E and F. The learned comparison is not asserted to be a stochastic mean. -/
@[clause "15.9" 55]
theorem result_15_9_55_L620
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (P : G → G → ℝ) (hp : ∀ e h, 0 ≤ P e h)
    (hrows : ∀ e, ∑ h, P e h = 1) (hcols : ∀ h, ∑ e, P e h = 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (label : (G ⊕ G) ⊕ G ≃ Fin N) :
    let R := revealingTable P hp hrows hcols a b ha hb
    R.Balanced ∧ N=3*Fintype.card G ∧
      (∀ p, (revealingCaseLaw P hp hrows p).toReal=revealingCaseMass P p) ∧
      (∀ e h k, revealingCaseMass P (e,h,k)=(P e h/(Fintype.card G : ℝ))*(1/2)) ∧
      (∀ e h, (∑ p : G × G × Bool,
        if revealingReport p=e ∧ p.2.1=h then revealingCaseMass P p else 0)=
          (1/(2*(Fintype.card G : ℝ)))*revealingPosterior P e h) ∧
      (∀ e j i, 0 < P e j →
        P e i*(if i=j then 1 else 0)/(∑ k, P e k*(if k=j then 1 else 0))=
          (if i=j then 1 else 0 : ℝ)) ∧
      ∀ (q : ℝ≥0) (hq : 0 < (q : ℝ))
        (hcap : ∀ i, -(q : ℝ) ≤ (presentationGenerator R label).Q i i)
        (clock : ClockRealization B q ((presentationGenerator R label).markLaw q hq hcap)),
        (∀ (ε qfail : ℝ), 0 < ε → 0 < qfail → ∀ initial,
          NativeLastEvidenceRead B hB R label q hq hcap clock ε qfail initial) ∧
        (∀ (C : TrainingRead (presentationGenerator R label) (presentationOccupancy R label)),
          (∀ i j, 0 ≤ C.G i j) → ∀ (Hpulse : ℝ≥0), C.J.H=Hpulse+Hpulse →
          ∀ {K : ℕ} (hTK : (C.T : ℝ) < K) (initial : Fin N) (e f : G ⊕ G),
            NativePulseBayesBound B hB R label q hq hcap clock C Hpulse hTK initial e f) := by
  intro R
  have hbal : R.Balanced := revealingTable_balanced P hp hrows hcols a b ha hb
  refine ⟨hbal,?_,revealingCaseLaw_atom P hp hrows,
    revealing_selector_independent P,revealing_report_joint P hcols,
    revealing_joint_posterior P,?_⟩
  · have hc := Fintype.card_congr label
    simp only [Fintype.card_sum,Fintype.card_fin] at hc
    omega
  intro q hq hcap clock
  exact ⟨fun ε qfail hε hqfail initial ↦
    finite_last_evidence_read B hB R label hbal q hq hcap clock hε hqfail initial,
    fun C hG Hpulse hH _ hTK initial e f ↦
      pulse_bayes_bound_event B hB R label hbal q hq hcap clock C hG Hpulse hH hTK initial e f⟩

end
end MindFormal.A617Judgment
