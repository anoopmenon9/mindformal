import MindTag
import MindFormal.Run.A595Trade.Contracts
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Trade
/-- 18.33.2, L624 (repair of L596 following S615). P: actual complete native quote and assent continuations,
a named full-state reference on the same activity-floor/unbounded-W/value
domain, and a named unconditioned Gaussian release-score comparison when
the quantitative Gaussian corner is asserted. H: complete finite drift and
loading discrepancies, initial/world error and strict tube clearance;
calibrated guard/score margins covering every output rival, the actual
refractory release, every earlier eligible time and earlier occupied index;
or, for TR3.2, a Gaussian law indexed by the actual output subtype
`QuotingOutput r a`, with bounded mean, positive covariance eigenvalues in
[vmin,vmax] and complete output-score coupling error d except εquote.
No Gaussian, error or qualification premise is imposed on nonoutputs:
their native guard is −1, so any qualified rival is proved to be an output.
Meeting/quote/post-quote assent factors retain their actual conditional
histories, with disjoint meeting-and-first-quote branches. C: the derived
finite enclosure gives literal first native margins; the Gaussian box
centered at threshold+4d for the winner and threshold−2d for every rival
gives, with J = Fintype.card (QuotingOutput r a) = |C_out|,
max(0, (2d)^J/(2πvmax)^(J/2) exp(−J(|threshold|+5d+bμ)^2/(2vmin))
−εquote) for actual native quoting. No bad-event conditioning manufactures
a Gaussian. Entry chance multiplies through the full conditional tower,
and ΣρQγ is bounded by conditional native progress-or-failure probability.
All normal pushes, both writers, vector values, gain, traces, pulses and
returned inputs remain in the finite mismatch bill; omitted effects must
be paid there. Original source J remains unrestricted on given histories;
the finite independent-source enclosure is an explicitly finite instance. -/
@[clause "18.33" 2]
theorem result_18_33_2_L624 :
    ConditionalStageLaw ∧ NativeStageLaw ∧ FiniteEnclosureLaw ∧ EnclosedNativeLaw ∧ GaussianQuoteLaw :=
  ⟨@ConditionalStageLaw_proved, @NativeStageLaw_proved, @FiniteEnclosureLaw_proved,
    @EnclosedNativeLaw_proved, @GaussianQuoteLaw_proved⟩

/-- Compatibility name for the repaired output-indexed statement. The
current public clause tag is `result_18_33_2_L624`. -/
theorem result_18_33_2_L596 :
    ConditionalStageLaw ∧ NativeStageLaw ∧ FiniteEnclosureLaw ∧ EnclosedNativeLaw ∧ GaussianQuoteLaw :=
  result_18_33_2_L624
end MindFormal.A595Trade
