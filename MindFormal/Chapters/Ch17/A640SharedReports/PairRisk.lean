import MindTag
import MindFormal.Tools.A640SharedReports.PairRisk

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section

/-- KM1.6 / L642. P: the printed calibrated two fair independent sign channels,
with fixed task coefficients z,a,b,c and an arbitrary implemented AA forecast
f of its retained A bit. H: precisely this comparison channel, with all
randomness used by a decoder included in its record. Supplied steps: none.
C: averaging all four equiprobable cases gives missing risk b²+c² plus
the actual nonnegative squared discrepancy from z+aS. The implementation
need not be the posterior; this does not assign a channel to a native pair.
Independent private randomization is covered pointwise and then averaged. -/
@[clause "19.28" 18]
theorem result_19_28_18_L642 (z a b c : ℝ) (f : Bool → ℝ) :
    loss4 (task z a b c) (fun p _ ↦ f p)=b^2+c^2+pairDA z a f ∧ 0≤pairDA z a f :=
  ⟨pair_A z a b c f,(pair_discrepancy_nonnegative z a b f f).1⟩

/-- KM1.6 / L642. P: the same fair independent sign task and a BB forecast
of its retained B bit. H: the printed calibrated channel only. Steps: none.
C: missing risk a²+c² plus its actual nonnegative execution discrepancy;
the full task, fixed units and implemented forecast remain in the formula. -/
@[clause "19.28" 19]
theorem result_19_28_19_L642 (z a b c : ℝ) (f : Bool → ℝ) :
    loss4 (task z a b c) (fun _ q ↦ f q)=a^2+c^2+pairDB z b f ∧ 0≤pairDB z b f :=
  ⟨pair_B z a b c f,(pair_discrepancy_nonnegative z a b f f).2⟩

/-- KM1.6 / L642. P: both calibrated bits retained in the mixed report and
an arbitrary implemented forecast. H: the printed fair channel. Steps: none.
C: its posterior is exactly the task itself; total squared loss is exactly
the nonnegative discrepancy from that posterior, with zero missing risk. -/
@[clause "19.28" 20]
theorem result_19_28_20_L642 (z a b c : ℝ) (f : Bool → Bool → ℝ) :
    loss4 (task z a b c) f=0+loss4 (task z a b c) f ∧ 0≤loss4 (task z a b c) f := by
  simpa using pair_mixed z a b c f

/-- KM1.6 / L642. P: all three implemented reads of one fixed calibrated
task. H: the explicit independent fair channels; no native performance is
assumed. Steps: none. C: the mixed protocol beats both homogeneous reads
exactly when both printed missing-risk versus discrepancy inequalities hold. -/
@[clause "19.28" 21]
theorem result_19_28_21_L642 (z a b c : ℝ) (f g : Bool → ℝ) (h : Bool → Bool → ℝ) :
    (loss4 (task z a b c) h<loss4 (task z a b c) (fun p _ ↦ f p) ∧
      loss4 (task z a b c) h<loss4 (task z a b c) (fun _ q ↦ g q)) ↔
    (loss4 (task z a b c) h-pairDA z a f<b^2+c^2 ∧
      loss4 (task z a b c) h-pairDB z b g<a^2+c^2) := mixed_better_iff z a b c f g h

/-- KM1.6 / L642. P: the same task, channels and implemented forecasts.
H: printed comparison channel. Steps: none. C: reversing either strict
inequality makes that homogeneous protocol strictly better. -/
@[clause "19.28" 22]
theorem result_19_28_22_L642 (z a b c : ℝ) (f g : Bool → ℝ) (h : Bool → Bool → ℝ) :
    (b^2+c^2<loss4 (task z a b c) h-pairDA z a f ↔
      loss4 (task z a b c) (fun p _ ↦ f p)<loss4 (task z a b c) h) ∧
    (a^2+c^2<loss4 (task z a b c) h-pairDB z b g ↔
      loss4 (task z a b c) (fun _ q ↦ g q)<loss4 (task z a b c) h) := reversed_pair z a b c f g h

/-- KM1.6 / L642. P: the same fixed task and implemented read instruments.
H: printed calibrated channels. Steps: none. C: equality in either task
comparison is exactly equality of the corresponding full risks. -/
@[clause "19.28" 23]
theorem result_19_28_23_L642 (z a b c : ℝ) (f g : Bool → ℝ) (h : Bool → Bool → ℝ) :
    (loss4 (task z a b c) h-pairDA z a f=b^2+c^2 ↔
      loss4 (task z a b c) h=loss4 (task z a b c) (fun p _ ↦ f p)) ∧
    (loss4 (task z a b c) h-pairDB z b g=a^2+c^2 ↔
      loss4 (task z a b c) h=loss4 (task z a b c) (fun _ q ↦ g q)) := tied_pair z a b c f g h

end
end MindFormal.A640SharedReports
