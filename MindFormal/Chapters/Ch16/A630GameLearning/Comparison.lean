import MindTag
import MindFormal.Tools.A630GameLearning.Boundary

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A630GameLearning
noncomputable section
open Set Comparison

/-- 19.23.8, G3--G4; L632. P: the stated four-content comparison, all
preparations, all times, both value kinds and both output rivals. H: the
source comparison has constant complete presence p_z, rates (1,2), unit
horizon/trace rate, delivered reward/cost (1,1/8), entering L reward 1/20,
and signed value read. The native-transfer implication retains exactly its
printed uniform score-error hold; it supplies no native existence or success
premise to the separate witness clauses. Supplied steps: none. C: the full
unsigned bank solves III from the specified entering bank, gives the explicit
G3 signed dose and G4 rival gap, has the analytically proved endpoint margins,
and has exactly one reminder root on (0,1/10). Negative preparations have
positive dose reinforcing L's lead. Finite native score errors
confine possible sign reversals to the band |G4| ≤ 20002 epsilon. Numerical
endpoint/root approximations are neither hypotheses nor certificates. -/
@[clause "19.23" 8]
theorem result_19_23_8_L632 :
    (∀ z : ℝ, (∑ i, presence z i ^ 2) = squareSum z) ∧
    (∀ z i b, bank z 0 i b = entering i b) ∧
    (∀ z t i b, HasDerivAt (fun s ↦ bank z s i b)
      (rate b * presence z i * (delivered b - ∑ j, presence z j * bank z t j b)) t) ∧
    (∀ z t i, bank z t i 0 - bank z t i 1 =
      (if i = 0 then 1/20 else 0) + presence z i * dose z t) ∧
    (∀ z, (bank z 1 1 0 - bank z 1 1 1) - (bank z 1 0 0 - bank z 1 0 1) = gap z) ∧
    (∀ z t, (∫ s in (0 : ℝ)..t, integrand z s) = dose z t) ∧
    (7/10 < dose (1/10) 1 ∧ dose (1/10) 1 < 73/100 ∧
      69/100 < dose (-1/10) 1 ∧ dose (-1/10) 1 < 72/100) ∧
    (9/100 < gap (1/10) ∧ gap (-1/10) < -(188/1000)) ∧
    Continuous gap ∧ StrictMonoOn gap (Icc (0 : ℝ) (1/10)) ∧
    (∃! z : ℝ, z ∈ Ioo (0 : ℝ) (1/10) ∧ gap z = 0) ∧
    (∀ z∈Ico (-(1/10):ℝ) 0,0<dose z 1 ∧ gap z< -(1/20)) ∧
    (∀ z epsilon nativeGap : ℝ, 0 ≤ epsilon → |nativeGap-gap z| ≤ 20002*epsilon →
      (20002*epsilon < gap z → 0 < nativeGap) ∧
      (gap z < -20002*epsilon → nativeGap < 0) ∧
      (nativeGap*gap z ≤ 0 → |gap z| ≤ 20002*epsilon)) :=
  ⟨squareSum_eq, bank_zero, bank_III, signed_bank, score_gap, dose_integral,
    endpoint_doses, endpoint_gaps, gap_continuous, gap_strictMono, unique_boundary,
    fun _ hz ↦ negative_preparation hz,
    fun _ _ _ he herr ↦ transfer_band he herr⟩

end
end MindFormal.A630GameLearning
