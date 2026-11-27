/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Chapters.Ch07Concepts.A718AcquiredConcepts.Parameters
import MindFormal.Chapters.Ch07Concepts.A718AcquiredConcepts.FourPortNative
import MindFormal.Example.A718AcquiredConcepts.FourPortGeometry
import MindTag

/-! Acquired distinctions, genuine fine loss and both native level orderings. -/

namespace MindFormal.A718AcquiredConcepts
noncomputable section
open Set MeasureTheory AstraCarried A699Shared FourPort
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

def FourPortWholeFamily (P : Parameters) : Prop :=
  ∃ (t : ℝ) (ht : 3 < t) (α : ℚ) (hα : 0 < α) (H : ℝ≥0), 0 < H ∧
    ∃ (U : ℝ) (hU : 0 < U), FourPortGeometry P t (by linarith) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 / 10 → FullNativeFourPort (Ω := Ω)
        (withAwareness P α hα.le) t (by linarith) U hU (singleLaunch P) H α ε

theorem four_port_whole_family (P : Parameters) (hrate : P.rate = 1) :
    FourPortWholeFamily (Ω := Ω) P := by
  obtain ⟨t, ht, α, hα, H, hH, U, hU, hall⟩ := four_port_native (Ω := Ω) P hrate
  refine ⟨t, ht, α, hα, H, hH, U, hU, four_port_geometry P t (by linarith), ?_⟩
  intro ε hε hε1
  have hb := hall ε hε (by linarith)
  have hD : (fun j : Fin 4 ↦ Calendar.pulseThen (cueActivity {feature j} U)
      (readInput j) (cueActivity_nonnegative _ hU.le)
      (cueActivity_nonnegative _ (by norm_num)) (singleLaunch P)) =
      fun j : Fin 4 ↦ probe U hU.le (singleLaunch P) (j : ℝ) := by
    funext j
    exact (probe_integer _ _ _ j).symm
  rw [hD] at hb
  exact full_native_four_port _ t (by linarith) U hU (singleLaunch P) H
    (by exact_mod_cast hα) hε hε1 hb

/-- G06's strict public component, at the same primitive CT1 subclass.
The enhanced family above additionally exposes its uniform read and bill. -/
def G06StrictFamily (P : Parameters) : Prop :=
  ∃ (t : ℝ) (ht : 3 < t) (α : ℚ) (hα : 0 < α) (H : ℝ≥0), 0 < H ∧
    ∃ (U : ℝ) (hU : 0 < U), ∀ ε : ℝ, 0 < ε → ε < 1 / 10 →
      StrictBattery (Ω := Ω) (withAwareness P α hα.le) t (by linarith)
        U hU (singleLaunch P) H α ε

/-- 10.14.8; L719. P: CT1's constructed ten-content minds, four sensed
feature ports, four fine wholes and L/R, ONE action-independent triangular
physical encoder on [0,3], the same before/after formation and at all levels.
H: any completed original finite Brownian ground and 0<epsilon<1/10; the
existential trace rate one is a choice, with positive rational gain and
strictly positive independent activity/relation/value innovations common to
the complete finite battery. No acquired bank, calibration or chance is input.
C: positively priced full-II zero-bank programs and computed D4 traces, actual
native pulse/read first labels with fixed priority, closed apertures and
missing mass. Complete-history conditional label products precede averaging;
the explicit disagreement and excess integrals retain the none atom.
On one enlarged deadline the genuine untrained law is (r/2,r/2,1-r),
1/2<=r<=1, D0=2r-3r^2/2 in [1/2,2/3], X0=0. Coarse acquisition strictly
increases across(1,2) and decreases within(0,1), which have equal physical
distance one. Fine training followed by two long finite coarse formations
strictly lowers BOTH D and X for (0,1) in the SAME six-label alphabet.
At dose three both complete-pool shares exceed 1/10, fine distinguishes
(0,1) while coarse merges; at long finite dose fine records on (1,2) are
missing while coarse distinguishes. Both native level orders and their
probability bounds are explicit. The coefficient exponentials, whole pool,
negative old fine links and full limiting shares are retained. All pulse
writes, III, D4, positive original noises and native focus/action rules
continue. Every history has its actual past entrance, CT1 product/energy
price and positive joint read price. The label-only matching interpretation
requires latency tolerance at least its aperture; no finer-tolerance or
universal level ranking is asserted. -/
@[clause "10.14" 8]
theorem result_10_14_8_L719 :
    FourPortWholeFamily (Ω := Ω) witnessParameters ∧
    G06StrictFamily (Ω := Ω) witnessParameters ∧
    (∀ (H : ℝ≥0) (tolerance s t : ℝ), (H : ℝ) ≤ tolerance →
      s ∈ Icc 0 (H : ℝ) → t ∈ Icc 0 (H : ℝ) → ∀ i j : Fin 6,
        (i = j ∧ |s - t| ≤ tolerance) ↔ i = j) := by
  refine ⟨four_port_whole_family _ rfl, four_port_strict _ rfl, ?_⟩
  intro H tolerance s t htol hs ht i j
  exact aperture_matching H tolerance s t htol hs ht i j

end
end MindFormal.A718AcquiredConcepts
