import MindFormal.Run.A630MenuSearch.InputRate
import MindFormal.Tools.A630MenuSearch.Absolute
import MindFormal.Run.A595Trade.Contracts
set_option linter.style.header false
namespace MindFormal.A630MenuSearch
noncomputable section
open MeasureTheory Set GroupsWorld
open scoped BigOperators
attribute [local instance] Classical.decEq
variable {N n : ℕ} {T Λ : Type*} [Fintype Λ]

omit [Fintype Λ] in
/-- The nonsmooth branch uses derivatives of the actual AC
compositions; the integrated rate therefore retains all learning. -/
theorem reference_absolute (d : MindDriftData (Fin N) n T Λ)
    (u q : ℝ → Fin N → ℝ) (s : ℝ → MindState (Fin N) n T Λ)
    (i : Fin N) {a b : ℝ}
    (he : AbsolutelyContinuousOnInterval
      (fun t ↦ d.drive (u t i) (q t i) (mindValue (s t) i)) a b)
    (hr : AbsolutelyContinuousOnInterval (fun t ↦ d.residue (mindTrace (s t) i)) a b)
    (hW : ∀ j, AbsolutelyContinuousOnInterval (fun t ↦ mindRelation (s t) i j) a b)
    (hx : ∀ j, AbsolutelyContinuousOnInterval (fun t ↦ mindActivity (s t) j) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ rawRead d (u t) (q t) (s t) i) a b :=
  (he.add hr).add (absolute_sum _ (fun j ↦ (hW j).fun_mul (hx j)))

theorem reference_integrated_rate (d : MindDriftData (Fin N) n T Λ)
    (u q : ℝ → Fin N → ℝ) (s : ℝ → MindState (Fin N) n T Λ)
    (i : Fin N) {a b : ℝ}
    (he : AbsolutelyContinuousOnInterval
      (fun t ↦ d.drive (u t i) (q t i) (mindValue (s t) i)) a b)
    (hr : AbsolutelyContinuousOnInterval (fun t ↦ d.residue (mindTrace (s t) i)) a b)
    (hW : ∀ j, AbsolutelyContinuousOnInterval (fun t ↦ mindRelation (s t) i j) a b)
    (hx : ∀ j, AbsolutelyContinuousOnInterval (fun t ↦ mindActivity (s t) j) a b)
    (hs : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt s (assembledDrift d (u t) (q t) (s t)) t) :
    rawRead d (u b) (q b) (s b) i-rawRead d (u a) (q a) (s a) i =
      ∫ t in a..b,
        deriv (fun z ↦ d.drive (u z i) (q z i) (mindValue (s z) i)) t+
        deriv (fun z ↦ d.residue (mindTrace (s z) i)) t+
        ∑ j, (mindActivity (s t) j*assembledDrift d (u t) (q t) (s t) (.inl (i,j))+
          d.activity.ν*mindRelation (s t) i j*
            (normalizedTarget d.activity.σ d.activity.g (assembledInputs d (u t) (q t) (s t)) j-
              mindActivity (s t) j)) := by
  rw [← (reference_absolute d u q s i he hr hW hx).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hs, he.ae_differentiableAt, hr.ae_differentiableAt] with t hs he hr ht
  exact (reference_input_rate d u q s i (hs (uIoc_subset_uIcc ht))
    (he (uIoc_subset_uIcc ht)).hasDerivAt (hr (uIoc_subset_uIcc ht)).hasDerivAt).deriv

omit [Fintype Λ] in
/-- Actual world/focus ledgers telescope into continuous pieces and
literal drive jumps. Every affected normalization-pool row pays its jump. -/
theorem input_event_accounting (d : MindDriftData (Fin N) n T Λ)
    (s : ℕ → MindState (Fin N) n T Λ) (u q : ℕ → Fin N → ℝ) (m : ℕ) (i : Fin N) :
    rawRead d (u m) (q m) (s m) i-rawRead d (u 0) (q 0) (s 0) i =
      ∑ j ∈ Finset.range m,
        ((rawRead d (u j) (q j) (s (j+1)) i-rawRead d (u j) (q j) (s j) i)+
          (d.drive (u (j+1) i) (q (j+1) i) (mindValue (s (j+1)) i)-
            d.drive (u j i) (q j i) (mindValue (s (j+1)) i))) := by
  have h := A595Trade.EventReadLaw_proved
    (fun x p ↦ rawRead d p.1 p.2 x i) s (fun j ↦ (u j,q j)) m
  simpa only [raw_event_jump] using h

end
end MindFormal.A630MenuSearch
