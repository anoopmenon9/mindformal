import MindFormal.Run.A641Practice.NativeEnvelopes

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set
open scoped BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def traceEnvelope (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (ρ : Λ → ℝ) (level t : ℝ) : ℝ :=
  ∑ l, ρ l*(Real.exp (-G.data.rate l*t)*mindTrace (G.state 0) i l+
    level*(1-Real.exp (-G.data.rate l*t)))

theorem weighted_trace_enclosure (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (ρ : Λ → ℝ) {ell U t : ℝ} (ht : 0 ≤ t) (hρ : ∀ l, 0 ≤ ρ l)
    (hrate : ∀ l, 0 ≤ G.data.rate l)
    (hx : ∀ s ∈ Icc 0 t, ell ≤ G.x s i ∧ G.x s i ≤ U) :
    traceEnvelope G i ρ ell t ≤ ∑ l, ρ l*mindTrace (G.state t) i l ∧
    (∑ l, ρ l*mindTrace (G.state t) i l) ≤ traceEnvelope G i ρ U t := by
  constructor
  · exact Finset.sum_le_sum (fun l _ ↦ mul_le_mul_of_nonneg_left
      (actual_trace_enclosure G i l ht (hrate l) hx).1 (hρ l))
  · exact Finset.sum_le_sum (fun l _ ↦ mul_le_mul_of_nonneg_left
      (actual_trace_enclosure G i l ht (hrate l) hx).2 (hρ l))

/-- The finite exponential sums are bounds on the actual trace, for both
signed subclasses and arbitrarily many declared trace rates. -/
structure WeightedDeparture (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (ρ : Λ → ℝ) (positive : Bool) (a H ell U UI Qmin z noise : ℝ) where
  requirement : RequiredRaw G.data.transform G.data.activity.g z Qmin
  start : 0 ≤ a
  duration : a ≤ H
  level : 0 < z
  level_range : z < 1-G.data.activity.g
  weights : ∀ l, 0 ≤ ρ l
  rates : ∀ l, 0 ≤ G.data.rate l
  residue : ∀ r, G.data.residue r=if positive then ∑ l, ρ l*r l else -(∑ l, ρ l*r l)
  activity : ∀ s ∈ Icc 0 H, ell ≤ G.x s i ∧ G.x s i ≤ U
  rest : ∀ s ∈ Ioc a H, restInput G.data (G.input s) (G.pulse s) (G.state s) i ≤ UI
  rivals : ∀ s ∈ Ioc a H, Qmin ≤ rivalPool G.data (G.input s) (G.pulse s) (G.state s) i
  raw_bound : ∀ s ∈ Ioc a H,
    UI+(if positive then traceEnvelope G i ρ U s else -traceEnvelope G i ρ ell s) ≤ requirement.raw
  noise_nonnegative : 0 ≤ noise
  innovation : ∀ s ∈ Icc a H,
    |G.driver s.toNNReal (.inr (.inl i))-G.driver a.toNNReal (.inr (.inl i))| ≤ noise

namespace WeightedDeparture
variable {G : PhysicalGlobalData N n T Λ} {i : Fin N} {ρ : Λ → ℝ} {positive : Bool}
    {a H ell U UI Qmin z noise : ℝ}
    (Q : WeightedDeparture G i ρ positive a H ell U UI Qmin z noise)
include Q

theorem target_cap {s : ℝ} (hs : s ∈ Ioc a H) : G.target i s ≤ z := by
  have ht := weighted_trace_enclosure G i ρ (Q.start.trans hs.1.le) Q.weights Q.rates
    (fun t ht ↦ Q.activity t ⟨ht.1,ht.2.trans hs.2⟩)
  apply target_upper_from_raw G.data (G.input s) (G.pulse s) (G.state s) i
    Q.level Q.level_range Q.requirement (Q.rivals s hs)
  rw [Q.residue]
  have hr := Q.rest s hs
  have hbound := Q.raw_bound s hs
  cases positive <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hbound ⊢ <;>
    linarith [ht.1,ht.2]

theorem window : ActivityWindow G i a H 0 z noise := {
  start := Q.start
  duration := Q.duration
  low_nonnegative := le_rfl
  high_nonnegative := Q.level.le
  ordered := Q.level.le
  noise_nonnegative := Q.noise_nonnegative
  target s hs := ⟨(G.target_bounds i s).1,Q.target_cap hs⟩
  innovation := Q.innovation
  }

end WeightedDeparture
end
end MindFormal.A641Practice
