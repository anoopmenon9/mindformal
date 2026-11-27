import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.RelSeries
import Mathlib.Tactic
set_option linter.style.header false

/-! Fixed executable support, with recurrence and positive finite-path
support stated separately. No terminal distribution is supplied. -/

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set

def Sink {X : Type*} (edge : X → X → Prop) (x : X) : Prop := ¬ ∃ y, edge x y

def Supported {X : Type*} (edge : X → X → Prop) (x : ℕ → X) : Prop :=
  ∀ m, x (m+1) = x m ∨ edge (x m) (x (m+1))

def Recurrent {X : Type*} (edge : X → X → Prop) (x : ℕ → X) : Prop :=
  ∀ m, (∃ y, edge (x m) y) → ∃ n, m ≤ n ∧ x (n+1) ≠ x n

theorem supported_reachable {X : Type*} {edge : X → X → Prop} {x : ℕ → X}
    (hs : Supported edge x) (m : ℕ) : Relation.ReflTransGen edge (x 0) (x m) := by
  induction m with
  | zero => exact .refl
  | succ m ih =>
    rcases hs m with he | he
    · simpa only [he] using ih
    · exact ih.tail he

theorem sink_stays {X : Type*} {edge : X → X → Prop} {x : ℕ → X}
    (hs : Supported edge x) {m : ℕ} (hz : Sink edge (x m)) :
    ∀ n, m ≤ n → x n = x m := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rcases hs n with he | he
    · exact he.trans ih
    · exact False.elim (hz ⟨_, ih ▸ he⟩)

theorem recurrent_terminal {X : Type*} {edge : X → X → Prop} (rank : X → ℕ)
    (hdrop : ∀ a b, edge a b → rank b < rank a) {x : ℕ → X}
    (hs : Supported edge x) (hr : Recurrent edge x) :
    ∃ m, Sink edge (x m) ∧ ∀ n, m ≤ n → x n = x m := by
  classical
  have hex : ∃ d, ∃ m, rank (x m) = d := ⟨_, 0, rfl⟩
  obtain ⟨m, hm⟩ := Nat.find_spec hex
  have hmin (n : ℕ) : rank (x m) ≤ rank (x n) := by
    rw [hm]
    exact Nat.find_min' hex ⟨n, rfl⟩
  have hconst : ∀ n, m ≤ n → x n = x m := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rcases hs n with he | he
      · exact he.trans ih
      · have hd := hdrop _ _ he
        have hm' := hmin (n+1)
        rw [ih] at hd
        omega
  refine ⟨m, ?_, hconst⟩
  intro hout
  obtain ⟨n, hn, hchange⟩ := hr m hout
  exact hchange ((hconst (n+1) (by omega)).trans (hconst n hn).symm)

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The support condition is the positive probability of reaching each
finite supported path's endpoint. A full positive cylinder condition implies
this by monotonicity; no independent encounters are assumed. -/
theorem reachable_sink_iff (edge : X → X → Prop) (rank : X → ℕ)
    (hdrop : ∀ a b, edge a b → rank b < rank a)
    (initial target : X) (x : ℕ → Ω → X)
    (hstart : ∀ ω, x 0 ω = initial)
    (hlaw : ∀ᵐ ω ∂μ, Supported edge (fun m ↦ x m ω))
    (hrec : ∀ᵐ ω ∂μ, Recurrent edge (fun m ↦ x m ω))
    (hpositive : ∀ y, Relation.ReflTransGen edge initial y →
      0 < μ {ω | ∃ m, x m ω = y}) :
    (∀ᵐ ω ∂μ, ∃ m, ∀ n, m ≤ n → x n ω = target) ↔
      ∀ y, Relation.ReflTransGen edge initial y → Sink edge y → y = target := by
  constructor
  · intro ht y hy hz
    by_contra hyt
    have hnull : ∀ᵐ ω ∂μ, ¬ ∃ m, x m ω = y := by
      filter_upwards [hlaw, ht] with ω hs ⟨k, hk⟩
      rintro ⟨m, hm⟩
      have hstay := sink_stays hs (hm.symm ▸ hz) (max m k) (le_max_left _ _)
      have htarget := hk (max m k) (le_max_right _ _)
      exact hyt (hm.symm.trans (hstay.symm.trans htarget))
    exact (ne_of_gt (hpositive y hy)) (by simpa only [not_not] using ae_iff.mp hnull)
  · intro hunique
    filter_upwards [hlaw, hrec] with ω hs hr
    obtain ⟨m, hm, hstay⟩ := recurrent_terminal rank hdrop hs hr
    have hreach := supported_reachable hs m
    rw [hstart] at hreach
    have ht := hunique (x m ω) hreach hm
    exact ⟨m, fun n hn ↦ (hstay n hn).trans ht⟩

end
end MindFormal.A595Trade
