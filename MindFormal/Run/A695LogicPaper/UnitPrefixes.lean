import MindFormal.Run.A695LogicPaper.UnitNormal
import MindFormal.Run.A695LogicPaper.UnitInverse

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Units
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ b, Fintype (V b)] [∀ b, Fintype (Λ b)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- A genuine stopped native prefix. Its continuous extensions beyond the
stop are not required to solve the equation. This permits the usual
localized prefixes even when a maximal lifetime is finite. -/
structure NativePrefix (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) where
  observed : ObservedContinuation μ ℱ A N n V Λ J
  admitted : ∀ b, HSInstanceAdmission (observed.member b)
  normal : observed.NormalPush
  floor : NativeFloor normal
  equation : observed.EquationWindow hB H
  receipts : observed.CausalReceipts

namespace NativePrefix
variable {H K : ℝ≥0}
  (P : NativePrefix (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB H)

/-- The full native stopped equation and its complete causal data are
transported before any nonexplosion assumption is made. -/
def rescale (a : ℝ) (ha : 0 < a) :
    NativePrefix (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB H where
  observed := Units.observed P.observed a ha
  admitted b := admission (P.admitted b) a ha
  normal := prefixNormal P.observed P.normal P.floor a ha
  floor := prefix_floor P.observed P.normal P.floor a ha
  equation := window P.observed P.admitted a ha P.equation
  receipts := Units.receipts P.observed a ha P.receipts

/-- Extension retains the complete entering clocks and the causal world,
and agrees on the state, push and actual received input on the old stop.
No ordinary-state Markov property is used. -/
structure Extends
    (Q : NativePrefix (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB K) : Prop where
  member : ∀ b, Q.observed.member b = P.observed.member b
  world : Q.receipts.emit = P.receipts.emit
  release : Q.observed.release = P.observed.release
  pulse : Q.observed.pulseRemaining = P.observed.pulseRemaining
  time : ∀ ω, P.equation.time ω ≤ Q.equation.time ω
  path : ∀ ω b t, t ≤ P.equation.time ω → Q.observed.path b t ω = P.observed.path b t ω
  push : ∀ ω b t, t ≤ P.equation.time ω → Q.observed.push b t ω = P.observed.push b t ω
  input : ∀ ω t, t ≤ P.equation.time ω → Q.observed.input t ω = P.observed.input t ω

variable {P}

theorem extends_rescale
    {Q : NativePrefix (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB K}
    (h : P.Extends Q) (a : ℝ) (ha : 0 < a) :
    (P.rescale a ha).Extends (Q.rescale a ha) where
  member b := congrArg (fun I ↦ UnitTransport.rescale I a ha) (h.member b)
  world := h.world
  release := h.release
  pulse := h.pulse
  time := h.time
  path ω b t ht := congrArg (UnitTransport.state a) (h.path ω b t ht)
  push ω b t ht := congrArg (UnitTransport.state a) (h.push ω b t ht)
  input := h.input

/-- Every extension in the transported instance pulls back to an actual
extension of the original prefix. The inverse is proved on primitives,
not postulated for a selected continuation. -/
theorem extends_pullback (a : ℝ) (ha : 0 < a)
    {Q : NativePrefix (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB K}
    (h : (P.rescale a ha).Extends Q) : P.Extends (Q.rescale a⁻¹ (inv_pos.mpr ha)) where
  member b := by
    change UnitTransport.rescale (Q.observed.member b) a⁻¹ (inv_pos.mpr ha) = P.observed.member b
    rw [h.member b]
    exact inverse_instance (P.admitted b) a ha
  world := h.world
  release := h.release
  pulse := h.pulse
  time := h.time
  path ω b t ht := by
    change UnitTransport.state a⁻¹ (Q.observed.path b t ω) = P.observed.path b t ω
    rw [h.path ω b t ht]
    exact UnitTransport.state_inv ha.ne' _
  push ω b t ht := by
    change UnitTransport.state a⁻¹ (Q.observed.push b t ω) = P.observed.push b t ω
    rw [h.push ω b t ht]
    exact UnitTransport.state_inv ha.ne' _
  input := h.input

/-- A maximal prefix admits no strict extension of its native lifetime. -/
def Maximal (P : NativePrefix (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB H) : Prop :=
  ∀ K (Q : NativePrefix (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB K),
    P.Extends Q → ∀ ω, Q.equation.time ω ≤ P.equation.time ω

theorem maximal_iff (P : NativePrefix (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB H) (a : ℝ) (ha : 0 < a) :
    (P.rescale a ha).Maximal ↔ P.Maximal := by
  constructor
  · intro hm K Q hq ω
    exact hm K (Q.rescale a ha) (extends_rescale hq a ha) ω
  · intro hm K Q hq ω
    exact hm K (Q.rescale a⁻¹ (inv_pos.mpr ha)) (extends_pullback a ha hq) ω

/-- Lifetimes are the supremum of the genuine stopped prefixes, so this
statement includes arbitrary finite maximal lifetimes and the global
value infinity. No deterministic common state cap is introduced. -/
def lifetime (P : (k : ℕ) → NativePrefix (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB k) (ω : Ω) : WithTop ℝ≥0 :=
  ⨆ k, (P k).equation.time ω

theorem lifetime_rescale (P : (k : ℕ) → NativePrefix (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB k) (a : ℝ) (ha : 0 < a) (ω : Ω) :
    lifetime (fun k ↦ (P k).rescale a ha) ω = lifetime P ω := rfl

theorem global_iff (P : (k : ℕ) → NativePrefix (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB k) (a : ℝ) (ha : 0 < a) (ω : Ω) :
    lifetime (fun k ↦ (P k).rescale a ha) ω = ⊤ ↔ lifetime P ω = ⊤ := Iff.rfl

def Compatible (P : (k : ℕ) → NativePrefix (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB k) : Prop := ∀ k l, k ≤ l → (P k).Extends (P l)

theorem compatible_rescale {P : (k : ℕ) → NativePrefix (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) hB k} (hP : Compatible P) (a : ℝ) (ha : 0 < a) :
    Compatible (fun k ↦ (P k).rescale a ha) :=
  fun k l hkl ↦ extends_rescale (hP k l hkl) a ha

end NativePrefix
end
end MindFormal.A695LogicPaper.Units
