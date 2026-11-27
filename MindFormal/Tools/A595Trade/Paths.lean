import MindFormal.Tools.A595Trade.Graph
set_option linter.style.header false

namespace MindFormal.A595Trade
noncomputable section
open MeasureTheory Set

/-- A particular finite executable support path, retaining its edges. -/
inductive SupportPath {X : Type*} (edge : X → X → Prop) (initial : X) : X → Type _
  | nil : SupportPath edge initial initial
  | snoc {a b : X} (path : SupportPath edge initial a) (step : edge a b) :
      SupportPath edge initial b

def SupportPath.Seen {X : Type*} {edge : X → X → Prop} {initial : X} :
    {y : X} → SupportPath edge initial y → (ℕ → X) → ℕ → Prop
  | _, .nil, x, m => x m = initial
  | y, .snoc path _, x, m => x m = y ∧ ∃ n < m, path.Seen x n

theorem supportPath_exists {X : Type*} {edge : X → X → Prop} {initial y : X}
    (h : Relation.ReflTransGen edge initial y) : Nonempty (SupportPath edge initial y) := by
  induction h with
  | refl => exact ⟨.nil⟩
  | tail h step ih =>
    obtain ⟨p⟩ := ih
    exact ⟨.snoc p step⟩

theorem SupportPath.seen_last {X : Type*} {edge : X → X → Prop} {initial y : X}
    (p : SupportPath edge initial y) (x : ℕ → X) {m : ℕ} (h : p.Seen x m) : x m = y := by
  cases p with
  | nil => exact h
  | snoc p step => exact h.1

theorem positive_path_endpoint {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {edge : X → X → Prop} {initial : X} (x : ℕ → Ω → X)
    (hp : ∀ y, ∀ p : SupportPath edge initial y,
      0 < μ {ω | ∃ m, p.Seen (fun n ↦ x n ω) m}) :
    ∀ y, Relation.ReflTransGen edge initial y → 0 < μ {ω | ∃ m, x m ω = y} := by
  intro y hy
  obtain ⟨p⟩ := supportPath_exists hy
  apply (hp y p).trans_le (measure_mono ?_)
  rintro ω ⟨m,hm⟩
  exact ⟨m,p.seen_last _ hm⟩

end
end MindFormal.A595Trade
