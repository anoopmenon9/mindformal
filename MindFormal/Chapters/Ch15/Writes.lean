import MindFormal.Chapters.Ch12.Writers
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- TX1.2 on any actual offer/return interval: both full writers and their
own innovation increments, with every vector rate and every shared residual
term retained. The trace-presence velocity is D4's actual chain expression.
The interval is arbitrary; it need not start at preparation time zero. -/
theorem offer_writes_own (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t0 t1 : ℝ) (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (i j : Fin N) (b : Fin n) (a : T) :
    let G := E.supportHistory ω
    (G.W t1 i j - G.W t0 i j =
      (∫ t in t0..t1, currentGain G.data (G.input t) (G.state t) *
        ((1 - G.data.β) * G.p t j * (G.e t i - ∑ l, G.W t i l * G.x t l) +
          G.data.β * G.x t i * (G.p t j - G.W t i j))) +
      (G.driver t1.toNNReal (.inl (i,j)) - G.driver t0.toNNReal (.inl (i,j)))) ∧
    (G.v t1 i b a - G.v t0 i b a =
      (∫ t in t0..t1, G.p t i * G.data.η b * G.data.response
        (fun b' ↦ G.data.reward (G.input t) b' +
          ∑ l, (G.dp t l - G.p t l / G.data.τ a) * G.v t l b' a) b) +
      (G.driver t1.toNNReal (.inr (.inr (.inl (i,b,a)))) -
        G.driver t0.toNNReal (.inr (.inr (.inl (i,b,a)))))) ∧
    (G.dp t1 i = ∑ l, G.data.presenceDerivative (G.r t1 i) l *
      G.data.rate l * (G.x t1 i - G.r t1 i l)) := by
  let G := E.supportHistory ω
  refine ⟨?_,?_,rfl⟩
  · simpa only [relation_drift_eq,structuralBracket,PhysicalGlobalData.W,
      PhysicalGlobalData.x,PhysicalGlobalData.p,PhysicalGlobalData.e,
      PhysicalGlobalData.r,PhysicalGlobalData.v,mindRelation] using
      physicalGlobal_increment G (.inl (i,j)) rfl h0 h01
  · exact physicalGlobal_increment G (.inr (.inr (.inl (i,b,a)))) rfl h0 h01

end
end MindFormal.Transactions
