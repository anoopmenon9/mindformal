import MindFormal.Run.A641Awareness.MeanRows
import MindFormal.Run.A617Market.Occupation

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

def valueResponse (a : A) (ω : Ω) (i : Fin (N a)) (b : Fin (n a)) (v : V a)
    (t : ℝ) : ℝ :=
  let m := E.observed.member a
  let s := E.observed.path a t.toNNReal ω
  m.presence (mindTrace s i)*m.response
    (assembledResidual m.drift (E.observed.input t.toNNReal ω a) s v) b

/-- The actual III integral includes D4 presence velocity, every
forecast term, the original primary restriction and nonlinear response. -/
theorem value_credit
    (lower : ∀ a i b v,(E.normal.range a).lower (.inr (.inr (.inl (i,b,v))))=none)
    (upper : ∀ a i b v,(E.normal.range a).upper (.inr (.inr (.inl (i,b,v))))=none) :
    ∀ᵐ ω ∂μ,∀ H : ℝ≥0,∃ k : ℕ,H ≤ (E.equations.window k).time ω ∧
      ∀ a (i : Fin (N a)) (b : Fin (n a)) (v : V a),
      mindValue (E.observed.path a H ω) i b v-mindValue (E.observed.path a 0 ω) i b v=
        (E.observed.member a).η b*(∫ t in (0:ℝ)..(H:ℝ),valueResponse E a ω i b v t)+
          innovation E k a (.inr (.inr (.inl (i,b,v)))) ω H := by
  filter_upwards [coordinate_dynamics E,E.equations.coverage,E.normal.net,
    E.normal.lower_absent,E.normal.upper_absent] with ω he hc hn hl hu H
  obtain ⟨k,hk⟩ := hc H
  refine ⟨k,hk,?_⟩
  intro a i b v
  have hp : E.observed.push a H ω (.inr (.inr (.inl (i,b,v))))=0 := by
    rw [hn a H,Pi.sub_apply,hl a _ (lower a i b v),hu a _ (upper a i b v),sub_self]
  have hh := (he k a H hk (.inr (.inr (.inl (i,b,v))))).2 H le_rfl
  rw [hp,add_zero] at hh
  have hd (t : ℝ) : writer E a ω t.toNNReal (.inr (.inr (.inl (i,b,v))))=
      (E.observed.member a).η b*valueResponse E a ω i b v t := by
    dsimp only [writer,valueResponse,assembledDrift,Sum.elim,EquationInstance.drift]
    ring
  simp_rw [hd] at hh
  rw [intervalIntegral.integral_const_mul] at hh
  change E.observed.path a H ω (.inr (.inr (.inl (i,b,v))))-
    E.observed.path a 0 ω (.inr (.inr (.inl (i,b,v))))=_
  linarith only [hh]

end
end MindFormal.A641Awareness
