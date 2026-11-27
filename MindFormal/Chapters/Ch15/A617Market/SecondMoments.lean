import MindTag
import MindFormal.Run.A617Market.SecondMoments
import MindFormal.Run.A617Market.WriterRows

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration
open CountableScopeRepair.CompleteProjection
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

/-- 18.11.11, L618. P: the actual complete native market continuation,
every original source, gain-weighted two-writer relation row and encounter
duration. H: invariant endpoint law, finite second moments and the printed
stopped-expectation holds, exposed by QuadraticUnstopping, including the
full finite-variation limit to the writer integral. In the native signed
family there is no physical boundary contribution. C: the occupation
balance has 2 W times the COMPLETE writer plus the original diagonal QV.
The square Itô identity and each bounded original stochastic term's zero
mean are proved before unstopping; finite moments/localization alone are
not used to center an unbounded innovation. -/
@[clause "18.11" 11]
theorem result_18_11_11_L618
    (hnull : ∀ U : Set Ω,μ U=0 → MeasurableSet[ℱ 0] U)
    (τ : Ω → ℝ≥0) (a : A) (i j : Fin (N a))
    (h : QuadraticUnstopping E τ a (.inl (i,j)))
    (stationary : IdentDistrib (fun ω ↦ mindRelation (E.observed.path a (τ ω) ω) i j)
      (fun ω ↦ mindRelation (E.observed.path a 0 ω) i j) μ μ) :
    occupation (μ:=μ) τ (fun t ω ↦ 2*mindRelation (E.observed.path a t ω) i j*
      (rowForce E a i j t ω-
        ∑ k,rowMatrix E a i j k t ω*mindRelation (E.observed.path a t ω) i k))+
      occupation (μ:=μ) τ (originalQV E a (.inl (i,j)))=0 := by
  simpa only [full_row_writer,mindRelation] using
    quadratic_occupation E hnull τ a (.inl (i,j)) h stationary

/-- 18.11.12, L618. P/H: the same actual occupation, now for any declared
value kind and horizon, retaining its own positive learning rate, complete
forecast and nonlinear response. C: 2 v times the full III writer plus its
actual original-source quadratic variation has zero occupation mean under
the printed second-moment/unstopping holds. No auxiliary stopping-box push,
common-rate substitution, fixed-presence replacement or unearned global
mean-zero assumption enters the identity. -/
@[clause "18.11" 12]
theorem result_18_11_12_L618
    (hnull : ∀ U : Set Ω,μ U=0 → MeasurableSet[ℱ 0] U)
    (τ : Ω → ℝ≥0) (a : A) (i : Fin (N a)) (v : V a) (k : Fin (n a))
    (h : QuadraticUnstopping E τ a (.inr (.inr (.inl (i,k,v)))))
    (stationary : IdentDistrib (fun ω ↦ mindValue (E.observed.path a (τ ω) ω) i k v)
      (fun ω ↦ mindValue (E.observed.path a 0 ω) i k v) μ μ) :
    occupation (μ:=μ) τ (fun t ω ↦ 2*mindValue (E.observed.path a t ω) i k v*
      ((E.observed.member a).drift.presence (mindTrace (E.observed.path a t ω) i)*
        (E.observed.member a).drift.η k*(E.observed.member a).drift.response
          (assembledResidual (E.observed.member a).drift (E.observed.input t ω a)
            (E.observed.path a t ω) v) k))+
      occupation (μ:=μ) τ (originalQV E a (.inr (.inr (.inl (i,k,v)))))=0 :=
  quadratic_occupation E hnull τ a (.inr (.inr (.inl (i,k,v)))) h stationary

end
end MindFormal.A617Market
