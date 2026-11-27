import MindFormal.Chapters.Ch10.L82.PrimitiveFocusRecord
import MindFormal.Run.OwnLinearNoise

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The ordinary first-unit innovation event on the actual own driver.
Only the N activity and N² relation excursions are charged. Value noise
remains positive and values stay live, but their unbounded paths already
have a uniform score correction. This deterministic-origin event is not
asserted to be the source's conditional event after every native act. -/
namespace MindFormal.Logic.L82.Paper
noncomputable section
open Set MeasureTheory
open ItoFiltration
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq

abbrev OrdinaryRows (N : ℕ) := Fin N ⊕ (Fin N × Fin N)

def ordinaryCoordinate {N : ℕ} : OrdinaryRows N → PageFamily.Coord N
  | .inl i => .inr (.inl i)
  | .inr ij => .inl ij

def ordinarySelector {N : ℕ} (k : OrdinaryRows N) (c : PageFamily.Coord N) : ℝ :=
  if c=ordinaryCoordinate k then 1 else 0

def ordinaryAllowance {N : ℕ} (K : ℝ) : OrdinaryRows N → ℝ
  | .inl _ => activityNoiseRoom N
  | .inr _ => relationNoiseRoom N K

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- The projection is of the actual full loading, not an independently
chosen Brownian surrogate. All these rows have the same fixed positive
amplitude in the computational family. -/
theorem ordinary_loading (P : ComputationalParameters N)
    (E : StateExperiment Ω N 2 Unit Unit (PageFamily.Coord N))
    (hmind : E.mind=P.mind) (ω : Ω) (s : ℝ) (k : OrdinaryRows N) :
    (∑ j,(∑ c,ordinarySelector k c*E.ownLoading ω s c j)^2)=P.σ^2 := by
  cases k <;>
    simp [ordinarySelector,ordinaryCoordinate,StateExperiment.ownLoading,hmind,
      ComputationalParameters.mind,PageFamily.mind,PageFamily.matrix,
      ComputationalParameters.base]

theorem ordinary_loading_bound (P : ComputationalParameters N)
    (E : StateExperiment Ω N 2 Unit Unit (PageFamily.Coord N))
    (hmind : E.mind=P.mind) (ω : Ω) (k : OrdinaryRows N) :
    E.LinearLoadingBound (ordinarySelector k) 1 P.σ ω := by
  apply Filter.Eventually.of_forall
  intro s
  exact (ordinary_loading P E hmind ω s k).le

theorem ordinary_allowance_positive (P : ComputationalParameters N)
    {K : ℝ} (hK : 0<K) (k : OrdinaryRows N) : 0<ordinaryAllowance K k := by
  have hN : (4:ℝ) ≤ N := by exact_mod_cast P.size
  cases k with
  | inl i => exact activity_noise_room_positive hN
  | inr ij => exact relation_noise_room_positive hN hK

/-- The sum is exactly the source's N+N² bill. In particular this does
not replace two-sided maxima by terminal Gaussian tails. -/
theorem ordinary_projection_price (P : ComputationalParameters N) (K : ℝ) :
    (∑ k : OrdinaryRows N,projectedNoisePrice (ordinaryAllowance K k) P.σ 1)=
      2*N*Real.exp (-((activityNoiseRoom N)^2/(2*P.σ^2)))+
      2*(N:ℝ)^2*Real.exp (-((relationNoiseRoom N K)^2/(2*P.σ^2))) := by
  have hσ : P.σ≠0 := P.σ_pos.ne'
  simp [OrdinaryRows,ordinaryAllowance,Fintype.sum_sum_type,projectedNoisePrice,hσ]
  ring_nf

/-- One actual measurable event has the displayed complete innovation
allowances on the first unit. The compatible mind is identified at its
primitive instance, not by assuming the resulting event or its mass. -/
theorem ordinary_first_unit_event (P : ComputationalParameters N)
    (E : StateExperiment Ω N 2 Unit Unit (PageFamily.Coord N))
    (hmind : E.mind=P.mind) (hH : (1:ℝ≥0) ≤ E.horizon)
    {K : ℝ} (hK : 0<K) (hσ : P.σ=ordinaryNoise N K) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-ordinaryFailurePrice N K ≤ E.ground.μ.real good ∧
      (∀ ω∈good,E.own.data.toPhysicalNoiseData.Good ω) ∧
      ∀ ω∈good,∀ t : ℝ≥0,t ≤ 1 →
        (∀ i,|mindActivity ((E.own.data.toPhysicalNoiseData.globalData ω).driver t) i|<
          activityNoiseRoom N) ∧
        (∀ i j,|(E.own.data.toPhysicalNoiseData.globalData ω).driver t (.inl (i,j))|<
          relationNoiseRoom N K) := by
  have := E.ground.probability
  obtain ⟨good,hm,_,hg,hp,hbounds⟩ := E.linear_allowance_event ordinarySelector hH
    (ordinaryAllowance K) (fun _ ↦ P.σ) (ordinary_allowance_positive P hK)
    univ MeasurableSet.univ (ε:=0) (by simp)
  refine ⟨good,hm,?_,hg,?_⟩
  · rw [ordinary_projection_price] at hp
    simpa only [ordinaryFailurePrice,hσ,zero_add] using hp
  · intro ω hω t ht
    constructor
    · intro i
      have h := hbounds ω hω (.inl i) (ordinary_loading_bound P E hmind ω _) t ht
      simpa [ordinarySelector,ordinaryCoordinate,ordinaryAllowance,mindActivity] using h
    · intro i j
      have h := hbounds ω hω (.inr (i,j)) (ordinary_loading_bound P E hmind ω _) t ht
      simpa [ordinarySelector,ordinaryCoordinate,ordinaryAllowance] using h

/-- The same one positive amplitude selected before the whole battery
therefore gives a strict first-unit probability bound. Repeated native
stopping-time blocks still require the conditional version and row stop
closure, so this lemma is not an operation-prefix certificate. -/
theorem ordinary_first_unit_price (P : ComputationalParameters N)
    (E : StateExperiment Ω N 2 Unit Unit (PageFamily.Coord N))
    (hmind : E.mind=P.mind) (hH : (1:ℝ≥0) ≤ E.horizon)
    {K : ℝ} (hK : 0<K) (hσ : P.σ=ordinaryNoise N K) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-(1:ℝ)/(51200*primitiveCap)<E.ground.μ.real good ∧
      ∀ ω∈good,∀ t : ℝ≥0,t ≤ 1 →
        (∀ i,|mindActivity ((E.own.data.toPhysicalNoiseData.globalData ω).driver t) i|<
          activityNoiseRoom N) ∧
        (∀ i j,|(E.own.data.toPhysicalNoiseData.globalData ω).driver t (.inl (i,j))|<
          relationNoiseRoom N K) := by
  obtain ⟨good,hm,hp,_,hbound⟩ := ordinary_first_unit_event P E hmind hH hK hσ
  refine ⟨good,hm,?_,hbound⟩
  have hN : (4:ℝ) ≤ N := by exact_mod_cast P.size
  have hprice := ordinary_failure_price hN hK
  linarith

end
end MindFormal.Logic.L82.Paper
