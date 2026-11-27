import MindFormal.Run.A605Feature.Windows
import MindFormal.Tools.A605Feature.Stieltjes
set_option linter.style.header false

/-! BF1.3's native ordinary-floor normal term. The proof extracts the
actual two monotone regulators and their minimal-contact support from the
complete experiment; it imposes no artificial boundary on W or v. -/
namespace MindFormal.A605Feature
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J I : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype I]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
  (a b : A) (left : I → Fin (N a)) (right : I → Fin (N b))

def normalDifference (t : ℝ≥0) (ω : Ω) (i : I) : ℝ :=
  E.observed.push a t ω (.inr (.inl (left i))) -
    E.observed.push b t ω (.inr (.inl (right i)))

theorem native_floor_nonpos
    (hl : ∀ i, (E.normal.range a).lower (.inr (.inl (left i))) = some 0 ∧
      (E.normal.range a).upper (.inr (.inl (left i))) = none)
    (hr : ∀ i, (E.normal.range b).lower (.inr (.inl (right i))) = some 0 ∧
      (E.normal.range b).upper (.inr (.inl (right i))) = none) :
    ∀ᵐ ω ∂μ, ∀ H : ℝ≥0,
      (∑ i, StieltjesParts.localIntegral H (fun s ↦ normalDifference E a b left right s ω i)
        (fun s ↦ 2*difference E a b left right s ω i)) ≤ 0 := by
  filter_upwards [E.normal.net, E.normal.upper_absent, E.normal.lower_monotone,
    E.normal.lower_support, E.observed.physical] with ω hnet hu hm hs hp H
  apply Finset.sum_nonpos
  intro i _
  have hpa (t : ℝ≥0) : E.observed.push a t ω (.inr (.inl (left i))) =
      E.normal.lower a t ω (.inr (.inl (left i))) := by
    have hh := congrFun (hnet a t) (.inr (.inl (left i)))
    rw [Pi.sub_apply, hu a _ (hl i).2 t, sub_zero] at hh
    exact hh
  have hpb (t : ℝ≥0) : E.observed.push b t ω (.inr (.inl (right i))) =
      E.normal.lower b t ω (.inr (.inl (right i))) := by
    have hh := congrFun (hnet b t) (.inr (.inl (right i)))
    rw [Pi.sub_apply, hu b _ (hr i).2 t, sub_zero] at hh
    exact hh
  have he : (fun s ↦ normalDifference E a b left right s ω i) =
      fun s ↦ E.normal.lower a s ω (.inr (.inl (left i))) -
        E.normal.lower b s ω (.inr (.inl (right i))) := by
    funext s
    rw [normalDifference, hpa, hpb]
  rw [he]
  exact paired_floor_nonpos H
    (fun s ↦ activity E.observed a s ω (left i))
    (fun s ↦ activity E.observed b s ω (right i))
    (fun s ↦ E.normal.lower a s ω (.inr (.inl (left i))))
    (fun s ↦ E.normal.lower b s ω (.inr (.inl (right i))))
    (activity_continuous E.observed a ω (left i)).continuousOn
    (activity_continuous E.observed b ω (right i)).continuousOn
    (((continuous_apply _).comp (E.normal.lower_continuous a ω)).continuousOn)
    (((continuous_apply _).comp (E.normal.lower_continuous b ω)).continuousOn)
    ((hm a _).monotoneOn _) ((hm b _).monotoneOn _)
    (fun s _ ↦ (hp a s).1 (left i)) (fun s _ ↦ (hp b s).1 (right i))
    (fun s t hst _ hpos ↦ hs a _ 0 (hl i).1 s t hst hpos)
    (fun s t hst _ hpos ↦ hs b _ 0 (hr i).1 s t hst hpos)

end
end MindFormal.A605Feature
