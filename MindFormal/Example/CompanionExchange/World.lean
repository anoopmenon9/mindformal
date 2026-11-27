import MindFormal.Example.CompanionExchange.Pair
import MindFormal.Run.A695GamesRoles.CausalWorld
import MindFormal.Run.ConditionalRoutes.World

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ReceiptTiming GroupsWorld RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Requests := Fin 2 → FiniteActionHistory Content

/-- Process pairs of actual requests in chronological offer order. A
refusal or unmatched pair preserves the preceding allocation. -/
def allocationAfter (h : Requests) : ℕ → Bool
  | 0 => false
  | n+1 =>
    if ((h 0).val n).2 = Sum.inl a ∧ ((h 1).val n).2 = Sum.inl a then true
    else if ((h 0).val n).2 = Sum.inl b ∧ ((h 1).val n).2 = Sum.inl b then false
    else allocationAfter h n

theorem allocationAfter_measurable (n : ℕ) :
    Measurable (fun h : Requests ↦ allocationAfter h n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hm (j : Fin 2) : Measurable (fun h : Requests ↦ ((h j).val n).2) :=
      ((measurable_pi_apply n).comp
        (measurable_subtype_coe.comp (measurable_pi_apply j))).snd
    exact Measurable.ite
      ((measurableSet_singleton _ |>.preimage (hm 0)).inter
        (measurableSet_singleton _ |>.preimage (hm 1))) measurable_const
      (Measurable.ite
        ((measurableSet_singleton _ |>.preimage (hm 0)).inter
          (measurableSet_singleton _ |>.preimage (hm 1))) measurable_const ih)

def allocation (h : Requests) : Bool :=
  allocationAfter h (min (nextIndex (h 0)) (nextIndex (h 1)))

theorem allocation_measurable : Measurable allocation := by
  have hm : Measurable (fun p : ℕ × Requests ↦ allocationAfter p.2 p.1) :=
    measurable_from_prod_countable_right allocationAfter_measurable
  have hn : Measurable (fun h : Requests ↦ min (nextIndex (h 0)) (nextIndex (h 1))) :=
    (measurable_of_countable (fun p : ℕ × ℕ ↦ min p.1 p.2)).comp
      ((nextIndex_measurable.comp (measurable_pi_apply 0)).prodMk
        (nextIndex_measurable.comp (measurable_pi_apply 1)))
  exact hm.comp (hn.prodMk measurable_id)

/-- At zero the offer is the new good with no primary receipt. Afterwards
the latest compatible mutual request determines the held packet. -/
def exchangeWord (ε : ℝ) (K : Fin 2 → ℝ) (t : ℝ≥0) (h : Requests)
    (j : Fin 2) (i : Content) : ℝ :=
  if t = 0 then (if i = a then 1 else 0)
  else if i = 2 then ε * (if allocation h then K j else 1/2)
  else if i = 3 then ε/100
  else if i = (if allocation h then a else b) then 1 else 0

theorem exchangeWord_measurable (ε : ℝ) (K : Fin 2 → ℝ) :
    Measurable (fun p : ℝ≥0 × Requests ↦ exchangeWord ε K p.1 p.2) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro i
  have ha : Measurable (fun p : ℝ≥0 × Requests ↦ allocation p.2) :=
    allocation_measurable.comp measurable_snd
  have hs : MeasurableSet {p : ℝ≥0 × Requests | allocation p.2 = true} :=
    (measurableSet_singleton true).preimage ha
  unfold exchangeWord
  refine Measurable.ite ((measurableSet_singleton 0).preimage measurable_fst)
    measurable_const ?_
  split_ifs with hi hi'
  · exact measurable_const.mul (Measurable.ite hs measurable_const measurable_const)
  · exact measurable_const
  · convert (Measurable.ite hs measurable_const measurable_const :
      Measurable (fun p : ℝ≥0 × Requests ↦
        if allocation p.2 then (if i = a then (1 : ℝ) else 0)
        else if i = b then 1 else 0)) using 1
    ext p
    split_ifs <;> rfl

theorem exchangeWord_bounds {ε : ℝ} {K : Fin 2 → ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hK : ∀ j, K j ∈ Icc (0 : ℝ) 1)
    (t : ℝ≥0) (h : Requests) (j : Fin 2) (i : Content) :
    exchangeWord ε K t h j i ∈ Icc (0 : ℝ) 1 := by
  unfold exchangeWord
  split_ifs <;> constructor <;>
    nlinarith [(hK j).1, (hK j).2, mul_nonneg hε (hK j).1,
      mul_le_mul_of_nonneg_left (hK j).2 hε]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
  (ℱ : Filtration ℝ≥0 mΩ)

def exchangeWorld {ε : ℝ} {K : Fin 2 → ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hK : ∀ j, K j ∈ Icc (0 : ℝ) 1) :
    PrimitiveWorld (A := Fin 2) (N := fun _ ↦ 4) μ ℱ (fun _ ↦ Finset.univ) :=
  A695GamesRoles.causalWorld μ ℱ (exchangeWord ε K) (exchangeWord_measurable ε K)
    1 (by norm_num) (fun t h ↦ by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      intro j
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (exchangeWord_bounds hε hε1 hK t h j i).1]
      exact (exchangeWord_bounds hε hε1 hK t h j i).2)
    (fun t h j i ↦ (exchangeWord_bounds hε hε1 hK t h j i).1)

end
end MindFormal.CompanionExchange
