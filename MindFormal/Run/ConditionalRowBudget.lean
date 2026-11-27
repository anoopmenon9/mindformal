import MindFormal.Run.OwnConditionalExcursion
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.StateExperiment
noncomputable section
attribute [local instance] Classical.propDecidable
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- FR8 charges no failure probability for a scalar zero loading. This
follows from the already proved conditional bound at arbitrarily small
positive brackets, rather than division by a zero variance. -/
theorem ownRangeDuration_zero {K : Type*} [Fintype K]
    {Φ : MindState (Fin N) n T Λ → K → ℝ} (hΦ : Continuous Φ) (R : ℝ≥0)
    (c : CoordinateIndex (Fin N) n T Λ) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration τ) (h : ℝ≥0) (hh : 0 < h)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) {d : ℝ} (hd : 0 < d)
    (hcap : ∀ ω ∈ A, ∀ hist, ChronologicalHistory hist →
      ∀ s ∈ Ioc (0 : ℝ≥0) E.horizon,
        τ ω < s → (s : WithTop ℝ≥0) ≤ τ ω+h → ∀ x : PhysicalState N n T Λ,
        ‖Φ x.val‖ ≤ R → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) →
          ∑ j, (E.mind.amplitude
            (x.val, strictPastInput E.world.world s hist ω, q) c j) ^ 2 ≤ 0) :
    E.ground.μ.real {ω | ω ∈ A ∧ ∃ t ≤ E.horizon,
      d ≤ |stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω c)
          (E.ownRangeExit Φ R)) (fun ω ↦ τ ω + h) t ω -
        stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω c)
          (E.ownRangeExit Φ R)) τ t ω|} = 0 := by
  have hhR : 0 < (h : ℝ) := hh
  have hlim : Tendsto (fun r : ℝ ↦ 2*Real.exp (-r)*E.ground.μ.real A) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2).mul_const
      (E.ground.μ.real A)
  apply le_antisymm ?_ measureReal_nonneg
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  let V := d^2/(2*r)
  let G := Real.sqrt (V/h)
  have hV : 0 < V := div_pos (sq_pos_of_pos hd) (by positivity)
  have hGsq : G^2*(h : ℝ)=V := by
    rw [show G^2=V/h from Real.sq_sqrt (div_pos hV hhR).le]
    exact div_mul_cancel₀ _ hhR.ne'
  have hb := E.ownRangeDuration_exp_bound hΦ R c hτ h hA hd
    (hGsq ▸ hV) (by
      intro ω hω hist hhst s hs hsτ hsh x hx q hq
      exact (hcap ω hω hist hhst s hs hsτ hsh x hx q hq).trans (sq_nonneg G))
  have he : -d^2/(2*(G^2*(h : ℝ))) = -r := by
    rw [hGsq]
    dsimp [V]
    field_simp
    
  simpa only [he] using hb

/-- A finite scalar row's exact conditional price, with zero rows free. -/
def conditionalRowPrice (d G : ℝ) (h : ℝ≥0) : ℝ :=
  if G=0 then 0 else 2*Real.exp (-d^2/(2*(G^2*h)))

theorem ownRangeDuration_price {K : Type*} [Fintype K]
    {Φ : MindState (Fin N) n T Λ → K → ℝ} (hΦ : Continuous Φ) (R : ℝ≥0)
    (c : CoordinateIndex (Fin N) n T Λ) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration τ) (h : ℝ≥0) (hh : 0 < h)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) {d G : ℝ} (hd : 0 < d)
    (hcap : ∀ ω ∈ A, ∀ hist, ChronologicalHistory hist →
      ∀ s ∈ Ioc (0 : ℝ≥0) E.horizon,
        τ ω < s → (s : WithTop ℝ≥0) ≤ τ ω+h → ∀ x : PhysicalState N n T Λ,
        ‖Φ x.val‖ ≤ R → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) →
          ∑ j, (E.mind.amplitude
            (x.val, strictPastInput E.world.world s hist ω, q) c j) ^ 2 ≤ G^2) :
    E.ground.μ.real {ω | ω ∈ A ∧ ∃ t ≤ E.horizon,
      d ≤ |stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω c)
          (E.ownRangeExit Φ R)) (fun ω ↦ τ ω + h) t ω -
        stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω c)
          (E.ownRangeExit Φ R)) τ t ω|} ≤ conditionalRowPrice d G h*E.ground.μ.real A := by
  by_cases hG : G=0
  · rw [conditionalRowPrice,ite_eq_left hG,zero_mul]
    exact (E.ownRangeDuration_zero hΦ R c hτ h hh hA hd (by simpa [hG] using hcap)).le
  · rw [conditionalRowPrice,ite_eq_right hG]
    exact E.ownRangeDuration_exp_bound hΦ R c hτ h hA hd
      (mul_pos (sq_pos_of_ne_zero hG) (show 0 < (h : ℝ) from hh)) hcap

theorem conditionalRowPrice_nonneg (d G : ℝ) (h : ℝ≥0) :
    0 ≤ conditionalRowPrice d G h := by
  unfold conditionalRowPrice
  split_ifs <;> positivity

/-- The complete finite row union, without independence or a positive
variance convention for zero rows. `A` is known at the stopping prompt. -/
theorem ownRangeDuration_sum {K D : Type*} [Fintype K] [Fintype D]
    {Φ : MindState (Fin N) n T Λ → K → ℝ} (hΦ : Continuous Φ) (R : ℝ≥0)
    (row : D → CoordinateIndex (Fin N) n T Λ) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration τ) (h : ℝ≥0) (hh : 0 < h)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) (d G : D → ℝ)
    (hd : ∀ c, 0 < d c)
    (hcap : ∀ ω ∈ A, ∀ hist, ChronologicalHistory hist →
      ∀ s ∈ Ioc (0 : ℝ≥0) E.horizon,
        τ ω < s → (s : WithTop ℝ≥0) ≤ τ ω+h → ∀ x : PhysicalState N n T Λ,
        ‖Φ x.val‖ ≤ R → ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) →
          ∀ c, ∑ j, (E.mind.amplitude
            (x.val, strictPastInput E.world.world s hist ω, q) (row c) j)^2 ≤ (G c)^2) :
    E.ground.μ.real (⋃ c, {ω | ω ∈ A ∧ ∃ t ≤ E.horizon,
      d c ≤ |stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω (row c))
          (E.ownRangeExit Φ R)) (fun ω ↦ τ ω+h) t ω-
        stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω (row c))
          (E.ownRangeExit Φ R)) τ t ω|}) ≤
      (∑ c, conditionalRowPrice (d c) (G c) h)*E.ground.μ.real A := by
  have := E.ground.probability
  calc
    _ ≤ ∑ c, E.ground.μ.real {ω | ω ∈ A ∧ ∃ t ≤ E.horizon,
      d c ≤ |stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω (row c))
          (E.ownRangeExit Φ R)) (fun ω ↦ τ ω+h) t ω-
        stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω (row c))
          (E.ownRangeExit Φ R)) τ t ω|} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ c, conditionalRowPrice (d c) (G c) h*E.ground.μ.real A := by
      apply Finset.sum_le_sum
      intro c _
      exact E.ownRangeDuration_price hΦ R (row c) hτ h hh hA (hd c)
        (fun ω hω hist hhst s hs hsτ hsh x hx q hq ↦ hcap ω hω hist hhst s hs hsτ hsh x hx q hq c)
    _ = _ := (Finset.sum_mul _ _ _).symm

end
end MindFormal.StateExperiment
