import MindFormal.Chapters.Ch08.A695LearningValue.DirectEstimate
import MindFormal.Run.A695LearningValue.DirectRows

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.Direct
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair CountableScopeRepair A674GeneralNoise
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V : A → Type*} [∀ a, Fintype (V a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V)
    (Λ := fun _ ↦ Unit) hB)

set_option maxHeartbeats 1200000 in
-- The good event retains all original rows and the supplied full native run.
/-- Equations (25)–(26) on a constructed measurable event, simultaneously
for every value element and horizon. No relation-noise event or prescribed
native focus, act, drive, gain, or nonprimary input is needed. The primary
schedule, entering state and row bounds are precisely the supplied data. -/
theorem direct_value_event (a : A) (hfloor : FloorOnly E)
    (H : ℝ≥0) (hH : 0 < H) {zx zv Gx Gv Fmax Kmax : ℝ}
    (hzx : 0 < zx) (hzv : 0 < zv) (hGx : 0 < Gx) (hGv : 0 < Gv)
    (hF : 0 ≤ Fmax) (hmax : 0 ≤ Kmax)
    (hp : ∀ r : Unit → ℝ, 0 ≤ r → (E.observed.member a).drift.presence r = r ())
    (hd : ∀ r : Unit → ℝ, 0 ≤ r → (E.observed.member a).drift.presenceDerivative r () = 1)
    (hr : ∀ z, (E.observed.member a).drift.response z = z)
    (hinit : ∀ᵐ ω ∂μ,
      (∀ i, mindActivity (E.observed.path a 0 ω) i = 0) ∧
      (∀ i b τ, mindValue (E.observed.path a 0 ω) i b τ = 0) ∧
      (∀ i, mindTrace (E.observed.path a 0 ω) i () ≤ Fmax))
    (K : Fin (n a) → ℝ → ℝ) (hK : ∀ b, IntervalIntegrable (K b) volume 0 H)
    (hKactual : ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ) H, ∀ b,
      (E.observed.member a).drift.reward (E.observed.input t.toNNReal ω a) b = K b t)
    (hKmax : ∀ b t, t ∈ Icc (0 : ℝ) H → |K b t| ≤ Kmax)
    (hrowX : ∀ᵐ ω ∂μ, ∀ t ∈ Ioc 0 H, ∀ i,
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j‖ₑ ^ 2) ≤ ENNReal.ofReal (Gx ^ 2))
    (hrowV : ∀ᵐ ω ∂μ, ∀ t ∈ Ioc 0 H, ∀ i b τ,
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inr (.inl (i, b, τ)))) j‖ₑ ^ 2) ≤ ENNReal.ofReal (Gv ^ 2))
    {Q : Ω → Prop} (haux : ∀ᵐ ω ∂μ, Q ω) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - 2 * (N a) * Real.exp (-zx ^ 2 / (2 * (Gx ^ 2 * (H : ℝ)))) -
        2 * (N a) * (n a) * Fintype.card (V a) *
          Real.exp (-zv ^ 2 / (2 * (Gv ^ 2 * (H : ℝ)))) ≤ μ.real good ∧
      ∀ ω ∈ good, Q ω ∧ ∀ b τ t, t ∈ Icc (0 : ℝ) H → ∀ i,
        let d := (E.observed.member a).drift
        let F := fun j ↦ mindTrace (E.observed.path a 0 ω) j ()
        let chi := d.η b * (d.rate () + (d.τ τ)⁻¹) * (∑ j, F j ^ 2) / (2 * d.rate ())
        |mindValue (E.observed.path a t.toNNReal ω) i b τ -
          d.η b * F i * fadingScalar (d.rate ()) chi (K b) t| ≤
          valueError (d.η b) (d.rate ()) (d.τ τ) H
            (activityRadius d.activity.ν d.activity.g H zx) Fmax Kmax zv (N a) := by
  let : Fintype J := Fintype.ofFinite J
  let Idx := Fin (N a) ⊕ (Fin (N a) × Fin (n a) × V a)
  let idx : Idx → Coord (N := N) (n := n) (V := V) (Λ := fun _ ↦ Unit) a :=
    Sum.elim (fun i ↦ .inr (.inl i)) (fun c ↦ .inr (.inr (.inl c)))
  let bnd : Idx → ℝ := Sum.elim (fun _ ↦ zx) (fun _ ↦ zv)
  let row : Idx → ℝ := Sum.elim (fun _ ↦ Gx) (fun _ ↦ Gv)
  have hrows : ∀ᵐ ω ∂μ, ∀ t ∈ Ioc 0 H, ∀ k,
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (idx k) j‖ₑ ^ 2) ≤ ENNReal.ofReal (row k ^ 2) := by
    filter_upwards [hrowX, hrowV] with ω hx hv
    intro t ht k
    rcases k with i | ⟨i, b, τ⟩
    · exact hx t ht i
    · exact hv t ht i b τ
  have hQ := ((A678NativeEncounter.sharp_path E a hfloor).and (hinit.and hKactual)).and haux
  obtain ⟨good, hgm, hmass, hgood⟩ := selected_rows_ae E a idx H bnd row
    (fun k ↦ by cases k <;> assumption) hrows hQ
  have hxpos : Gx ^ 2 * (H : ℝ) ≠ 0 := ne_of_gt (mul_pos (sq_pos_of_pos hGx) hH)
  have hvpos : Gv ^ 2 * (H : ℝ) ≠ 0 := ne_of_gt (mul_pos (sq_pos_of_pos hGv) hH)
  have hsum : (∑ k, rowPrice (bnd k) (row k ^ 2 * (H : ℝ))) =
      2 * (N a) * Real.exp (-zx ^ 2 / (2 * (Gx ^ 2 * (H : ℝ)))) +
      2 * (N a) * (n a) * Fintype.card (V a) *
        Real.exp (-zv ^ 2 / (2 * (Gv ^ 2 * (H : ℝ)))) := by
    simp only [Idx, Fintype.sum_sum_type, bnd, row, Sum.elim_inl, Sum.elim_inr,
      rowPrice, hxpos, hvpos, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    ring
  refine ⟨good, hgm, ?_, ?_⟩
  · have hm : 1 - (∑ k, rowPrice (bnd k) (row k ^ 2 * (H : ℝ))) ≤ μ.real good :=
      (sub_le_sub_left (min_le_right _ _) 1).trans hmass
    rw [hsum] at hm
    linarith
  · intro ω hω
    refine ⟨(hgood ω hω).1.2, ?_⟩
    intro b τ t ht i
    obtain ⟨⟨P, hdata, hstate, hinput, _, hdriver⟩, hstart, hprimary⟩ := (hgood ω hω).1.1
    have hnoise := (hgood ω hω).2
    have he := direct_value_bound P b τ H.coe_nonneg hzx.le hzv.le hF hmax
      (by rw [hdata]; exact (E.admitted a).rate_positive ())
      (by rw [hdata]; exact (E.admitted a).horizon_positive τ)
      (by rw [hdata]; exact ((E.admitted a).learning_positive b).le)
      (by simpa only [hdata] using hp) (by simpa only [hdata] using hd)
      (by simpa only [hdata] using hr)
      (by simpa only [hstate, Real.toNNReal_zero] using hstart.1)
      (by simpa only [hstate, Real.toNNReal_zero] using fun i ↦ hstart.2.1 i b τ)
      (by simpa only [hstate, Real.toNNReal_zero] using hstart.2.2)
      (K b) (hK b) (by simpa only [hdata, hinput] using fun s hs ↦ hprimary s hs b)
      (fun s hs ↦ hKmax b s hs)
      (fun s hs j ↦ by
        rw [hdriver]
        exact (hnoise (.inl j) s.toNNReal
          (by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hs.2)).le)
      (fun s hs j ↦ by
        rw [hdriver]
        exact (hnoise (.inr (j, b, τ)) s.toNNReal
          (by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hs.2)).le)
      t ht i
    simpa only [hdata, hstate, Real.toNNReal_zero] using he

end
end MindFormal.A695LearningValue.Direct
