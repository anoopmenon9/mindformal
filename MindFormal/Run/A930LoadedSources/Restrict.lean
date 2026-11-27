import MindFormal.Run.GroupsWorld.Admission
import MindFormal.Tools.GroupsWorld.RowLinearity
import MindFormal.Tools.PredictableAgreement
import MindFormal.Tools.ReflectedOU.IntegralIdentification
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

/-! Dropping source coordinates. A square-summable family over finitely many
sources restricts to a subset with no larger norm; an instance's amplitude and
its admission restrict to the sources it can load; the Brownian family restricts
to a subfamily on the same filtration; and an original row whose dropped
coordinates vanish has the same continuous integral against the subfamily. -/

namespace MindFormal.A930LoadedSources
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal

section Lp
variable {J : Type*} [Finite J] {E : Type*} [NormedAddCommGroup E] (S : Set J)

/-- Restriction of a square-summable family to the coordinates in `S`. -/
def restrictLp (a : lp (fun _ : J ↦ E) 2) : lp (fun _ : S ↦ E) 2 :=
  ⟨fun j ↦ a j, memℓp_gen (Summable.of_finite)⟩

@[simp] theorem restrictLp_apply (a : lp (fun _ : J ↦ E) 2) (j : S) : restrictLp S a j = a j := rfl

theorem restrictLp_sub (a b : lp (fun _ : J ↦ E) 2) :
    restrictLp S (a - b) = restrictLp S a - restrictLp S b := by
  apply lp.ext
  funext j
  simp [restrictLp]
  rfl

theorem norm_restrictLp_le (a : lp (fun _ : J ↦ E) 2) : ‖restrictLp S a‖ ≤ ‖a‖ := by
  have h1 := @lp.norm_rpow_eq_tsum S (fun _ ↦ E) 2 (fun _ ↦ inferInstance) (by norm_num)
    (restrictLp S a)
  have h2 := @lp.norm_rpow_eq_tsum J (fun _ ↦ E) 2 (fun _ ↦ inferInstance) (by norm_num) a
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  have hle : ‖restrictLp S a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [h1, h2]
    exact Summable.tsum_subtype_le (fun j ↦ ‖a j‖ ^ 2) S (fun _ ↦ sq_nonneg _)
      Summable.of_finite
  nlinarith [norm_nonneg (restrictLp S a), norm_nonneg a]

end Lp

section Instance
variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ] [Finite J]

/-- An instance with its amplitude read on the sources in `S` only. -/
def restrictInstance (I : EquationInstance N n V Λ J) (S : Set J) :
    EquationInstance N n V Λ S where
  activity := I.activity
  transform := I.transform
  β := I.β
  η := I.η
  τ := I.τ
  rate := I.rate
  sensed := I.sensed
  primary := I.primary
  drive := I.drive
  residue := I.residue
  presence := I.presence
  delivery := I.delivery
  response := I.response
  gain := I.gain
  reads := I.reads
  pause := I.pause
  amplitude z c j := I.amplitude z c j

/-- Restriction of a loading to the sources in `S`. -/
def restrictLoading (S : Set J) (x : HilbertLoading (CoordinateIndex (Fin N) n V Λ) J) :
    HilbertLoading (CoordinateIndex (Fin N) n V Λ) S :=
  WithLp.toLp 2 (fun c ↦ restrictLp S (x c))

theorem restrictLoading_apply (S : Set J) (x : HilbertLoading (CoordinateIndex (Fin N) n V Λ) J)
    (c : CoordinateIndex (Fin N) n V Λ) : restrictLoading S x c = restrictLp S (x c) := rfl

theorem norm_restrictLoading_le (S : Set J) (x : HilbertLoading (CoordinateIndex (Fin N) n V Λ) J) :
    ‖restrictLoading S x‖ ≤ ‖x‖ := by
  have h1 := PiLp.norm_sq_eq_of_L2 _ (restrictLoading S x)
  have h2 := PiLp.norm_sq_eq_of_L2 _ x
  have hle : ‖restrictLoading S x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [h1, h2]
    exact Finset.sum_le_sum fun c _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_restrictLp_le S (x c)) 2
  nlinarith [norm_nonneg (restrictLoading S x), norm_nonneg x]

theorem restrictLoading_sub (S : Set J) (x y : HilbertLoading (CoordinateIndex (Fin N) n V Λ) J) :
    restrictLoading S (x - y) = restrictLoading S x - restrictLoading S y := by
  ext c : 1
  change restrictLp S ((x - y) c) = restrictLp S (x c) - restrictLp S (y c)
  rw [← restrictLp_sub]
  rfl

theorem restrictLoading_lipschitz (S : Set J) :
    LipschitzWith 1 (restrictLoading (N := N) (n := n) (V := V) (Λ := Λ) S) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← restrictLoading_sub]
    exact norm_restrictLoading_le S (x - y)

/-- **The admission survives dropping sources the instance never loads.** -/
def restrictAdmission {I : EquationInstance N n V Λ J} (hI : HSInstanceAdmission I) (S : Set J)
    (hS : ∀ z c j, I.amplitude z c j ≠ 0 → j ∈ S) :
    HSInstanceAdmission (restrictInstance I S) where
  toDeterministicAdmission := { hI.toDeterministicAdmission with }
  rows z := restrictLoading S (hI.rows z)
  coordinate z i j := hI.coordinate z i j
  amplitude_lipschitz R hR := by
    obtain ⟨K, hK⟩ := hI.amplitude_lipschitz R hR
    refine ⟨K, ?_⟩
    have h := (restrictLoading_lipschitz (N := N) (n := n) (V := V) (Λ := Λ) S).comp_lipschitzOnWith hK
    rwa [one_mul] at h
  amplitude_growth := by
    obtain ⟨K, hK0, hK⟩ := hI.amplitude_growth
    exact ⟨K, hK0, fun z hz ↦ (norm_restrictLoading_le S _).trans (hK z hz)⟩
  activity_amplitude_bounded := by
    obtain ⟨K, hK⟩ := hI.activity_amplitude_bounded
    exact ⟨K, fun z hz i ↦ (norm_restrictLp_le S _).trans (hK z hz i)⟩
  activity_noise_present z hz i h := by
    apply hI.activity_noise_present z hz i
    funext j
    by_contra hj
    exact hj (congrFun h ⟨j, hS z _ j hj⟩)
  relation_noise_present z hz i k h := by
    apply hI.relation_noise_present z hz i k
    funext j
    by_contra hj
    exact hj (congrFun h ⟨j, hS z _ j hj⟩)
  value_noise_present z hz i t h := by
    apply hI.value_noise_present z hz i t
    funext b j
    by_contra hj
    exact hj (congrFun (congrFun h b) ⟨j, hS z _ j hj⟩)
  trace_noise_zero z i l j := hI.trace_noise_zero z i l j

end Instance

section Sources
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- **The sources in `S` stay a Brownian family on the same filtration.** -/
theorem restrict_brownian (hB : BrownianFiltration μ ℱ B) (S : Set J) :
    BrownianFiltration μ ℱ (fun j : S ↦ B j) where
  brownian j := hB.brownian j
  adapted j := hB.adapted j
  joint_independent := hB.joint_independent.precomp Subtype.val_injective
  future_independent s := by
    apply (Indep_iff _ _ _).mpr
    intro a b ha hb
    apply (Indep_iff _ _ _).mp (hB.future_independent s) a b ha
    rcases hb with ⟨v, hv, rfl⟩
    let select : (J × ℝ≥0 → ℝ) → (S × ℝ≥0 → ℝ) := fun g p ↦ g (p.1.val, p.2)
    have hm : Measurable select := Measurable.of_eval fun p ↦ measurable_pi_apply _
    exact ⟨select ⁻¹' v, hv.preimage hm, rfl⟩

/-- The continuous integral of a zero integrand vanishes. -/
theorem itoCont_zero_integrand (hB : BrownianFiltration μ ℱ B) (j : J) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t, itoCont B j T (0 : Lp ℝ 2 (predMeasure ℱ μ T)) t ω = 0 :=
  ae_forall_eq_of_continuous (Y := fun _ _ ↦ (0 : ℝ)) (itoCont_continuous hB j T 0)
    (.of_forall fun _ ↦ continuous_const)
    fun t ↦ (itoCont_version hB j T 0 t).trans (by rw [map_zero]; exact Lp.coeFn_zero ℝ 2 μ)

/-- **An original row whose dropped coordinates vanish has the same continuous integral
against the remaining sources.** -/
theorem rowCont_restrict [Fintype J] (hB : BrownianFiltration μ ℱ B) (S : Set J)
    [DecidablePred (· ∈ S)]
    (T : ℝ≥0) (f : OriginalRow ℱ μ T J) (hf : ∀ j, j ∉ S → f j = 0) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont (restrict_brownian hB S) T (restrictLp S f) t ω = rowCont hB T f t ω := by
  filter_upwards [rowCont_finite (restrict_brownian hB S) T (restrictLp S f), rowCont_finite hB T f,
    ae_all_iff.mpr fun j : J ↦ itoCont_zero_integrand hB j T] with ω h1 h2 h0 t
  rw [h1, h2]
  unfold itoVecCont
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j ↦ j ∈ S)]
  have hz : ∑ j : {j // ¬ j ∈ S}, itoCont B j.val T (f j.val) t ω = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hf j.val j.2]
    exact h0 j.val t
  rw [hz, add_zero]
  rfl

end Sources

end
end MindFormal.A930LoadedSources
