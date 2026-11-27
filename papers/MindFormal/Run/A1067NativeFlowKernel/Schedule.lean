/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1067NativeFlowKernel.Coeff
import MindFormal.Tools.DeterministicItoGaussian
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! **The localized equation along an input and an attention schedule** (P3-12 §1.1–§1.2). The
localized coefficients read a predictable parameter path, the input and the attention mode; they
are a coefficient family of the library's reflected equation, Lipschitz with one constant and
bounded, and two of them differ by at most `L` times the gap of their parameters. An attention
schedule of `k` foci is a list of times and labels; its mode attends label `ℓ` on each half-open
pulse `(t_j, t_j + ρ]` (times clamped to `[0, H]`), a binary vector; two schedules with the same
labels have modes differing on a set of times of measure at most `2 Σ_j |t_j − t_j'|`. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open MeasureTheory Set GroupsWorld ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open scoped NNReal ENNReal Topology

variable {N n p q m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  (I : EquationInstance N n (Fin p) (Fin q) (Fin m)) (hI : HSInstanceAdmission I)


theorem lipschitz_triple (a b : Fin N → ℝ) :
    LipschitzWith 1 (fun x : St N n p q ↦ (a, b, x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp [Prod.dist_eq]

theorem dist_triple_le (a b a' b' : Fin N → ℝ) (x : St N n p q) :
    dist (a, b, x) (a', b', x) ≤ ‖(a, b) - (a', b')‖ := by
  simp only [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
  exact max_le_max le_rfl (max_le le_rfl (norm_nonneg _))

theorem norm_fst_sub_le {α β : Type*} [SeminormedAddCommGroup α] [SeminormedAddCommGroup β]
    (a b : α × β) : ‖a.1 - b.1‖ ≤ dist a b := by
  rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _

theorem norm_snd_sub_le {α β : Type*} [SeminormedAddCommGroup α] [SeminormedAddCommGroup β]
    (a b : α × β) : ‖a.2 - b.2‖ ≤ dist a b := by
  rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _

/-- **The localized coefficient family** at input bound `U` and state radius `R`, reading the
predictable parameter path `par = (input, mode)`. -/
def locCoeff (U R : ℝ≥0) (par : ℝ≥0 × Ω → (Fin N → ℝ) × (Fin N → ℝ))
    (hpar : Measurable[ℱ.predictable] par) : LipschitzCoeff ℱ (Idx N n p q) (Fin m) where
  drift z x := (clampedMap I hI U R ((par z).1, (par z).2, x)).1
  amp z x := (clampedMap I hI U R ((par z).1, (par z).2, x)).2
  drift_meas x := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (continuous_fst.comp (clampedMap_lipschitz I hI U R).continuous).measurable.comp
      ((measurable_fst.comp hpar).prodMk ((measurable_snd.comp hpar).prodMk measurable_const))
      |>.stronglyMeasurable
  amp_meas x := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (continuous_snd.comp (clampedMap_lipschitz I hI U R).continuous).measurable.comp
      ((measurable_fst.comp hpar).prodMk ((measurable_snd.comp hpar).prodMk measurable_const))
      |>.stronglyMeasurable
  L := mapLip I hI U R
  drift_lip z := by
    have h := (LipschitzWith.prod_fst.comp (clampedMap_lipschitz I hI U R)).comp
      (lipschitz_triple (par z).1 (par z).2)
    simp only [one_mul, mul_one] at h
    exact h
  amp_lip z := by
    have h := (LipschitzWith.prod_snd.comp (clampedMap_lipschitz I hI U R)).comp
      (lipschitz_triple (par z).1 (par z).2)
    simp only [one_mul, mul_one] at h
    exact h
  K := mapBound I hI U R
  drift_zero z := (norm_fst_le _).trans (norm_clampedMap_le I hI U R _)
  amp_zero z := (norm_snd_le _).trans (norm_clampedMap_le I hI U R _)

variable {U R : ℝ≥0} {par par' : ℝ≥0 × Ω → (Fin N → ℝ) × (Fin N → ℝ)}
  {hpar : Measurable[ℱ.predictable] par} {hpar' : Measurable[ℱ.predictable] par'}

theorem locCoeff_drift_le (z : ℝ≥0 × Ω) (x : St N n p q) :
    ‖(locCoeff I hI U R par hpar).drift z x‖ₑ ≤ mapBound I hI U R := by
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal ((norm_fst_le _).trans (norm_clampedMap_le I hI U R _))

theorem locCoeff_amp_le (z : ℝ≥0 × Ω) (x : St N n p q) (c : Idx N n p q) (j : Fin m) :
    ‖(locCoeff I hI U R par hpar).amp z x c j‖ₑ ≤ mapBound I hI U R := by
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ c).trans ((norm_snd_le _).trans
    (norm_clampedMap_le I hI U R _)))

/-- **Two parameter paths, one gap**: the coefficients differ by at most `L` times the parameter
gap, and at most twice the bound. -/
theorem locCoeff_gap :
    CoeffGap (locCoeff I hI U R par hpar) (locCoeff I hI U R par' hpar') (mapLip I hI U R)
      (fun z ↦ min (2 * mapBound I hI U R) (mapLip I hI U R * ‖par z - par' z‖ₑ))
      (fun z ↦ min (2 * mapBound I hI U R) (mapLip I hI U R * ‖par z - par' z‖ₑ)) where
  lip := le_rfl
  lip' := le_rfl
  drift z x := by
    have hd : dist (clampedMap I hI U R ((par z).1, (par z).2, x))
        (clampedMap I hI U R ((par' z).1, (par' z).2, x)) ≤
          mapLip I hI U R * ‖par z - par' z‖ := by
      refine ((clampedMap_lipschitz I hI U R).dist_le_mul _ _).trans ?_
      gcongr
      exact dist_triple_le _ _ _ _ x
    refine le_min ?_ ?_
    · refine (enorm_sub_le).trans ?_
      rw [two_mul]
      exact add_le_add (locCoeff_drift_le I hI z x) (locCoeff_drift_le I hI z x)
    · rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ofReal_norm, ← ENNReal.ofReal_mul
        (NNReal.coe_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((norm_fst_sub_le _ _).trans hd)
  amp z x c j := by
    have hd : dist (clampedMap I hI U R ((par z).1, (par z).2, x))
        (clampedMap I hI U R ((par' z).1, (par' z).2, x)) ≤
          mapLip I hI U R * ‖par z - par' z‖ := by
      refine ((clampedMap_lipschitz I hI U R).dist_le_mul _ _).trans ?_
      gcongr
      exact dist_triple_le _ _ _ _ x
    refine le_min ?_ ?_
    · refine (enorm_sub_le).trans ?_
      rw [two_mul]
      exact add_le_add (locCoeff_amp_le I hI z x c j) (locCoeff_amp_le I hI z x c j)
    · rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ofReal_norm, ← ENNReal.ofReal_mul
        (NNReal.coe_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      change ‖((clampedMap I hI U R ((par z).1, (par z).2, x)).2 -
        (clampedMap I hI U R ((par' z).1, (par' z).2, x)).2) c j‖ ≤ _
      exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ c).trans
        ((norm_snd_sub_le _ _).trans hd))

/-! ### Attention schedules -/

/-- The pulse start of a focus time, clamped into `[0, H]`. -/
def pulseStart (H : ℝ≥0) (t : ℝ) : ℝ≥0 := min H t.toNNReal

theorem abs_pulseStart_sub_le (H : ℝ≥0) (t t' : ℝ) :
    |((pulseStart H t : ℝ≥0) : ℝ) - pulseStart H t'| ≤ |t - t'| := by
  have h1 : |((t.toNNReal : ℝ≥0) : ℝ) - t'.toNNReal| ≤ |t - t'| := by
    simp only [Real.coe_toNNReal']
    exact abs_max_sub_max_le_abs t t' 0
  unfold pulseStart
  push_cast
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) h1)

/-- The pulse of focus `j`: the half-open interval after its start, of length `ρ`. -/
def pulse (H ρ : ℝ≥0) (s : ℝ) : Set ℝ≥0 := Ioc (pulseStart H s) (pulseStart H s + ρ)

theorem measurableSet_pulse (H ρ : ℝ≥0) (s : ℝ) : MeasurableSet (pulse H ρ s) := measurableSet_Ioc

open Classical in
/-- **The attention mode of a schedule**: label `i` is attended at time `r` when some focus of the
schedule on `i` has `r` in its pulse. -/
def schedMode (H ρ : ℝ≥0) {k : ℕ} (w : Fin k → Fin N) (t : Fin k → ℝ) (r : ℝ≥0) : Fin N → ℝ :=
  fun i ↦ if ∃ j, w j = i ∧ r ∈ pulse H ρ (t j) then 1 else 0

theorem schedMode_binary (H ρ : ℝ≥0) {k : ℕ} (w : Fin k → Fin N) (t : Fin k → ℝ) (r : ℝ≥0)
    (i : Fin N) : schedMode H ρ w t r i ∈ ({0, 1} : Set ℝ) := by
  unfold schedMode; split_ifs <;> simp

theorem norm_schedMode_le (H ρ : ℝ≥0) {k : ℕ} (w : Fin k → Fin N) (t : Fin k → ℝ) (r : ℝ≥0) :
    ‖schedMode H ρ w t r‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    unfold schedMode; split_ifs <;> simp

theorem measurable_schedMode (H ρ : ℝ≥0) {k : ℕ} (w : Fin k → Fin N) (t : Fin k → ℝ) :
    Measurable (schedMode H ρ w t) := by
  classical
  refine measurable_pi_iff.mpr fun i ↦ Measurable.ite ?_ measurable_const measurable_const
  have he : {r : ℝ≥0 | ∃ j, w j = i ∧ r ∈ pulse H ρ (t j)} =
      ⋃ j ∈ Finset.univ.filter (fun j ↦ w j = i), pulse H ρ (t j) := by
    ext r; simp
  rw [he]
  exact Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_Ioc

/-- Where two schedules with the same labels attend differently, some focus's pulses differ. -/
theorem enorm_schedMode_sub_le (H ρ : ℝ≥0) {k : ℕ} (w : Fin k → Fin N) (t t' : Fin k → ℝ)
    (r : ℝ≥0) : ‖schedMode H ρ w t r - schedMode H ρ w t' r‖ₑ ≤
      ∑ j, (symmDiff (pulse H ρ (t j)) (pulse H ρ (t' j))).indicator (fun _ ↦ (1 : ℝ≥0∞)) r := by
  classical
  by_cases hd : ∃ j, r ∈ symmDiff (pulse H ρ (t j)) (pulse H ρ (t' j))
  · obtain ⟨j, hj⟩ := hd
    have h1 : ‖schedMode H ρ w t r - schedMode H ρ w t' r‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_one.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_)
      simp only [Pi.sub_apply, schedMode]
      split_ifs <;> simp
    refine h1.trans ?_
    calc (1 : ℝ≥0∞) = (symmDiff (pulse H ρ (t j)) (pulse H ρ (t' j))).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) r := by rw [indicator_of_mem hj]
      _ ≤ _ := Finset.single_le_sum (f := fun j ↦ (symmDiff (pulse H ρ (t j))
          (pulse H ρ (t' j))).indicator (fun _ ↦ (1 : ℝ≥0∞)) r) (fun _ _ ↦ bot_le)
          (Finset.mem_univ j)
  · push Not at hd
    have heq : schedMode H ρ w t r = schedMode H ρ w t' r := by
      funext i
      have hiff : (∃ j, w j = i ∧ r ∈ pulse H ρ (t j)) ↔ ∃ j, w j = i ∧ r ∈ pulse H ρ (t' j) := by
        constructor
        · rintro ⟨j, hw, hr⟩
          refine ⟨j, hw, ?_⟩
          by_contra hn
          exact hd j (Or.inl ⟨hr, hn⟩)
        · rintro ⟨j, hw, hr⟩
          refine ⟨j, hw, ?_⟩
          by_contra hn
          exact hd j (Or.inr ⟨hr, hn⟩)
      simp only [schedMode, hiff]
    rw [heq, sub_self, enorm_zero]
    exact bot_le

/-- Two pulses of equal length differ on a set of measure at most twice the gap of their starts. -/
theorem timeMeasure_symmDiff_pulse_le (H ρ : ℝ≥0) (s s' : ℝ) :
    timeMeasure (symmDiff (pulse H ρ s) (pulse H ρ s')) ≤ 2 * ENNReal.ofReal |s - s'| := by
  set a := pulseStart H s
  set a' := pulseStart H s'
  have key : ∀ b b' : ℝ≥0, b ≤ b' → timeMeasure (symmDiff (Ioc b (b + ρ)) (Ioc b' (b' + ρ))) ≤
      2 * ENNReal.ofReal ((b' : ℝ) - b) := by
    intro b b' hbb'
    have h1 : Ioc b (b + ρ) \ Ioc b' (b' + ρ) ⊆ Ioc b b' := by
      rintro x ⟨⟨hx1, hx2⟩, hx3⟩
      refine ⟨hx1, ?_⟩
      by_contra hc
      push Not at hc
      exact hx3 ⟨hc, hx2.trans (add_le_add hbb' le_rfl)⟩
    have h2 : Ioc b' (b' + ρ) \ Ioc b (b + ρ) ⊆ Ioc (b + ρ) (b' + ρ) := by
      rintro x ⟨⟨hx1, hx2⟩, hx3⟩
      refine ⟨?_, hx2⟩
      by_contra hc
      push Not at hc
      exact hx3 ⟨lt_of_le_of_lt hbb' hx1, hc⟩
    calc timeMeasure (symmDiff (Ioc b (b + ρ)) (Ioc b' (b' + ρ)))
        ≤ timeMeasure (Ioc b (b + ρ) \ Ioc b' (b' + ρ)) +
            timeMeasure (Ioc b' (b' + ρ) \ Ioc b (b + ρ)) := measure_union_le _ _
      _ ≤ timeMeasure (Ioc b b') + timeMeasure (Ioc (b + ρ) (b' + ρ)) :=
          add_le_add (measure_mono h1) (measure_mono h2)
      _ = 2 * ENNReal.ofReal ((b' : ℝ) - b) := by
          rw [timeMeasure_Ioc, timeMeasure_Ioc, two_mul]
          congr 2
          push_cast; ring
  rcases le_total a a' with h | h
  · refine (key a a' h).trans ?_
    gcongr
    exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact abs_pulseStart_sub_le H s s')
  · rw [symmDiff_comm]
    refine (key a' a h).trans ?_
    gcongr
    exact (le_abs_self _).trans (abs_pulseStart_sub_le H s s')

/-- **The modes of two schedules differ on a set of measure at most `2 Σ_j |t_j − t_j'|`.** -/
theorem lintegral_schedMode_sub_le (H ρ : ℝ≥0) {k : ℕ} (w : Fin k → Fin N) (t t' : Fin k → ℝ)
    (S : Set ℝ≥0) :
    ∫⁻ r in S, ‖schedMode H ρ w t r - schedMode H ρ w t' r‖ₑ ∂timeMeasure ≤
      ∑ j, 2 * ENNReal.ofReal |t j - t' j| := by
  refine (lintegral_mono fun r ↦ enorm_schedMode_sub_le H ρ w t t' r).trans ?_
  rw [lintegral_finsetSum _ fun j _ ↦ measurable_const.indicator
    ((measurableSet_pulse H ρ _).symmDiff (measurableSet_pulse H ρ _))]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [lintegral_indicator ((measurableSet_pulse H ρ _).symmDiff (measurableSet_pulse H ρ _)),
    setLIntegral_const, one_mul]
  exact (Measure.restrict_apply_le _ _).trans (timeMeasure_symmDiff_pulse_le H ρ _ _)

/-! ### Input families -/

/-- **An input family**: for each parameter `z`, a measurable nonnegative input path, bounded by
`bound`, depending on `z` with Lipschitz constant `lip` uniformly in time. -/
structure InputFamily (N : ℕ) where
  u : ℝ → ℝ≥0 → Fin N → ℝ
  meas : ∀ z, Measurable (u z)
  bound : ℝ≥0
  le_bound : ∀ z t, ‖u z t‖ ≤ bound
  nonneg : ∀ z t, 0 ≤ u z t
  lip : ℝ≥0
  lipschitz : ∀ z z' t, ‖u z t - u z' t‖ ≤ lip * |z - z'|

end
end MindFormal.A1067NativeFlowKernel
