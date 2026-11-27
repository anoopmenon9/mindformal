import MindFormal.Run.AssembledContinuation
import MindFormal.Equations.PhysicalCoefficientRegularity

set_option linter.style.header false

/-! The auxiliary drift of CC1.4 and the drift CC1.5 adds back.

CC1.4's auxiliary process keeps activity's own decay `-ν x`, every trace's
D4 drift and the native reads, and drops the target, both relation writers
and the value writer. That drift is exactly the assembled drift of the same
coefficients with the input transform replaced by a bounded one below
`σg/2` (so every normalized target is zero), the binding share set to zero
and the presence switched off (`auxData`, `assembledDrift_auxData`). The
auxiliary process is therefore the native solution of these coefficients,
with the same reads, pauses, world and driver. The added drift `addDrift` is
the difference of the two assembled drifts: on activity `ν 𝒯`, on relations
and values exactly II's and III's drifts, and zero on every trace. It is
bounded on bounded physical states with bounded input (`addDrift_bounded`). -/

namespace MindFormal.A773ChangeOfMeasure
noncomputable section
open Set
open scoped NNReal

/-- A bounded input transform below `σg/2`: zero at and below zero and strictly
increasing above it. -/
def offTransform (p : ActivityParameters) : InputTransform where
  ψ z := p.σ * p.g / 2 * (1 - Real.exp (-max z 0))
  nonneg z := by
    have hc : 0 ≤ p.σ * p.g / 2 := by have := p.σ_pos; have := p.g_pos; positivity
    have he : Real.exp (-max z 0) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))
    exact mul_nonneg hc (by linarith)
  zero_of_nonpos z hz := by simp [max_eq_right hz]
  increasing := by
    intro a ha b hb hab
    simp only [mem_Ioi] at ha hb
    have he : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
    have hc : 0 < p.σ * p.g / 2 := by have := p.σ_pos; have := p.g_pos; positivity
    simp only [max_eq_left ha.le, max_eq_left hb.le]
    nlinarith

theorem offTransform_le (p : ActivityParameters) (z : ℝ) :
    (offTransform p).ψ z ≤ p.σ * p.g / 2 := by
  have hc : 0 ≤ p.σ * p.g / 2 := by have := p.σ_pos; have := p.g_pos; positivity
  have he := Real.exp_pos (-max z 0)
  change p.σ * p.g / 2 * (1 - Real.exp (-max z 0)) ≤ _
  nlinarith

theorem offTransform_locallyLipschitz (p : ActivityParameters) :
    LocallyLipschitz (offTransform p).ψ := by
  have hc : ContDiff ℝ 1 (fun y : ℝ ↦ p.σ * p.g / 2 * (1 - Real.exp (-y))) := by fun_prop
  have hf : LocallyLipschitz (fun y : ℝ ↦ p.σ * p.g / 2 * (1 - Real.exp (-y))) :=
    hc.locallyLipschitz
  have hg : LocallyLipschitz (fun z : ℝ ↦ max z 0) :=
    (LipschitzWith.id.max_const 0).locallyLipschitz
  exact hf.comp hg

variable {C T Λ : Type*} {n : ℕ}

/-- The coefficients of CC1.4's auxiliary process: the same data with every
target switched off, no binding share and no presence. -/
def auxData (d : MindDriftData C n T Λ) : MindDriftData C n T Λ :=
  { d with
    transform := offTransform d.activity
    β := 0
    presence := fun _ ↦ 0
    presenceDerivative := fun _ _ ↦ 0 }

/-- CC1.4's auxiliary drift: activity decays at `ν`, every trace follows D4,
relations and values have no drift. -/
def auxDrift (d : MindDriftData C n T Λ) (s : MindState C n T Λ) : MindState C n T Λ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun i ↦ -(d.activity.ν * mindActivity s i))
    (Sum.elim (fun _ ↦ 0) (fun il ↦ d.rate il.2 * (mindActivity s il.1 - mindTrace s il.1 il.2))))

variable [Fintype C] [Fintype Λ]

omit [Fintype Λ] in
theorem auxTarget_zero (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ)
    (i : C) :
    normalizedTarget (auxData d).activity.σ (auxData d).activity.g
      (assembledInputs (auxData d) u q s) i = 0 := by
  set J := assembledInputs (auxData d) u q s with hJdef
  have hσ := d.activity.σ_pos
  have hg := d.activity.g_pos
  have hJ : ∀ j, 0 ≤ J j := fun j ↦ (offTransform d.activity).nonneg _
  have hJi : J i ≤ d.activity.σ * d.activity.g / 2 := offTransform_le _ _
  have hP : d.activity.σ ≤ pool d.activity.σ J :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hJ j)
  have hPpos : 0 < pool d.activity.σ J := lt_of_lt_of_le hσ hP
  have hq : J i / pool d.activity.σ J ≤ d.activity.g / 2 := by
    rw [div_le_iff₀ hPpos]
    nlinarith
  change max (J i / pool d.activity.σ J - d.activity.g) 0 = 0
  exact max_eq_right (by linarith)

/-- The auxiliary coefficients' assembled drift is CC1.4's auxiliary drift. -/
theorem assembledDrift_auxData (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) : assembledDrift (auxData d) u q s = auxDrift d s := by
  funext c
  rcases c with ij | i | iba | il
  · simp [assembledDrift, auxData, auxDrift]
  · have h := auxTarget_zero d u q s i
    simp only [assembledDrift, auxDrift, Sum.elim_inr, Sum.elim_inl]
    rw [h]
    change d.activity.ν * (0 - mindActivity s i) = _
    ring
  · simp [assembledDrift, auxData, auxDrift]
  · simp [assembledDrift, auxData, auxDrift]

/-- The drift CC1.5 adds back to the auxiliary process. -/
def addDrift (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ) :
    MindState C n T Λ :=
  assembledDrift d u q s - assembledDrift (auxData d) u q s

theorem assembledDrift_eq_add (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) :
    assembledDrift d u q s = auxDrift d s + addDrift d u q s := by
  rw [addDrift, ← assembledDrift_auxData d u q s]
  abel

theorem addDrift_trace (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ)
    (i : C) (l : Λ) : addDrift d u q s (.inr (.inr (.inr (i, l)))) = 0 := by
  simp [addDrift, assembledDrift, auxData]

omit [Fintype C] [Fintype Λ] in
theorem auxData_regular [Fintype C] [Fintype T] [Fintype Λ] {d : MindDriftData C n T Λ}
    (hd : PhysicalCoefficientRegularity d) : PhysicalCoefficientRegularity (auxData d) where
  transform := offTransform_locallyLipschitz d.activity
  drive := hd.drive
  residue := hd.residue
  presence := fun _ _ ↦ ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩
  derivative := fun _ _ ↦ ⟨0, (LipschitzWith.const (fun _ : Λ ↦ (0 : ℝ))).lipschitzOnWith⟩
  reward := hd.reward
  response := hd.response
  gain := hd.gain
  beta_nonnegative := le_rfl
  beta_le_one := zero_le_one
  drive_growth := hd.drive_growth
  reward_growth := hd.reward_growth
  response_growth := hd.response_growth
  gain_bound := hd.gain_bound

/-- The physical drift is bounded on bounded physical states with bounded
input and binary attention. -/
theorem physicalDrift_bounded [Fintype T] {d : MindDriftData C n T Λ}
    (hd : PhysicalCoefficientRegularity d) {U R : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u q : C → ℝ) (s : MindState C n T Λ), 0 ≤ u → ‖u‖ ≤ U →
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) → (∀ i, 0 ≤ mindTrace s i) → ‖s‖ ≤ R →
      ‖assembledDrift d u q s‖ ≤ K := by
  obtain ⟨L, hL, hb⟩ := assembled_bounded_base_growth (extendMindData d)
    (extendMindData_regular d hd) hU hR
  refine ⟨L * (1 + R), by positivity, fun u q s hu huU hq hr hs ↦ ?_⟩
  rw [← extendMindData_drift_eq d u q s hu hq hr]
  have hq1 : ‖q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    have h := hq i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h <;> simp [h]
  have hbase : ‖fun j ↦ s (mindBaseCoordinate j)‖ ≤ R :=
    ((pi_norm_le_iff_of_nonneg (norm_nonneg s)).mpr fun j ↦ norm_le_pi_norm s _).trans hs
  exact (hb u q s huU hq1 hbase).trans (mul_le_mul_of_nonneg_left (by linarith) hL)

/-- The added drift is bounded on bounded physical states with bounded input
and binary attention. -/
theorem addDrift_bounded [Fintype T] {d : MindDriftData C n T Λ}
    (hd : PhysicalCoefficientRegularity d) {U R : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u q : C → ℝ) (s : MindState C n T Λ), 0 ≤ u → ‖u‖ ≤ U →
      (∀ i, q i ∈ ({0, 1} : Set ℝ)) → (∀ i, 0 ≤ mindTrace s i) → ‖s‖ ≤ R →
      ‖addDrift d u q s‖ ≤ K := by
  obtain ⟨K1, hK1, h1⟩ := physicalDrift_bounded hd hU hR
  obtain ⟨K2, hK2, h2⟩ := physicalDrift_bounded (auxData_regular hd) hU hR
  refine ⟨K1 + K2, by positivity, fun u q s hu huU hq hr hs ↦ ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (h1 u q s hu huU hq hr hs) (h2 u q s hu huU hq hr hs))

end
end MindFormal.A773ChangeOfMeasure
