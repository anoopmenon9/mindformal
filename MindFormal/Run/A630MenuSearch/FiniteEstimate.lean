import MindFormal.Run.A630TwoRaces.FiniteWinner
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630MenuSearch
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair A630TwoRaces
open scoped NNReal BigOperators
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : Prefix.Parameters E a H}

/-- The source's local pulse-drive budget covers every binary native mode,
without prescribing IV's selections or discarding an entering pulse. -/
structure PulseBudget (C : FiniteData P) where
  bound : ℝ≥0
  drive : ∀ s, InCorridorBox P.center P.X P.Xr P.W P.v s → ∀ u ∈ P.inputs,
    ∀ q : Fin (N a) → ℝ, (∀ j, q j ∈ ({0, 1} : Set ℝ)) → ∀ i,
    |(E.observed.member a).drive (u i) (q i) (mindValue s i) -
      (E.observed.member a).drive (u i) 0 (mindValue s i)| ≤ bound

namespace PulseBudget
variable {C : FiniteData P} (D : PulseBudget C)

def Q : ℝ := C.Q + C.LT * D.bound
def activityError : ℝ := (2 * C.b + D.Q) *
  Real.exp ((E.observed.member a).activity.ν * C.LW * H)
def scoreError (Lx Lv : ℝ) : ℝ := Lx * D.activityError + Lv * C.Ev

theorem Q_nonneg : 0 ≤ D.Q := add_nonneg C.Q_nonneg (mul_nonneg C.LT_nonneg D.bound.coe_nonneg)
theorem error_nonneg : 0 ≤ D.activityError := by
  exact mul_nonneg (add_nonneg (by positivity) D.Q_nonneg) (Real.exp_pos _).le

variable {ω : Ω} (G : CertifiedPath P ω)

theorem target_discrepancy (t : ℝ≥0) (ht : t ≤ H)
    (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω) (i : Fin (N a)) :
    |G.realization.path.target i t - C.referenceTarget i t| ≤
      D.Q + C.LW * ‖mindActivity (E.observed.path a t ω) - C.reference t‖ := by
  let q := G.realization.path.pulse (t : ℝ)
  let s := E.observed.path a t ω
  let u := E.observed.input t ω a
  let d := (E.observed.member a).drift
  have hb := G.box t ht htu
  have hu := P.input ω G.stream t ht htu
  have hn : 0 ≤ u := by
    simpa only [u, G.realization.input, Real.toNNReal_coe] using
      G.realization.path.input_nonneg t
  have hq : ∀ j, q j ∈ ({0, 1} : Set ℝ) := G.realization.path.pulse_mem t
  have hraw (j) : |corridorRaw d u q s j - corridorRaw d u 0 s j| ≤ D.bound := by
    have he : corridorRaw d u q s j - corridorRaw d u 0 s j =
        d.drive (u j) (q j) (mindValue s j) - d.drive (u j) 0 (mindValue s j) := by
      simp only [corridorRaw, rawInput, Pi.zero_apply]
      ring
    rw [he]
    exact D.drive s hb u hu q hq j
  have hJ (j) : |assembledInputs d u q s j - assembledInputs d u 0 s j| ≤ C.Lψ * D.bound :=
    (C.transform s s u u q 0 hb hb hn hu hn hu hq (fun _ ↦ by simp) j).trans
      (mul_le_mul_of_nonneg_left (hraw j) C.Lψ.coe_nonneg)
  have hpulse : |G.realization.path.target i t - unfocusedTarget G.realization.path i t| ≤
      C.LT * D.bound := by
    have hh := normalizedTarget_lipschitz (g := d.activity.g) d.activity.σ_pos
      (assembledInputs d u q s) (assembledInputs d u 0 s)
      (fun _ ↦ d.transform.nonneg _) (fun _ ↦ d.transform.nonneg _) i
    have hs := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin (N a)))) ↦ hJ j
    have hc := hh.trans (mul_le_mul_of_nonneg_left hs (one_div_pos.mpr d.activity.σ_pos).le)
    have hσ : d.activity.σ = (E.observed.member a).activity.σ := rfl
    rw [hσ] at hc
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
    rw [SharpPath.target, unfocusedTarget, G.realization.data, G.realization.input,
      G.realization.state, Real.toNNReal_coe]
    convert hc using 1 <;> dsimp only [FiniteData.LT, d, u, q, s] <;> first | rfl | ring
  have hh := (abs_sub_le (G.realization.path.target i t)
    (unfocusedTarget G.realization.path i t) (C.referenceTarget i t)).trans
    (add_le_add hpulse (C.target_discrepancy G t ht htu i))
  dsimp only [Q]
  linarith

include G in
theorem activity_estimate (t : ℝ≥0) (ht : t ≤ H)
    (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω) (i : Fin (N a)) :
    |mindActivity (E.observed.path a t ω) i - C.reference t i| ≤ D.activityError := by
  have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 (H : ℝ) := by
    rw [uIcc_of_le t.coe_nonneg, uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc le_rfl (show (t : ℝ) ≤ H from ht)
  have hbef (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) :
      (s.toNNReal : WithTop ℝ≥0) ≤ P.endTime ω :=
    (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans htu
  have hH (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) : s.toNNReal ≤ H :=
    (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
  have hz (s : ℝ) (j : Fin (N a)) :
      directPulse G.realization.path G.realization.path.target j s = 0 := by
    simp [directPulse, expConv]
  have he := signed_path_estimate G.realization.path t.coe_nonneg C.b.coe_nonneg
    D.Q_nonneg C.LW_nonneg (show (0 : ℝ) ≤ 0 from le_rfl)
    G.realization.path.target C.referenceTarget C.reference
    (fun j ↦ G.realization.path.target_integrable j t.coe_nonneg)
    (fun j ↦ (C.reference_integrable j).mono_set hsub)
    (by
      intro s hs j
      rw [G.realization.state, Real.toNNReal_zero, C.initial ω G.stream, G.realization.data]
      exact C.reference_formula s ⟨hs.1, hs.2.trans (show (t : ℝ) ≤ H from ht)⟩ j)
    (fun s hs j ↦ (G.noise _ _ (hH s hs) (hbef s hs)).trans (C.allowance _))
    (fun s _ j ↦ by simp [hz])
    (by
      intro s hs j
      have hh := D.target_discrepancy G s.toNNReal (hH s hs) (hbef s hs) j
      rw [Real.coe_toNNReal s hs.1, ← G.realization.state s] at hh
      exact hh) (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩ i
  rw [hz, sub_zero, G.realization.state, Real.toNNReal_coe, G.realization.data] at he
  simp only [mul_zero, add_zero] at he
  apply he.trans
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ H from ht)
      (mul_nonneg (E.observed.member a).activity.ν_pos.le C.LW_nonneg)))
    (add_nonneg (by positivity) D.Q_nonneg)

end PulseBudget
end
end MindFormal.A630MenuSearch
