import MindFormal.Chapters.Ch06.A761WidthSharpness.BranchRace
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The sought content's complete target on each native branch, computed from the run's
own links, values, activities and mode. When `j` wins at `d`, `j` is attended throughout
`[0, 1]` and the target stays within `w̄(20 + 9X)` of `79/210` (the drive `1/10 + 20·sat`
of the attended cue, the full pool with every signed link); when `ℓ` wins, `ℓ`'s attended
drive is near `1/10 + 20·(1/2) = 101/10` and the target is exactly zero on `[d, 1]`. -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open MindFormal.DeterministicBrownianShift.Joint
open scoped NNReal BigOperators

theorem link_sum_bound {X w : ℝ} (s : State)
    (hx : ∀ l, 0 ≤ mindActivity s l ∧ mindActivity s l ≤ X)
    (hW : ∀ k l, |mindRelation s k l| ≤ w) (k : Fin 3) :
    |∑ l, mindRelation s k l * mindActivity s l| ≤ 3 * (w * X) := by
  have hw : 0 ≤ w := (abs_nonneg _).trans (hW 0 0)
  calc |∑ l, mindRelation s k l * mindActivity s l|
      ≤ ∑ l, |mindRelation s k l * mindActivity s l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin 3, w * X := Finset.sum_le_sum fun l _ ↦ by
        rw [abs_mul, abs_of_nonneg (hx l).1]
        exact mul_le_mul (hW k l) (hx l).2 (hx l).1 hw
    _ = 3 * (w * X) := by simp

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Coord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {χ : ℝ} {hχ : 0 < χ} {K b : ℝ} {d : ℝ≥0}

theorem branch_target_eq (S : Small χ K b d) {ω : Ω} (D : BranchDraw hB hnull hχ d S.d_pos ω)
    (s : ℝ) : D.real.path.target 2 s = normalizedTarget 1 (1 / 10)
      (fun k ↦ max (drive (input k) (D.real.path.pulse s k)
        (mindValue (D.real.path.state s) k) + ∑ l, mindRelation (D.real.path.state s) k l *
          mindActivity (D.real.path.state s) l) 0) 2 := by
  unfold SharpPath.target
  rw [D.data, D.input]
  change normalizedTarget (mind ((d : ℝ) ^ 3) χ d).activity.σ
    (mind ((d : ℝ) ^ 3) χ d).activity.g _ 2 = _
  rw [mind_σ, mind_g]
  congr 1
  funext k
  rw [inputs_eq]

/-- **The `j` branch:** the sought target stays within `w̄(20 + 9X)` of `79/210` on `[0, 1]`. -/
theorem branch_target_j (S : Small χ K b d) {ω : Ω} (D : BranchDraw hB hnull hχ d S.d_pos ω)
    (Q : Quiet hB χ K b d ω)
    (h0 : ((branchExperiment hB hnull hχ d S.d_pos).observed.records 1 ω () true).val.val 0 =
      ((d : ℝ), Sum.inl 0)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |D.real.path.target 2 s - 79 / 210| ≤ S.wbar * (20 + 9 * boxX χ K) := by
  set st := D.real.path.state s
  obtain ⟨hin, hW, hv⟩ := branch_box S D Q s hs
  have hx : ∀ l, 0 ≤ mindActivity st l ∧ mindActivity st l ≤ boxX χ K := hin.1
  have hq (k : Fin 3) : D.real.path.pulse s k = if k = 0 then 1 else 0 := by
    rw [branch_mode S D 0 h0 hs k]
    by_cases hk : k = 0
    · subst hk
      by_cases hsd : s < d
      · simp [hsd, not_le.mpr hsd]
      · simp [hsd, le_of_not_gt hsd]
    · simp [hk]
  have hL := fun k ↦ link_sum_bound st hx hW k
  have hv00 : |mindValue st 0 0 ()| ≤ S.wbar := by
    have h := hv 0 0 ()
    have h0v : mindValue branchState 0 0 () = 0 := by
      change (if (0 : Fin 3) = 1 ∧ (0 : Fin 2) = 0 then 1 else 0 : ℝ) = 0; simp
    rwa [h0v, sub_zero] at h
  rw [branch_target_eq S D s, ← target_star]
  refine (normalizedTarget_lipschitz one_pos _ _ (fun _ ↦ le_max_right _ _)
    (fun l ↦ by fin_cases l <;> norm_num) 2).trans ?_
  rw [div_one, one_mul, Fin.sum_univ_three]
  have e0 : |max (drive (input 0) (D.real.path.pulse s 0) (mindValue st 0) +
      ∑ l, mindRelation st 0 l * mindActivity st l) 0 - ![1 / 10, (0 : ℝ), 1] 0| ≤
      20 * S.wbar + 3 * (S.wbar * boxX χ K) := by
    rw [show ![1 / 10, (0 : ℝ), 1] 0 = max (1 / 10) 0 by norm_num]
    refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
    rw [hq 0]
    simp only [↓reduceIte]
    have hs0 := sat_le_abs (mindValue st 0 0 ())
    have hsn := sat_nonneg (mindValue st 0 0 ())
    change |0 + 1 * (1 / 10 + 20 * sat (mindValue st 0 0 ())) +
      ∑ l, mindRelation st 0 l * mindActivity st l - 1 / 10| ≤ _
    rw [show (0 : ℝ) + 1 * (1 / 10 + 20 * sat (mindValue st 0 0 ())) +
      ∑ l, mindRelation st 0 l * mindActivity st l - 1 / 10 =
      20 * sat (mindValue st 0 0 ()) + ∑ l, mindRelation st 0 l * mindActivity st l by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity)]
    linarith [hL 0]
  have e1 : |max (drive (input 1) (D.real.path.pulse s 1) (mindValue st 1) +
      ∑ l, mindRelation st 1 l * mindActivity st l) 0 - ![1 / 10, (0 : ℝ), 1] 1| ≤
      3 * (S.wbar * boxX χ K) := by
    rw [show ![1 / 10, (0 : ℝ), 1] 1 = max 0 0 by norm_num]
    refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
    rw [hq 1]
    simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
    change |(0 : ℝ) + 0 * _ + ∑ l, mindRelation st 1 l * mindActivity st l - 0| ≤ _
    simpa using hL 1
  have e2 : |max (drive (input 2) (D.real.path.pulse s 2) (mindValue st 2) +
      ∑ l, mindRelation st 2 l * mindActivity st l) 0 - ![1 / 10, (0 : ℝ), 1] 2| ≤
      3 * (S.wbar * boxX χ K) := by
    rw [show ![1 / 10, (0 : ℝ), 1] 2 = max 1 0 by norm_num]
    refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
    rw [hq 2]
    simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
    change |(1 : ℝ) + 0 * _ + ∑ l, mindRelation st 2 l * mindActivity st l - 1| ≤ _
    simpa using hL 2
  have := S.wbar_nonneg
  nlinarith [e0, e1, e2]

/-- **The `ℓ` branch:** the sought target is zero on `[d, 1]`. -/
theorem branch_target_l (S : Small χ K b d) {ω : Ω} (D : BranchDraw hB hnull hχ d S.d_pos ω)
    (Q : Quiet hB χ K b d ω)
    (h0 : ((branchExperiment hB hnull hχ d S.d_pos).observed.records 1 ω () true).val.val 0 =
      ((d : ℝ), Sum.inl 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hds : (d : ℝ) ≤ s) :
    D.real.path.target 2 s = 0 := by
  set st := D.real.path.state s
  obtain ⟨hin, hW, hv⟩ := branch_box S D Q s hs
  have hx : ∀ l, 0 ≤ mindActivity st l ∧ mindActivity st l ≤ boxX χ K := hin.1
  have hq (k : Fin 3) : D.real.path.pulse s k = if k = 1 then 1 else 0 := by
    rw [branch_mode S D 1 h0 hs k]
    have hns : ¬ s < d := not_lt.mpr hds
    by_cases hk : k = 1 <;> simp [hk, hns, hds]
  have hL := fun k ↦ link_sum_bound st hx hW k
  have hv10 : |mindValue st 1 0 () - 1| ≤ S.wbar := by
    have h := hv 1 0 ()
    have h0v : mindValue branchState 1 0 () = 1 := by
      change (if (1 : Fin 3) = 1 ∧ (0 : Fin 2) = 0 then 1 else 0 : ℝ) = 1; simp
    rwa [h0v] at h
  have hsat : 1 / 2 - S.wbar ≤ sat (mindValue st 1 0 ()) := by
    have h := (sat_lipschitz.dist_le_mul (mindValue st 1 0 ()) 1)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, sat_one] at h
    linarith [(abs_le.mp h).1]
  have hw := S.wbar_nonneg
  have hX : 0 ≤ boxX χ K := by unfold boxX; have := mul_nonneg hχ.le S.K_pos.le; linarith
  have hell : S.wbar * (20 + 30 * boxX χ K) < 2 := S.ell
  set J : Fin 3 → ℝ := fun k ↦ max (drive (input k) (D.real.path.pulse s k)
    (mindValue st k) + ∑ l, mindRelation st k l * mindActivity st l) 0 with hJdef
  have hJ0 : 0 ≤ J 0 := le_max_right _ _
  have hJ1 : 101 / 10 - 20 * S.wbar - 3 * (S.wbar * boxX χ K) ≤ J 1 := by
    refine le_trans ?_ (le_max_left _ _)
    rw [hq 1]
    change _ ≤ (0 : ℝ) + (if (1 : Fin 3) = 1 then 1 else 0) *
      (1 / 10 + 20 * sat (mindValue st 1 0 ())) + _
    simp only [↓reduceIte, one_mul]
    linarith [(abs_le.mp (hL 1)).1]
  have hJ2 : J 2 ≤ 1 + 3 * (S.wbar * boxX χ K) := by
    refine max_le ?_ (by positivity)
    rw [hq 2]
    change (1 : ℝ) + (if (2 : Fin 3) = 1 then 1 else 0) * _ + _ ≤ _
    simp only [show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, zero_mul, add_zero]
    linarith [(abs_le.mp (hL 2)).2]
  have hJ2n : 0 ≤ J 2 := le_max_right _ _
  have hpool : 0 < 1 + (J 0 + J 1 + J 2) := by linarith
  rw [branch_target_eq S D s]
  change normalizedTarget 1 (1 / 10) J 2 = 0
  unfold normalizedTarget pool
  rw [Fin.sum_univ_three]
  have hell' : 20 * S.wbar + 30 * (S.wbar * boxX χ K) < 2 :=
    calc _ = S.wbar * (20 + 30 * boxX χ K) := by ring
      _ < 2 := hell
  apply max_eq_right
  rw [sub_nonpos, div_le_iff₀ hpool]
  linarith

end
end MindFormal.A761WidthSharpness
