import MindFormal.Tools.Afriat
set_option linter.style.header false

namespace MindFormal.Afriat
noncomputable section
open Set
open scoped BigOperators
variable {I C : Type*} [Fintype I] [Nonempty I] [Fintype C]

def expenditure (p x : I → C → ℝ) (i j : I) : ℝ :=
  ∑ c, p i c * (x j c - x i c)

def plane (p x : I → C → ℝ) (u m : I → ℝ) (i : I) (y : C → ℝ) : ℝ :=
  u i + m i * ∑ c, p i c * (y c - x i c)

/-- The finite minimum of Afriat's supporting affine planes. -/
def envelope (p x : I → C → ℝ) (u m : I → ℝ) (y : C → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ plane p x u m i y)

theorem envelope_le (p x : I → C → ℝ) (u m : I → ℝ) (i : I) (y : C → ℝ) :
    envelope p x u m y ≤ plane p x u m i y :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem envelope_at_observation (p x : I → C → ℝ) (u m : I → ℝ)
    (hu : ∀ i j, u j ≤ u i + m i * expenditure p x i j) (j : I) :
    envelope p x u m (x j) = u j := by
  apply le_antisymm
  · simpa [plane] using envelope_le p x u m j (x j)
  · exact Finset.le_inf' _ _ (fun i _ ↦ hu i j)

theorem envelope_continuous (p x : I → C → ℝ) (u m : I → ℝ) :
    Continuous (envelope p x u m) := by
  apply Continuous.finset_inf'_apply
  intro i _
  unfold plane
  fun_prop

omit [Fintype I] [Nonempty I] in
theorem plane_affine (p x : I → C → ℝ) (u m : I → ℝ)
    (i : I) (y z : C → ℝ) {a b : ℝ} (hab : a + b = 1) :
    plane p x u m i (a • y + b • z) = a * plane p x u m i y +
      b * plane p x u m i z := by
  have hs : (∑ c, p i c * ((a • y + b • z) c - x i c)) =
      a * ∑ c, p i c * (y c - x i c) + b * ∑ c, p i c * (z c - x i c) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [congrArg (fun q : ℝ ↦ q * (p i c * x i c)) hab]
  unfold plane
  rw [hs]
  nlinarith [congrArg (fun q : ℝ ↦ q * u i) hab]

/-- Concavity follows directly from the lower envelope, including ties. -/
theorem envelope_concave (p x : I → C → ℝ) (u m : I → ℝ) :
    ConcaveOn ℝ univ (envelope p x u m) := by
  refine ⟨convex_univ, ?_⟩
  intro y _ z _ a b ha hb hab
  apply Finset.le_inf'
  intro i _
  rw [plane_affine p x u m i y z hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (envelope_le p x u m i y) ha)
    (mul_le_mul_of_nonneg_left (envelope_le p x u m i z) hb)

/-- Positive prices and multipliers make the envelope strictly increasing
when at least one coordinate rises and none falls. -/
theorem envelope_increasing (p x : I → C → ℝ) (u m : I → ℝ)
    (hp : ∀ i c, 0 < p i c) (hm : ∀ i, 0 < m i)
    (y z : C → ℝ) (hyz : ∀ c, y c ≤ z c) (hlt : ∃ c, y c < z c) :
    envelope p x u m y < envelope p x u m z := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i ↦ plane p x u m i z)
  have hs : 0 < ∑ c, p i c * (z c - y c) := by
    apply Finset.sum_pos'
    · intro c _
      exact mul_nonneg (hp i c).le (sub_nonneg.mpr (hyz c))
    · obtain ⟨c,hc⟩ := hlt
      exact ⟨c, Finset.mem_univ _, mul_pos (hp i c) (sub_pos.mpr hc)⟩
  have hd : (∑ c, p i c * (z c - y c)) =
      (∑ c, p i c * (z c - x i c)) - ∑ c, p i c * (y c - x i c) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    ring
  have hd' : plane p x u m i y < plane p x u m i z := by
    dsimp [plane]
    rw [hd] at hs
    nlinarith [mul_pos (hm i) hs]
  exact (envelope_le p x u m i y).trans_lt (hd'.trans_eq hi.symm)

omit [Fintype I] [Nonempty I] in
/-- Topological local nonsatiation, relative to the declared bundle domain. -/
def Nonsatiated (D : Set (C → ℝ)) (U : (C → ℝ) → ℝ) : Prop :=
  ∀ y ∈ D, ∀ V, IsOpen V → y ∈ V → ∃ z ∈ V, z ∈ D ∧ U y < U z

omit [Fintype I] [Nonempty I] in
/-- Local nonsatiation makes strict budget slack a strict revealed
preference. This proves the necessary GARP direction on any domain. -/
theorem nonsatiated_rationalization_garp (D : Set (C → ℝ))
    (p x : I → C → ℝ) (hx : ∀ i, x i ∈ D) (U : (C → ℝ) → ℝ)
    (hns : Nonsatiated D U)
    (hr : ∀ i, ∀ y ∈ D, (∑ c, p i c * (y c - x i c)) ≤ 0 → U y ≤ U (x i)) :
    GARP (expenditure p x) := by
  intro i j hij
  have hord : U (x j) ≤ U (x i) := by
    induction hij using Relation.ReflTransGen.head_induction_on with
    | refl => exact le_rfl
    | @head a b hab _ ih => exact ih.trans (hr a (x b) (hx b) hab)
  by_contra hn
  let V : Set (C → ℝ) := {y | (∑ c, p j c * (y c - x j c)) < 0}
  have hv : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨z,hz,hzD,huz⟩ := hns (x i) (hx i) V hv (lt_of_not_ge hn)
  have hu := hr j z hzD hz.le
  linarith

/-- The explicit envelope is locally nonsatiated on nonnegative bundles.
The nonempty commodity catalogue and strictly positive prices are explicit. -/
theorem envelope_nonsatiated [Nonempty C] (p x : I → C → ℝ) (u m : I → ℝ)
    (hp : ∀ i c, 0 < p i c) (hm : ∀ i, 0 < m i) :
    Nonsatiated {y | ∀ c, 0 ≤ y c} (envelope p x u m) := by
  intro y hy V hv hyv
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hv y hyv
  let z : C → ℝ := fun c ↦ y c + ε / 2
  have hδ : 0 < ε / 2 := half_pos hε
  have hdist : dist z y ≤ ε / 2 := by
    apply (dist_pi_le_iff hδ.le).mpr
    intro c
    simp [z, abs_of_pos hε]
  refine ⟨z, hball (lt_of_le_of_lt hdist (half_lt_self hε)), ?_, ?_⟩
  · intro c
    exact add_nonneg (hy c) hδ.le
  · apply envelope_increasing p x u m hp hm y z
    · intro c
      dsimp [z]
      linarith
    · exact ⟨Classical.arbitrary C, by dsimp [z]; linarith⟩

omit [Fintype I] in
/-- A GARP data set has an explicit continuous concave rationalizer.
Strict positivity of prices is needed for nonsatiation, not for this
budget-optimality statement, which includes every bundle in each budget. -/
theorem garp_rationalization [Finite I] (p x : I → C → ℝ) (hg : GARP (expenditure p x)) :
    ∃ U : (C → ℝ) → ℝ, Continuous U ∧ ConcaveOn ℝ univ U ∧
      ∀ i y, (∑ c, p i c * (y c - x i c)) ≤ 0 → U y ≤ U (x i) := by
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨u, m, hm, hu⟩ := garp_feasible hg
  refine ⟨envelope p x u m, envelope_continuous _ _ _ _, envelope_concave _ _ _ _, ?_⟩
  intro i y hy
  rw [envelope_at_observation p x u m hu]
  apply (envelope_le p x u m i y).trans
  dsimp [plane]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (hm i).le hy]

omit [Fintype I] in
/-- Afriat's full finite positive-price criterion on nonnegative bundles:
GARP iff a locally nonsatiated utility rationalizes every observed budget.
The sufficient direction constructs a continuous concave such utility. -/
theorem afriat_iff [Finite I] [Nonempty C] (p x : I → C → ℝ)
    (hp : ∀ i c, 0 < p i c) (hx : ∀ i c, 0 ≤ x i c) :
    GARP (expenditure p x) ↔ ∃ U : (C → ℝ) → ℝ,
      Nonsatiated {y | ∀ c, 0 ≤ y c} U ∧
      ∀ i y, (∀ c, 0 ≤ y c) → (∑ c, p i c * (y c - x i c)) ≤ 0 → U y ≤ U (x i) := by
  let : Fintype I := Fintype.ofFinite I
  constructor
  · intro hg
    obtain ⟨u,m,hm,hu⟩ := garp_feasible hg
    refine ⟨envelope p x u m, envelope_nonsatiated p x u m hp hm, ?_⟩
    intro i y _ hy
    rw [envelope_at_observation p x u m hu]
    apply (envelope_le p x u m i y).trans
    dsimp [plane]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (hm i).le hy]
  · rintro ⟨U,hns,hr⟩
    exact nonsatiated_rationalization_garp {y | ∀ c, 0 ≤ y c} p x hx U hns hr

end
end MindFormal.Afriat
