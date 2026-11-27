import MindFormal.Example.A617Choice.Native

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.DescriptionFamily
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The printed drive is continuous, strictly increasing and unbounded in
received input. This constructs the calibration without reading any noise. -/
theorem received_calibration {e z q r : ℝ} (he : 0 ≤ e) (hz : 0 < z)
    (hq : q ∈ ({0, 1} : Set ℝ)) (hr : 0 ≤ r) (v : Values)
    (hbase : e * q + e * r < z) :
    ∃ u ∈ Icc (0 : ℝ) z, drive e u q v + e * r = z := by
  have hc : ContinuousOn (fun u : ℝ ↦ drive e u q v + e * r) (Icc 0 z) := by
    have hdiv : ContinuousOn (fun u : ℝ ↦ Saturation.ratio u) (Icc 0 z) := by
      apply continuousOn_id.div (continuousOn_const.add continuousOn_id)
      intro u hu
      have hh := hu.1
      dsimp
      linarith
    exact ((continuousOn_id.add continuousOn_const).add
      ((continuousOn_const.mul hdiv).mul continuousOn_const)).add continuousOn_const
  apply intermediate_value_Icc hz.le hc
  constructor
  · simpa only [drive_zero_input] using hbase.le
  · have h := (drive_bounds he hz.le hq v).1
    linarith [mul_nonneg he hr]

/-- One strictly positive epsilon works for all prescribed complete
supports, despite all entering traces and every binary focus mode. -/
theorem finite_received_calibration {N : ℕ} (z r : Fin N → ℝ)
    (hz : ∀ i, 0 < z i) (hr : 0 ≤ r) (v : Fin N → Values)
    (q : Fin N → ℝ) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    {limit : ℝ} (hlimit : 0 < limit) :
    ∃ e : ℝ, 0 < e ∧ e < limit ∧ ∃ u : Fin N → ℝ, (∀ i, 0 < u i) ∧
      ∀ i, drive e (u i) (q i) (v i) + e * r i = z i := by
  let S := ∑ i, (1 + r i) / z i
  have hr' (i) : 0 ≤ r i := hr i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦
    div_nonneg (by linarith [hr' i]) (hz i).le
  let e := 1 / (1 + S + 1 / limit)
  have he : 0 < e := by dsimp [e]; positivity
  have hInv : 0 < 1 / limit := by positivity
  have helimit : e < limit := by
    dsimp [e]
    apply (div_lt_iff₀ (by positivity : 0 < 1 + S + 1 / limit)).2
    have hi : limit * (1 / limit) = 1 := by field_simp
    nlinarith [mul_nonneg hlimit.le hS]
  have hsmall (i) : e * (1 + r i) < z i := by
    have hi : (1 + r i) / z i ≤ S := Finset.single_le_sum (f := fun j ↦ (1 + r j) / z j)
      (fun j _ ↦ div_nonneg (by linarith [hr' j]) (hz j).le) (Finset.mem_univ i)
    have hh : e * (1 + r i) / z i < 1 := by
      calc
        e * (1 + r i) / z i = ((1 + r i) / z i) / (1 + S + 1 / limit) := by dsimp [e]; ring
        _ < 1 := (div_lt_one (by linarith)).2 (by linarith)
    exact (div_lt_one (hz i)).mp hh
  have hb (i) : e * q i + e * r i < z i := by
    have hqi : q i ≤ 1 := by rcases hq i with h | h <;> simp_all
    nlinarith [mul_le_mul_of_nonneg_left hqi he.le, hsmall i]
  choose u hu heq using fun i ↦ received_calibration he.le (hz i) (hq i) (hr' i) (v i) (hb i)
  refine ⟨e, he, helimit, u, ?_, heq⟩
  intro i
  by_contra hn
  have hi : u i = 0 := le_antisymm (le_of_not_gt hn) (hu i).1
  have h := heq i
  rw [hi, drive_zero_input] at h
  linarith [hb i]

def catalogueSupports {I : Type*} (P g χ : ℝ) (j : I → ℝ) : I ⊕ Fin 3 → ℝ
  | .inl i => P * (g + χ * j i)
  | .inr _ => 1 / 3

/-- Simultaneous feasibility, including zero desired reads, with three
strictly positive outside supports and a fixed positive pool floor. -/
theorem finite_catalogue {I : Type*} [Fintype I] {σ g χ : ℝ}
    (hσ : 0 < σ) (hg : 0 < g) (hχ : 0 < χ) (j : I → ℝ)
    (hj : ∀ i, 0 ≤ j i) (hf : (∑ i, (g + χ * j i)) < 1) :
    ∃ P : ℝ, 0 < P ∧ ∃ z : I ⊕ Fin 3 → ℝ,
      (∀ c, 0 < z c) ∧ pool σ z = P ∧
      ∀ i, normalizedTarget σ g z (.inl i) / χ = j i := by
  let S := ∑ i, (g + χ * j i)
  let P := (σ + 1) / (1 - S)
  have hd : 0 < 1 - S := by dsimp [S]; linarith
  have hp : 0 < P := by dsimp [P]; positivity
  refine ⟨P, hp, catalogueSupports P g χ j, ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact mul_pos hp (add_pos_of_pos_of_nonneg hg (mul_nonneg hχ.le (hj i)))
    · norm_num [catalogueSupports]
  · simp only [pool, Fintype.sum_sum_type, catalogueSupports, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change σ + (P * S + 3 * (1 / 3 : ℝ)) = P
    dsimp [P]
    field_simp [hd.ne']
    ring
  · intro i
    have hpool : pool σ (catalogueSupports P g χ j) = P := by
      simp only [pool, Fintype.sum_sum_type, catalogueSupports, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change σ + (P * S + 3 * (1 / 3 : ℝ)) = P
      dsimp [P]
      field_simp [hd.ne']
      ring
    simp only [normalizedTarget, hpool, catalogueSupports, mul_div_cancel_left₀ _ hp.ne',
      add_sub_cancel_left]
    rw [max_eq_left (mul_nonneg hχ.le (hj i)), mul_div_cancel_left₀ _ hχ.ne']

end
end MindFormal.A617Choice.DescriptionFamily
