import MindFormal.Example.A695LearningValue.LearningMixedBlank

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried A595Carried.Omission
open scoped NNReal

variable {N : ℕ} (P : Parameters) (D : Display N) (s : Sources N → ℝ)
  (hs : ∀ j, 0 < s j) {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Sources N)) (hB : CompletedEquationGround B) (H : ℝ≥0) (z : Ω)

local notation "G" => (StateExperiment.supportHistory (mixedExperiment P D s hs B hB H) z)

variable {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1 / 2)
  (hnoise : ∀ t ∈ Icc (0 : ℝ) H, ∀ i : Fin N,
    |((mixedExperiment P D s hs B hB H).supportHistory z).driver t.toNNReal
      (.inr (.inl i))| ≤ b)
  (hg : (mixedExperiment P D s hs B hB H).own.data.toPhysicalNoiseData.Good z)

include hb0 hb hnoise hg

/-- A presentation-mass bound improves the closed preliminary enclosure
to a bound proportional to the learning gain. The error bill keeps the
total horizon, so it also applies to a growing common finite blank. -/
theorem mixed_gain_scale_cap {K w A δ : ℝ} (hK : 0 ≤ K)
    (hsmall : (4 * (N : ℝ) + 2) * K ≤ 2)
    (hmargin : 8 * P.m * (H : ℝ) + w < K)
    (hwn : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j : Fin N,
      |(G).driver t.toNNReal (.inl (i,j))| ≤ w)
    (hcoef : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j, coefficient P D i j t ≤ A)
    (herr : P.m*(3*(2*N^2*K+P.m^2+2*b)+(4*N+2)*K)*(H : ℝ)+w ≤ P.m*δ) :
    ∀ t ∈ Icc (0 : ℝ) H, ∀ i j,
      |mindRelation ((G).state t) i j| ≤ P.m*(A+δ) := by
  have hm := P.m_pos.le
  have hcap := mixed_relation_cap P D s hs B hB H z hb hnoise hg hK hsmall hmargin hwn
  intro t ht i j
  have he := mixed_relation_error P D s hs B hB H z hb0 hb hnoise hg ht hK
    (fun u hu a c ↦ (hcap u ⟨hu.1,hu.2.trans ht.2⟩ a c).le) i j (hwn t ht i j)
  have htime := mul_le_mul_of_nonneg_left ht.2 (by positivity :
    0 ≤ P.m*(3*(2*N^2*K+P.m^2+2*b)+(4*N+2)*K))
  have heδ : |mindRelation ((G).state t) i j-P.m*coefficient P D i j t| ≤ P.m*δ := by
    exact he.trans ((add_le_add htime le_rfl).trans herr)
  have hc : |P.m*coefficient P D i j t| ≤ P.m*A := by
    rw [abs_mul,abs_of_pos P.m_pos,abs_of_nonneg (coefficient_nonnegative P D ht.1 i j)]
    exact mul_le_mul_of_nonneg_left (hcoef t ht i j) P.m_pos.le
  have habs : |mindRelation ((G).state t) i j| ≤
      |mindRelation ((G).state t) i j-P.m*coefficient P D i j t|+
        |P.m*coefficient P D i j t| := by
    simpa only [sub_add_cancel] using abs_add_le
      (mindRelation ((G).state t) i j-P.m*coefficient P D i j t)
      (P.m*coefficient P D i j t)
  have hh := habs.trans (add_le_add heδ hc)
  nlinarith

/-- The gain-scale cap needs only a deterministic input-mass budget;
the filtered leading coefficients are derived inside the proof. -/
theorem mixed_input_mass_cap {K w A δ : ℝ} (hK : 0 ≤ K)
    (hsmall : (4 * (N : ℝ) + 2) * K ≤ 2)
    (hmargin : 8 * P.m * (H : ℝ) + w < K)
    (hwn : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j : Fin N,
      |(G).driver t.toNNReal (.inl (i,j))| ≤ w)
    (hmass : ∀ j, (∫ u in (0 : ℝ)..(H : ℝ), D.input u j) ≤ A)
    (herr : P.m*(3*(2*N^2*K+P.m^2+2*b)+(4*N+2)*K)*(H : ℝ)+w ≤ P.m*δ) :
    ∀ t ∈ Icc (0 : ℝ) H, ∀ i j,
      |mindRelation ((G).state t) i j| ≤ P.m*(A+δ) :=
  mixed_gain_scale_cap P D s hs B hB H z hb0 hb hnoise hg hK hsmall hmargin hwn
    (fun _t ht i j ↦ (coefficient_prefix_input_mass P D ht i j).trans (hmass j)) herr

end
end MindFormal.A695LearningValue.LearningLeading
