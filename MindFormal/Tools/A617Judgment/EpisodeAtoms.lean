import MindFormal.Tools.A617Judgment.EpisodeClock
set_option linter.style.header false

/-! The constructed clock has explicit atoms and finitely many atoms in
every bounded time window on one common full-measure set. -/
namespace MindFormal.A617Judgment.Episodes.Clock
noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
open LevyStochCalc.Poisson
open scoped NNReal ENNReal
variable {M : Type*} [MeasurableSpace M]

def point (ω : Space M) (n j : ℕ) : ℝ × M := (ω n).2 j

def Good (ω : Space M) : Prop := ∀ n j, (point ω n j).1 ∈ cell n

theorem cellLaw_ae (ρ : Measure M) [IsProbabilityMeasure ρ] (n : ℕ) :
    ∀ᵐ z ∂cellLaw ρ n, z.1 ∈ cell n := by
  rw [ae_iff]
  have he : {z : ℝ × M | z.1 ∉ cell n} = (cell n)ᶜ ×ˢ univ := by
    ext z
    simp
  rw [he]
  change ((volume.restrict (cell n)).prod ρ) ((cell n)ᶜ ×ˢ univ) = 0
  rw [Measure.prod_prod,Measure.restrict_apply
    (show MeasurableSet (cell n)ᶜ from measurableSet_Ico.compl),
    Set.compl_inter_self,measure_empty,zero_mul]

theorem good_ae (q : ℝ≥0) (ρ : Measure M) [IsProbabilityMeasure ρ] :
    ∀ᵐ ω ∂law q ρ, Good ω := by
  have hh (n j : ℕ) : ∀ᵐ ω ∂law q ρ, (point ω n j).1 ∈ cell n := by
    have hL := hasLaw_pieceMark (fun _ : ℕ ↦ q) (cellLaw ρ) n j
    exact (hL.ae_iff (by
      change Measurable (fun z : ℝ × M ↦ z.1 ∈ Ico (n : ℝ) (n+1))
      exact measurableSet_Ico.mem.comp measurable_fst)).mpr (cellLaw_ae ρ n)
  exact ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun j ↦ hh n j

def finitePart (ω : Space M) (K : ℕ) : Measure (ℝ × M) :=
  ∑ n ∈ range K, pieceMeasure (ω n)

instance finitePart_finite (ω : Space M) (K : ℕ) : IsFiniteMeasure (finitePart ω K) := by
  unfold finitePart pieceMeasure
  infer_instance

/-- A bounded time window receives no atoms from any cell starting after
its endpoint. The retained finitePart is an actual finite sum of Dirac masses. -/
theorem restrict_eq_finitePart (ω : Space M) (hω : Good ω) {H : ℝ} {K : ℕ}
    (hHK : H < K) :
    (superposition ω).restrict (Iic H ×ˢ Set.univ) =
      (finitePart ω K).restrict (Iic H ×ˢ Set.univ) := by
  have hz (n : ℕ) (hn : n ∉ range K) (B : Set (ℝ × M)) (hB : MeasurableSet B) :
      pieceMeasure (ω n) (B ∩ (Iic H ×ˢ Set.univ)) = 0 := by
    have hKn : K ≤ n := by simpa only [Finset.mem_range,not_lt] using hn
    have hHn : H < (n : ℝ) := hHK.trans_le (Nat.cast_le.mpr hKn)
    unfold pieceMeasure
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [Measure.dirac_apply' _ (hB.inter (measurableSet_Iic.prod MeasurableSet.univ))]
    have hnot : point ω n j ∉ B ∩ (Iic H ×ˢ Set.univ) := by
      intro hh
      exact (not_lt_of_ge hh.2.1) (hHn.trans_le (hω n j).1)
    exact ite_eq_right hnot
  ext B hB
  rw [Measure.restrict_apply hB,Measure.restrict_apply hB]
  unfold superposition finitePart
  rw [Measure.sum_apply _ (hB.inter (measurableSet_Iic.prod MeasurableSet.univ)),
    Measure.finsetSum_apply]
  exact tsum_eq_sum fun n hn ↦ hz n hn B hB

/-- Local finiteness follows on the same common event, for every finite
horizon. It is a property of the constructed count measure. -/
theorem finite_window (ω : Space M) (hω : Good ω) (H : ℝ) :
    IsFiniteMeasure ((superposition ω).restrict (Iic H ×ˢ Set.univ)) := by
  obtain ⟨K,hK⟩ := exists_nat_gt H
  rw [restrict_eq_finitePart ω hω hK]
  infer_instance

end
end MindFormal.A617Judgment.Episodes.Clock
