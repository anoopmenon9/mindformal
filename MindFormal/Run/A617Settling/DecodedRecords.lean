import MindFormal.Run.A617Settling.TimedPulse
set_option linter.style.header false

/-! Chronological records decoded from the compact native time codes. -/
namespace MindFormal.A617Settling
noncomputable section
open Set Filter Topology MeasureTheory

def decodedRecords {K : Type*} (H : ℝ) (p : K → ℝ) (hp : ∀ c, 0 < p c)
    {L : ℕ} (e : K → Fin L → ℝ) (he : ∀ c, ValidTimes H (p c) (e c)) :
    FiniteClocks.Histories K (fun _ ↦ 1) :=
  fun c ↦ ⟨timedHistory H (e c),timedHistory_chronological (hp c) (e c) (he c)⟩

theorem time_codes_ae_avoid {K : Type*} [Countable K] {L : ℕ}
    (z : K → Fin L → ℝ) (p : K → ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ), ∀ c k, z c k ≠ t ∧ z c k+p c ≠ t := by
  apply ae_all_iff.mpr
  intro c
  apply ae_all_iff.mpr
  intro k
  filter_upwards [volume.ae_ne (z c k),volume.ae_ne (z c k+p c)] with t ht hp
  exact ⟨ht.symm,hp.symm⟩

end
end MindFormal.A617Settling
