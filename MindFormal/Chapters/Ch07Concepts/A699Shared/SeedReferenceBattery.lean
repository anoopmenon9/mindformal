import MindFormal.Chapters.Ch07Concepts.A699Shared.SeedTargetCenters
import MindFormal.Example.A699Shared.FiniteSeedDose
import MindFormal.Example.A699Shared.SeedReadMargins
import MindFormal.Example.A699Shared.PricedSeedReads
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.SeedComparisons
noncomputable section
open Set AstraCarried ConceptPreparation
open scoped NNReal

def seedMargins {N : ℕ} (P : Parameters) (program : Bool → BlockProgram N)
    (spec : Bool → ReadSpec N) (H : ℝ≥0) (η : ℝ) : Prop :=
  ∀ b (r : Fin N → ℝ) (hr : ∀ i, r i ∈ Icc 0 1),
    (spec b).margin H (1/50) η (AstraCarried.referencePath
      (Calendar.constant 0 (fun _ ↦ le_rfl)) P
      ⟨seedState (blockBank (P.withGain 1 (by norm_num))
        (program b).level (program b).duration 0 (program b).length) (program b).lastActivity r,
        seedState_physical _ _ _ (fun i ↦ ((program b).lastActivity_bounds i).1)
          (fun i ↦ (hr i).1)⟩ H)

theorem help_reference_battery (P : Parameters) :
    ∃ (D : ℝ) (hD : D ∈ Ioo (0 : ℝ) (1/1000)), ∃ (η : ℝ) (hη : 0 < η),
    ∃ H : ℝ≥0, 0 < H ∧
      seedMargins P (fun b ↦ helpSeedProgram b D ⟨hD.1.le,hD.2.le⟩ η hη.le)
        (fun b ↦ binarySeedRead b b 1 0) H (D/2) := by
  obtain ⟨ρ,hρ,H,hH,hwin⟩ := finite_seed_target_window P (fun _ : Bool ↦ helpBank)
    (fun _ ↦ 0) (fun _ _ ↦ le_rfl) (fun b ↦ helpStart b 0) helpLo helpHi
    (fun b i ↦ (help_target_centers b i).1) (fun b i ↦ (help_target_centers b i).2)
  obtain ⟨D,hD,hDs,hDρ,hgap⟩ := choose_seed_deficit P hρ H hH
  let hd : D ∈ Icc (0 : ℝ) (1/1000) := ⟨hD.le,hDs.le⟩
  obtain ⟨η,hη,hbank⟩ := finite_seed_dose (P.withGain 1 (by norm_num))
    (fun _ : Bool ↦ helpBank) (fun b ↦ helpStart b D)
    (fun b i ↦ (helpStart_bounds b hd i).1) (fun b ↦ helpStart_nonempty b D) hρ
  refine ⟨D,⟨hD,hDs⟩,η,hη,H,hH,?_⟩
  intro b r hr
  let W := AstraCarried.heldBank (P.withGain 1 (by norm_num)) (helpStart b D) helpBank η
  have hw : blockBank (P.withGain 1 (by norm_num))
      (helpSeedProgram b D hd η hη.le).level (helpSeedProgram b D hd η hη.le).duration 0
      (helpSeedProgram b D hd η hη.le).length = W := by
    rw [helpSeedProgram,appendSeed_bank,help_program_bank]
  have ha : (helpSeedProgram b D hd η hη.le).lastActivity = helpStart b D :=
    appendSeed_lastActivity _ _ _ _ _ _ _ hη
  have henv := hwin b W (helpStart b D) (fun i ↦ (helpStart_bounds b hd i).1)
    (fun i ↦ (helpStart_bounds b hd i).2.trans (by norm_num)) (hbank b)
    ((helpStart_close b hD.le).trans_lt hDρ) r (fun i ↦ (hr i).1)
  have hm := binary_seed_read_margin P W (helpStart b D) r
    (fun i ↦ (helpStart_bounds b hd i).1) (fun i ↦ (hr i).1) H b b 1 0
    hD hDs hgap (by cases b <;> simp [helpStart])
    (by intro hb; subst b; norm_num [helpStart]) (by
      intro t ht
      have h1 := henv t ht 1
      have h0 := henv t ht 0
      cases b
      · simp only [helpLo, Bool.false_eq_true, ↓reduceIte, Fin.isValue, Pi.neg_apply,
          Pi.one_apply, helpHi, one_div, Matrix.cons_val_one, Matrix.cons_val_zero,
          mem_Ioo, IsEmpty.forall_iff, forall_const, and_true, true_and, ge_iff_le] at h1 h0 ⊢
        exact h1.2.le
      · simp only [helpLo, ↓reduceIte, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_zero, helpHi, Pi.ofNat_apply, mem_Ioo, forall_const,
          Bool.true_eq_false, one_div, IsEmpty.forall_iff, true_and] at h1 h0 ⊢
        exact ⟨h1.1.le,h0.1.le⟩)
  simpa only [seedMargins,hw,ha] using hm

theorem harm_reference_battery (P : Parameters) :
    ∃ (D : ℝ) (hD : D ∈ Ioo (0 : ℝ) (1/1000)), ∃ (η : ℝ) (hη : 0 < η),
    ∃ H : ℝ≥0, 0 < H ∧
      seedMargins P (fun b ↦ harmSeedProgram b D ⟨hD.1.le,hD.2.le⟩ η hη.le)
        (fun b ↦ binarySeedRead (!b) b 2 0) H (D/2) := by
  obtain ⟨ρ,hρ,H,hH,hwin⟩ := finite_seed_target_window P (fun _ : Bool ↦ harmfulBank)
    (fun _ ↦ 0) (fun _ _ ↦ le_rfl) (fun b ↦ harmStart b 0) harmLo harmHi
    (fun b i ↦ (harm_target_centers b i).1) (fun b i ↦ (harm_target_centers b i).2)
  obtain ⟨D,hD,hDs,hDρ,hgap⟩ := choose_seed_deficit P hρ H hH
  let hd : D ∈ Icc (0 : ℝ) (1/1000) := ⟨hD.le,hDs.le⟩
  obtain ⟨η,hη,hbank⟩ := finite_seed_dose (P.withGain 1 (by norm_num))
    (fun _ : Bool ↦ harmfulBank) (fun b ↦ harmStart b D)
    (fun b i ↦ (harmStart_bounds b hd i).1) (fun b ↦ harmStart_nonempty b D) hρ
  refine ⟨D,⟨hD,hDs⟩,η,hη,H,hH,?_⟩
  intro b r hr
  let W := AstraCarried.heldBank (P.withGain 1 (by norm_num)) (harmStart b D) harmfulBank η
  have hw : blockBank (P.withGain 1 (by norm_num))
      (harmSeedProgram b D hd η hη.le).level (harmSeedProgram b D hd η hη.le).duration 0
      (harmSeedProgram b D hd η hη.le).length = W := by
    rw [harmSeedProgram,appendSeed_bank,harm_program_bank]
  have ha : (harmSeedProgram b D hd η hη.le).lastActivity = harmStart b D :=
    appendSeed_lastActivity _ _ _ _ _ _ _ hη
  have henv := hwin b W (harmStart b D) (fun i ↦ (harmStart_bounds b hd i).1)
    (fun i ↦ (harmStart_bounds b hd i).2.trans (by norm_num)) (hbank b)
    ((harmStart_close b hD.le).trans_lt hDρ) r (fun i ↦ (hr i).1)
  have hm := binary_seed_read_margin P W (harmStart b D) r
    (fun i ↦ (harmStart_bounds b hd i).1) (fun i ↦ (hr i).1) H (!b) b 2 0
    hD hDs hgap (by cases b <;> simp [harmStart])
    (by intro hb; subst b; norm_num [harmStart]) (by
      intro t ht
      have h2 := henv t ht 2
      have h0 := henv t ht 0
      cases b
      · simp only [harmLo, Bool.false_eq_true, ↓reduceIte, Fin.isValue, Matrix.cons_val,
          harmHi, Pi.ofNat_apply, mem_Ioo, Matrix.cons_val_zero, Bool.not_false,
          forall_const, Bool.true_eq_false, one_div, IsEmpty.forall_iff, and_self,
          and_true, ge_iff_le] at h2 h0 ⊢
        exact h2.1.le
      · simp only [harmLo, ↓reduceIte, Fin.isValue, Matrix.cons_val, harmHi, one_div,
          mem_Ioo, Matrix.cons_val_zero, Bool.not_true, Bool.false_eq_true,
          IsEmpty.forall_iff, forall_const, true_and] at h2 h0 ⊢
        exact ⟨h2.2.le,h0.1.le⟩)
  simpa only [seedMargins,hw,ha] using hm

end
end MindFormal.A699Shared.SeedComparisons
