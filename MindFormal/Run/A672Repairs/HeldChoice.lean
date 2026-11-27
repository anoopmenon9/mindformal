import MindFormal.Run.GivenHistoryRecords.Windows

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A672Repairs
noncomputable section
open Set MeasureTheory GroupsWorld GivenHistoryRecords
open scoped NNReal

/-- Equal increasing support and affine calibration give the native first
winner, including the declared native index tie policy. No event, window
certificate or desired choice is supplied as a hypothesis. -/
theorem held_calibrated_choice
    {Ω A J Menu : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
    {N n : A → ℕ} {V Λ : A → Type*}
    [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (E : ObservedContinuation μ ℱ A N n V Λ J)
    (H : ℝ≥0) (a : A) (ω : Ω) (code : Menu → Fin (N a))
    (utility : Menu → ℝ) (support : ℝ → ℝ) {scale : ℝ} (hs : 0 < scale)
    (outputs : ∀ m,(E.member a).reads.outputs (code m)=true)
    (cover : ∀ j,(E.member a).reads.outputs j=true → ∃ m,code m=j)
    (releaseBefore : (E.release a ω false : ℝ) ≤ H)
    (hc : ContinuousOn support (Icc (E.release a ω false : ℝ) H))
    (hi : StrictMonoOn support (Icc (E.release a ω false : ℝ) H))
    (calibration : ∀ t ∈ Icc (E.release a ω false : ℝ) H,∀ m,
      score E H a ω t (code m)=support t+scale*utility m)
    (w : Menu) (maximal : ∀ m,utility m ≤ utility w)
    (priority : ∀ m,utility m=utility w → code w ≤ code m)
    (interior : support (E.release a ω false) < (E.member a).reads.actionBar-scale*utility w ∧
      (E.member a).reads.actionBar-scale*utility w < support H) :
    ∃ t ∈ Ioo (E.release a ω false : ℝ) H,
      (search E H a ω 0).event=some (t,code w) ∧
      (E.records H ω a false).val.val 0=(t,Sum.inl (code w)) ∧
      ∀ m,utility m ≤ utility w := by
  obtain ⟨τ,hτ,hcross⟩ := intermediate_value_Icc releaseBefore hc
    (show (E.member a).reads.actionBar-scale*utility w ∈
      Icc (support (E.release a ω false)) (support H) from ⟨interior.1.le,interior.2.le⟩)
  have hentry : (E.release a ω false : ℝ) < τ := by
    by_contra hn
    have he := le_antisymm (le_of_not_gt hn) hτ.1
    rw [he] at hcross
    linarith [interior.1]
  have hdeadline : τ < H := by
    by_contra hn
    have he := le_antisymm hτ.2 (le_of_not_gt hn)
    rw [he] at hcross
    linarith [interior.2]
  have tests : WindowTests E H a ω (fun _ : Fin 1 ↦ code w)
      (fun _ ↦ τ) (fun _ ↦ 0) (fun _ ↦ E.release a ω false) := by
    constructor
    · intro _; exact le_rfl
    · intro _; simpa only [add_zero] using hτ.2
    · intro _; exact outputs w
    · intro _ t ht hlt j hj
      obtain ⟨m,rfl⟩ := cover j hj
      have htτ : t < τ := by simpa only [sub_zero] using hlt
      have htH : t ∈ Icc (E.release a ω false : ℝ) H := ⟨ht,htτ.le.trans hτ.2⟩
      rw [calibration t htH]
      have hstrict := hi htH hτ htτ
      have hmax := mul_le_mul_of_nonneg_left (maximal m) hs.le
      linarith
    · intro _
      simpa only [add_zero,calibration τ hτ w] using
        (show (E.member a).reads.actionBar ≤ support τ+scale*utility w by linarith)
    · intro _ t ht j _ hj _
      have htτ : t=τ := by
        have h1 : t ≤ τ := by simpa only [add_zero] using ht.2
        have h2 : τ ≤ t := by simpa only [sub_zero] using ht.1
        exact le_antisymm h1 h2
      subst t
      obtain ⟨m,rfl⟩ := cover j hj
      rw [calibration τ hτ m,calibration τ hτ w]
      constructor
      · exact add_le_add_right (mul_le_mul_of_nonneg_left (maximal m) hs.le) _
      · intro he
        exact priority m (by nlinarith)
    · intro _; exact ⟨le_rfl,by simpa only [add_zero] using hτ.1⟩
    · intro q hq; omega
  obtain ⟨t,he,hr,ht⟩ := windows_of_tests E H a ω (fun _ : Fin 1 ↦ code w)
    (fun _ ↦ τ) (fun _ ↦ 0) (fun _ ↦ E.release a ω false) tests 0
  have htτ : t=τ := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ht (abs_nonneg _)))
  subst t
  exact ⟨τ,⟨hentry,hdeadline⟩,he,hr,maximal⟩

end
end MindFormal.A672Repairs
