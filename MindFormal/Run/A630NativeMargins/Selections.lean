import MindFormal.Run.A630NativeMargins.Margins

set_option linter.style.header false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal

/-- The awareness-and-attention minimum has the maximum of the two
coordinate errors. Thus focus qualification uses both physical reads. -/
theorem focus_min_error {x y rx ry ex ey α ι : ℝ}
    (hx : |x - rx| ≤ ex) (hy : |y - ry| ≤ ey) :
    |min (x - α) (y - ι) - min (rx - α) (ry - ι)| ≤ max ex ey := by
  obtain ⟨hxl, hxu⟩ := abs_le.mp hx
  obtain ⟨hyl, hyu⟩ := abs_le.mp hy
  apply abs_le.mpr
  constructor
  · have h := min_le_min
      (show rx - α - max ex ey ≤ x - α by linarith [le_max_left ex ey])
      (show ry - ι - max ex ey ≤ y - ι by linarith [le_max_right ex ey])
    rw [min_sub_sub_right] at h
    linarith
  · have h := min_le_min
      (show x - α ≤ rx - α + max ex ey by linarith [le_max_left ex ey])
      (show y - ι ≤ ry - ι + max ex ey by linarith [le_max_right ex ey])
    rw [min_add_add_right] at h
    linarith

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

/-- RP14, including later searches with a declared release window. The
release here is the actual maximum of entering eligibility and the native
refractory clock. All rivals are guarded on that whole window. The score
criterion is discharged because every rival is unqualified; ties at the
winner's threshold and a hit at the deadline are retained by native search.
For IV `reference` is the joint awareness/attention guard; for V it is the
masked output guard. No event, release equality or desired mark is assumed. -/
theorem native_first_label (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) (k : ℕ)
    (winner : Fin (N a)) {L U err : ℝ} (reference : ℝ → Fin (N a) → ℝ)
    (hLU : L ≤ U) (hH : U ≤ H)
    (release : r.nativeRelease H ω a c k ∈ Icc L U)
    (distance : ∀ t ∈ Icc L U, ∀ i,
      |r.nativeGuard H ω a c t i - reference t i| ≤ err)
    (qualifies : err < reference U winner)
    (rivals : ∀ t ∈ Icc L U, ∀ j, j ≠ winner → reference t j < -err) :
    ∃ t ∈ Icc (r.nativeRelease H ω a c k) U,
      (r.records H ω a c).val.val k = (t, Sum.inl winner) := by
  apply ObservedContinuation.RaceMargin.native_mark
  refine ⟨release.2, hH, ?_, ?_, ?_⟩
  · intro t ht hlt
    exact (not_lt_of_ge ht hlt).elim
  · have h := (abs_le.mp (distance U ⟨hLU, le_rfl⟩ winner)).1
    linarith
  · intro t ht j hj hq
    have ht' : t ∈ Icc L U := ⟨release.1.trans ht.1, ht.2⟩
    have he := (abs_le.mp (distance t ht' j)).2
    have hr := rivals t ht' j hj
    linarith

theorem native_first_label_probability [IsProbabilityMeasure μ]
    (H : ℝ≥0) (a : A) (c : Bool) (k : ℕ) (winner : Fin (N a))
    {L U err failure : ℝ} (reference : Ω → ℝ → Fin (N a) → ℝ)
    (hLU : L ≤ U) (hH : U ≤ H) (good : Set Ω)
    (mass : 1 - failure ≤ μ.real good)
    (release : ∀ ω ∈ good, r.nativeRelease H ω a c k ∈ Icc L U)
    (distance : ∀ ω ∈ good, ∀ t ∈ Icc L U, ∀ i,
      |r.nativeGuard H ω a c t i - reference ω t i| ≤ err)
    (qualifies : ∀ ω ∈ good, err < reference ω U winner)
    (rivals : ∀ ω ∈ good, ∀ t ∈ Icc L U, ∀ j,
      j ≠ winner → reference ω t j < -err) :
    1 - failure ≤ μ.real {ω | ∃ t ∈ Icc (r.nativeRelease H ω a c k) U,
      (r.records H ω a c).val.val k = (t, Sum.inl winner)} := by
  apply mass.trans
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  exact native_first_label r H ω a c k winner (reference ω) hLU hH
    (release ω hω) (distance ω hω) (qualifies ω hω) (rivals ω hω)

end
end MindFormal.A630NativeMargins
