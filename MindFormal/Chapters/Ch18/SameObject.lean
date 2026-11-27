import MindFormal.Chapters.Ch18.NativeRegions
import MindFormal.Chapters.Ch12.Writers
import MindFormal.Run.CompletedNativeResponse
import MindFormal.Chapters.Ch17.NativeSettledBalance
set_option linter.style.header false

namespace MindFormal.FourReads
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- UO1.2: every positive target pays g plus its activity target out
of the same full pool, and their total share is strictly below one. -/
theorem positive_share_budget {C : Type*} [Fintype C] (z : C → ℝ) (S : Finset C)
    {σ g : ℝ} (hσ : 0 < σ) (hz : ∀ i, 0 ≤ z i)
    (active : ∀ i ∈ S, 0 < normalizedTarget σ g z i) :
    (∑ i ∈ S, (g + normalizedTarget σ g z i)) = (∑ i ∈ S, z i) / pool σ z ∧
      (∑ i ∈ S, (g + normalizedTarget σ g z i)) < 1 := by
  have he : (∑ i ∈ S, (g + normalizedTarget σ g z i)) =
      (∑ i ∈ S, z i) / pool σ z := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have hp : 0 < z i / pool σ z - g := by
      simpa only [normalizedTarget, lt_max_iff, lt_self_iff_false, or_false] using active i hi
    rw [normalizedTarget, max_eq_left hp.le]
    ring
  refine ⟨he,?_⟩
  have hs := positive_target_sum z S hσ hz active
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

/-- UO1.2 on the actual complete support history of every admitted
mind, at any time. The chosen finite set consists of currently positive
targets; nothing freezes support, native returns, or the denominator. -/
theorem positive_share_budget_own {Ω : Type*} [MeasurableSpace Ω]
    {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (S : Finset (Fin N))
    (active : ∀ i ∈ S, 0 < (E.supportHistory ω).target i t) :
    (∑ i ∈ S, (E.mind.activity.g + (E.supportHistory ω).target i t)) =
        (∑ i ∈ S, (E.supportHistory ω).J t i) /
          pool E.mind.activity.σ ((E.supportHistory ω).J t) ∧
      (∑ i ∈ S, (E.mind.activity.g + (E.supportHistory ω).target i t)) < 1 :=
  positive_share_budget _ S E.mind.activity.σ_pos
    (fun _ ↦ E.mind.transform.nonneg _) active

/-- UO1.2's fixed-argument direction: more own support strictly raises
an already positive target. The other load includes the positive floor. -/
theorem own_support_strict {z z' other g : ℝ} (hz : 0 ≤ z) (hother : 0 < other)
    (increase : z < z') (active : g < z / (z + other)) :
    max (z / (z + other) - g) 0 < max (z' / (z' + other) - g) 0 := by
  have hs : z / (z + other) < z' / (z' + other) := by
    rw [div_lt_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  rw [max_eq_left (sub_nonneg.mpr active.le),
    max_eq_left (sub_nonneg.mpr (active.trans hs).le)]
  linarith

/-- The same fixed-argument change weakly suppresses every competitor,
including those whose target clips to zero. -/
theorem other_support_antitone {z P P' g : ℝ} (hz : 0 ≤ z) (hP : 0 < P)
    (increase : P ≤ P') :
    max (z / P' - g) 0 ≤ max (z / P - g) 0 := by
  exact max_le_max (sub_le_sub_right (div_le_div_of_nonneg_left hz hP increase) g) le_rfl

/-- Increasing the floor is the preceding complete-pool comparison;
at a positive target and a strict floor increase its sign is strict. -/
theorem floor_support_strict {z P P' g : ℝ} (hz : 0 < z) (hP : 0 < P)
    (increase : P < P') (active : g < z / P') :
    max (z / P' - g) 0 < max (z / P - g) 0 := by
  have hs := div_lt_div_of_pos_left hz hP increase
  rw [max_eq_left (sub_nonneg.mpr active.le),
    max_eq_left (sub_nonneg.mpr (active.trans hs).le)]
  linarith

variable {N n : ℕ} {T Λ : Type*} [Fintype Λ]

omit [Fintype Λ] in
/-- UO1.4's noise-free constant-state comparison: an active row
balances exactly at the displayed coupled row, with the full presence load.
Positive activity, nonnegative presence load and 0 < β < 1 are its holds. -/
theorem balanced_active_row (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (hβ : 0 < d.β) (hβ1 : d.β < 1)
    (hx : 0 < mindActivity s i) (hS : 0 ≤ presenceLoad d s) :
    (∀ j, structuralBracket d u q s i j = 0) ↔
      ∀ j, mindRelation s i j = ((1 - d.β) * d.drive (u i) (q i) (mindValue s i) +
        d.β * mindActivity s i) / (d.β * mindActivity s i + (1 - d.β) * presenceLoad d s) *
          d.presence (mindTrace s j) :=
  active_row_balance d u q s i hβ hβ1 hx hS

omit [Fintype Λ] in
/-- UO1.4's zero-activity case: all presences vanish or the incoming
row predicts its drive exactly. There is no division by the zero activity. -/
theorem balanced_inactive_row (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (hβ : d.β < 1)
    (hx : mindActivity s i = 0) :
    (∀ j, structuralBracket d u q s i j = 0) ↔
      (∀ j, d.presence (mindTrace s j) = 0) ∨
        ∑ l, mindRelation s i l * mindActivity s l = d.drive (u i) (q i) (mindValue s i) :=
  inactive_row_balance d u q s i hβ hx

/-- UO1.4's value line: at zero presence velocity, a present content
has zero value drift exactly when its aggregate forecast is τ times delivery,
provided the response's only zero is zero. Every element rate is nonzero. -/
theorem balanced_forecast (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (a : T) (i : Fin N)
    (hrate : ∀ j, assembledPresenceRate d s j = 0) (hτ : d.τ a ≠ 0)
    (hp : 0 < d.presence (mindTrace s i)) (hη : ∀ b, d.η b ≠ 0)
    (hz : ∀ z, d.response z = 0 ↔ z = 0) :
    (∀ b, assembledDrift d u q s (.inr (.inr (.inl (i,b,a)))) = 0) ↔
      ∀ b, (∑ j, d.presence (mindTrace s j) * mindValue s j b a) = d.τ a * d.reward u b := by
  have hf := (settled_value_condition d u s a hrate hτ i hp).2.2
    (fun z ↦ (hz z).mp) (fun z ↦ (hz z).mpr)
  apply Iff.trans ?_ hf
  apply forall_congr' fun b ↦ ?_
  rw [valueDrift_eq, mul_right_comm, mul_eq_zero_iff_right (hη b)]

end
end MindFormal.FourReads
