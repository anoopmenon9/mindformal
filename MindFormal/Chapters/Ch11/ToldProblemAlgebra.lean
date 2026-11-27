import MindFormal.Chapters.Ch10.CompletedResponse
import MindFormal.Chapters.Ch11.Identities
set_option linter.style.header false

/-! PI11.4 and PI11.6, and the reference-time and framing arithmetic.
These are pointwise balances or expressly held comparisons. -/
namespace MindFormal.Page
noncomputable section
open Set MeasureTheory
open scoped BigOperators

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

theorem problem_balance {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) :
    assembledDrift I.drift u q s = 0 ↔
      (∀ i, mindActivity s i = normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift u q s) i) ∧
      (∀ i l, mindTrace s i l = mindActivity s i) ∧
      (∀ i, if 0 < mindActivity s i then
        ∀ j, mindRelation s i j =
          ((1 - I.β) * I.drive (u i) (q i) (mindValue s i) + I.β * mindActivity s i) /
          (I.β * mindActivity s i + (1 - I.β) * presenceLoad I.drift s) *
            I.presence (mindTrace s j)
        else (∀ j, I.presence (mindTrace s j) = 0) ∨
          ∑ j, mindRelation s i j * mindActivity s j = I.drive (u i) (q i) (mindValue s i)) ∧
      (∀ i b a, I.presence (mindTrace s i) * I.response (fun b' ↦ I.drift.reward u b' -
        ∑ j, I.presence (mindTrace s j) / I.τ a * mindValue s j b' a) b = 0) := by
  have hL : 0 ≤ presenceLoad I.drift s := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (A.presence_nonnegative _ (hs.2 j)) (hs.1 j)
  have hrow (i : Fin N) : (∀ j, structuralBracket I.drift u q s i j = 0) ↔
      (if 0 < mindActivity s i then
        ∀ j, mindRelation s i j =
          ((1 - I.β) * I.drive (u i) (q i) (mindValue s i) + I.β * mindActivity s i) /
          (I.β * mindActivity s i + (1 - I.β) * presenceLoad I.drift s) *
            I.presence (mindTrace s j)
        else (∀ j, I.presence (mindTrace s j) = 0) ∨
          ∑ j, mindRelation s i j * mindActivity s j = I.drive (u i) (q i) (mindValue s i)) := by
    split_ifs with hx
    · exact active_row_balance I.drift u q s i A.binding_positive A.binding_lt_one hx hL
    · exact inactive_row_balance I.drift u q s i A.binding_lt_one
        (le_antisymm (le_of_not_gt hx) (hs.1 i))
  rw [drift_zero_iff A]
  constructor
  · rintro ⟨hx, hr, hW, hv⟩
    exact ⟨hx, hr, fun i ↦ (hrow i).mp (hW i), hv⟩
  · rintro ⟨hx, hr, hW, hv⟩
    exact ⟨hx, hr, fun i ↦ (hrow i).mpr (hW i), hv⟩

theorem three_report_cutoff {σ Z F N R χ θ : ℝ} (hθ : θ < 1)
    (hP : 0 < σ + (Z + χ) + F + N + R) :
    (F < Z + χ ∧ N < Z + χ ∧ θ < (Z + χ) / (σ + (Z + χ) + F + N + R)) ↔
      max (max F N) (θ * (σ + F + N + R) / (1 - θ)) - χ < Z := by
  have h := Logic.belief_cutoff (N := max F N) (R := F + N + R - max F N)
    (σ := σ) (Z := Z) (χ := χ) (Q := 0) hθ (by linarith)
  have hp : σ + Z + χ + max F N + (F + N + R - max F N) + 0 =
      σ + (Z + χ) + F + N + R := by ring
  have hb : σ + max F N + (F + N + R - max F N) + 0 = σ + F + N + R := by ring
  rw [hp, hb] at h
  rw [max_lt_iff] at h
  have he : max (max F N - χ) (θ * (σ + F + N + R) / (1 - θ) - χ) =
      max (max F N) (θ * (σ + F + N + R) / (1 - θ)) - χ := by
    exact max_sub_sub_right (max F N) (θ * (σ + F + N + R) / (1 - θ)) χ
  rw [he] at h
  simpa only [and_assoc] using h

/-- PI11.6: complete responses in the held three-output comparison. The
two empirical charges both stay in the pool, even though only their maximum
enters the rival test. Completion is the corner's stated domain condition. -/
theorem held_premise_fraction {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → ℝ) {ν g bar o σ F N R χ l u H : ℝ}
    (x : Ω → Fin 3 → ℝ → ℝ) (score : Ω → ℝ → Fin 3 → ℝ)
    (h_target : ∀ᵐ ω ∂μ, ∀ j, ReferenceEquation ν
      (max ((![F, N, Z ω + χ] j) / (σ + (Z ω + χ) + F + N + R) - g) 0) (x ω j))
    (h_start : ∀ᵐ ω ∂μ, ∀ j, x ω j 0 = 0)
    (h_read_offset : ∀ᵐ ω ∂μ, ∀ t j, score ω t j = x ω j t + o)
    (hν : 0 < ν) (hb : 0 < bar - o) (hθ : g + (bar - o) < 1)
    (hP : ∀ᵐ ω ∂μ, 0 < σ + (Z ω + χ) + F + N + R)
    (hlu : l < u) (uniform : pdf.IsUniform Z (Icc l u) μ)
    (S : ∀ ω, NativeSearch (fun t j ↦ score ω t j - bar) (score ω) 0 H)
    (completion : ∀ᵐ ω ∂μ, ∃ t i, (S ω).event = some (t, i)) :
    μ.real {ω | ∃ t, (S ω).event = some (t, 2)} =
      Logic.acceptedFraction l u
        (max (max F N) ((g + (bar - o)) * (σ + F + N + R) /
          (1 - (g + (bar - o)))) - χ) := by
  have he : ∀ᵐ ω ∂μ, (∃ t, (S ω).event = some (t, 2)) ↔
      max (max F N) ((g + (bar - o)) * (σ + F + N + R) /
        (1 - (g + (bar - o)))) - χ < Z ω := by
    filter_upwards [h_target, h_start, h_read_offset, hP, completion] with
      ω htarget hstart hoff hPω ⟨t, i, hi⟩
    have hc := Logic.held_completed_winner ![F, N, Z ω + χ] (x ω) (score ω)
      htarget hstart hoff hν hb hPω (2 : Fin 3)
      (by intro j hj; fin_cases j <;> simp_all) (S ω) hi
    have hj : (∀ j : Fin 3, j ≠ 2 → ![F, N, Z ω + χ] j < Z ω + χ) ↔
        F < Z ω + χ ∧ N < Z ω + χ := by
      simp [Fin.forall_fin_succ]
    have ht : (bar - o < max ((Z ω + χ) / (σ + (Z ω + χ) + F + N + R) - g) 0) ↔
        g + (bar - o) < (Z ω + χ) / (σ + (Z ω + χ) + F + N + R) := by
      rw [lt_max_iff]
      constructor
      · rintro (h | h) <;> linarith
      · intro h; exact Or.inl (by linarith)
    change i = 2 ↔
      (∀ j : Fin 3, j ≠ 2 → ![F, N, Z ω + χ] j < Z ω + χ) ∧
      bar - o < max ((Z ω + χ) / (σ + (Z ω + χ) + F + N + R) - g) 0 at hc
    rw [hj, ht] at hc
    have hcut := three_report_cutoff (Z := Z ω) (χ := χ) hθ hPω
    constructor
    · rintro ⟨s, hs⟩
      have hsame := congrArg Prod.snd (Option.some.inj (hi.symm.trans hs))
      exact hcut.mp (by simpa only [and_assoc] using hc.mp hsame)
    · intro hk
      have hi2 := hc.mpr (by simpa only [and_assoc] using hcut.mpr hk)
      exact ⟨t, hi2 ▸ hi⟩
  have hsets : {ω | ∃ t, (S ω).event = some (t, 2)} =ᵐ[μ]
      {ω | max (max F N) ((g + (bar - o)) * (σ + F + N + R) /
        (1 - (g + (bar - o)))) - χ < Z ω} := he.mono fun _ h ↦ propext h
  exact (measureReal_congr hsets).trans (Logic.uniform_acceptance μ Z hlu uniform _)

/-- PI11's table is an analytic comparison, without a native instance. -/
theorem reference_table :
    let p := fun F χ R : ℝ ↦ Logic.acceptedFraction (1 / 5) 1
      (max (max F (3 / 5)) ((1 / 10) * (1 + F + 3 / 5 + R) / (1 - 1 / 10)) - χ)
    p (1 / 10) 0 (1 / 2) = 1 / 2 ∧
    p (1 / 10) (1 / 10) (3 / 5) = 5 / 8 ∧
    p (1 / 10) (1 / 5) (1 / 2) = 3 / 4 ∧
    p (1 / 10) (3 / 10) (3 / 5) = 7 / 8 ∧
    p (7 / 10) 0 (1 / 2) = 3 / 8 ∧
    p (7 / 10) (1 / 10) (3 / 5) = 1 / 2 ∧
    p (7 / 10) (1 / 5) (1 / 2) = 5 / 8 ∧
    p (7 / 10) (3 / 10) (3 / 5) = 3 / 4 := by
  norm_num [Logic.acceptedFraction]

theorem framing_gap_identity (pS pU γS γU : ℝ) :
    (pS + γS) - (pU + γU) = pS - pU + γS - γU := by ring

theorem table_nonshrinking_gap :
    (5 / 8 : ℝ) - 1 / 2 = 1 / 8 ∧ (7 / 8 : ℝ) - 3 / 4 = 1 / 8 ∧
    (3 / 4 : ℝ) - 1 / 2 = 1 / 4 ∧ (7 / 8 : ℝ) - 5 / 8 = 1 / 4 := by norm_num

end
end MindFormal.Page
