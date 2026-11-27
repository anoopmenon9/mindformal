import MindFormal.Example.A705SupportPrograms.PageJoin
import MindFormal.Tools.A705SupportPrograms.TuringDesk

set_option linter.style.header false
set_option linter.style.longLine false

/-! 25.7 parts 3–4 on the join: the taught record holds a Turing machine's compiled transition
circuit behind the generic copying interface; on the join's certificate the record after `s`
circuits holds the machine's `s`-th configuration, and the run's time and received intensities
are those of (PG3.4). -/
namespace MindFormal.A705SupportPrograms.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem refBits_eq (I : Interface) (m : ℕ) : refBits I m = norBits I.operands m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [refBits, norBits, ih]

/-- The machine's record: its compiled program for `N` steps behind the generic interface, on the
record of the initial configuration. -/
def machineRecord {Q Γ : Type*} [Fintype Q] [Fintype Γ] [Nonempty Q] [Nonempty Γ]
    (M : Machine Q Γ) (c0 : Machine.Config Q Γ) (N : ℕ) : Interface :=
  ⟨N * M.program.length, deskOperands M.program (Machine.sheet c0)⟩

variable {Ω : Type*} [MeasurableSpace Ω] (L : Lesson) (ς : ℝ) (hς : 0 < ς)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)

local notation "E" => experiment L ς hς G hG H

/-- On the join's certificate the record after `s` circuits holds the `s`-th configuration. -/
theorem machine_on_cert {Q Γ : Type*} [Fintype Q] [Fintype Γ] [Nonempty Q] [Nonempty Γ]
    (M : Machine Q Γ) (c0 : Machine.Config Q Γ) (N : ℕ)
    (hrec : L.records L.taught = machineRecord M c0 N) {k' : Fin 3}
    (hk : L.taught ≠ 0) (hk' : k' ≠ 0) (hkk : L.taught ≠ k') (hslots : L.cap + 8 ≤ L.slots)
    (hH2 : tDead + (N * M.program.length : ℕ) * (1 / 5) ≤ H)
    {ω : Ω} (hω : ω ∈ joinCert L ς hς G hG H (N * M.program.length)) :
    ∃ p τ0, ((((E).supportHistory ω).native H false).search p).event = some (τ0, L.taught) ∧
      τ0 ∈ Icc tProbe tDead ∧
      ∀ s ≤ N, ∃ c : ℕ → Fin 3,
        (∀ i < s * M.program.length,
          ((((E).supportHistory ω).native H false).search (p + 1 + i)).event =
            some (τ0 + (i + 1 : ℝ) * (1 / 5), c i)) ∧
        ((List.range (s * M.program.length)).map fun i ↦ c i == 2).foldl (Desk.store M.program)
          (Desk.start (Machine.sheet c0)) = Desk.start (Machine.sheet (M.step^[s] c0)) := by
  have hg : (L.records L.taught).gates = N * M.program.length := by rw [hrec]; rfl
  obtain ⟨p, τ0, he, hτ0, -, -, hrun⟩ := join_on_cert L ς hς G hG H hk hk' hkk hslots
    (by rw [hg]; exact hH2) (by rw [hg]; exact hω)
  refine ⟨p, τ0, he, hτ0, fun s hs ↦ ?_⟩
  obtain ⟨c, hc, hbits⟩ := hrun (s * M.program.length) (by rw [hg]; exact Nat.mul_le_mul_right _ hs)
  refine ⟨c, hc, ?_⟩
  rw [hbits, refBits_eq, hrec]
  exact M.desk_after c0 s

/-- The probe act's slot is among the first seven. -/
theorem probe_slot_small {ω : Ω} {p : ℕ}
    (hearly : ∀ j < p, ∃ τ i, ((((E).supportHistory ω).native H false).search j).event =
      some (τ, i) ∧ τ < tBlank + 1 / 10) : p ≤ 6 := by
  by_contra hp
  push Not at hp
  obtain ⟨τ, i, hej, hτ⟩ := hearly 6 (by omega)
  have := event_time_ge (((E).supportHistory ω).native H false) 6 τ i hej
  change (6 : ℕ) * (1 / 5 : ℝ) ≤ τ at this
  unfold tBlank dTeach at hτ
  norm_num at this hτ
  linarith

/-- On the join's certificate: the display, the teaching pulse and every gate block receive at
most `600.001`, `U_teach + .001` and `10 U_m` in each coordinate. -/
theorem join_intensity {k' : Fin 3} (hk : L.taught ≠ 0) (hk' : k' ≠ 0) (hkk : L.taught ≠ k')
    (hslots : L.cap + 8 ≤ L.slots)
    (hH2 : tDead + (L.records L.taught).gates * (1 / 5) ≤ H)
    {ω : Ω} (hω : ω ∈ joinCert L ς hς G hG H (L.records L.taught).gates) :
    ∃ p τ0, ((((E).supportHistory ω).native H false).search p).event = some (τ0, L.taught) ∧
      τ0 ∈ Icc tProbe tDead ∧
      (∀ m ≤ (L.records L.taught).gates, ∃ c : ℕ → Fin 3,
        (∀ i < m, ((((E).supportHistory ω).native H false).search (p + 1 + i)).event =
          some (τ0 + (i + 1 : ℝ) * (1 / 5), c i)) ∧
        (List.range m).map (fun i ↦ c i == 2) = refBits (L.records L.taught) m) ∧
      (∀ r ∈ Ioc (0 : ℝ) 1, ∀ i, ((E).supportHistory ω).input r i ≤ 600001 / 1000) ∧
      (∀ r ∈ Ioc (1 : ℝ) (1 + dTeach), ∀ i, ((E).supportHistory ω).input r i ≤ uTeach + 1 / 1000) ∧
      ∀ m < (L.records L.taught).gates, ∀ r ∈ Ioc (τ0 + m * (1 / 5)) (τ0 + m * (1 / 5) + 1 / 5),
        ∀ i, ((E).supportHistory ω).input r i ≤ 10 * gateScale m := by
  have hω' := hω
  obtain ⟨⟨hgood, -⟩, -⟩ := hω'
  have hB : tDead ≤ (H : ℝ) := by
    have : (0 : ℝ) ≤ (L.records L.taught).gates * (1 / 5) := by positivity
    linarith
  obtain ⟨p, τ0, he, hτ0, hearly, -, hrun⟩ := join_on_cert L ς hς G hG H hk hk' hkk hslots hH2 hω
  obtain ⟨hdisp, hpulse, -⟩ := lesson_inputs L ς hς G hG H ω hgood H hB
  have hp6 := probe_slot_small L ς hς G hG H hearly
  have hbefore : ∀ j < p, ∃ τ i, ((((E).supportHistory ω).native H false).search j).event =
      some (τ, i) ∧ τ < tProbe := by
    intro j hj
    obtain ⟨τ, i, hej, hτ⟩ := hearly j hj
    exact ⟨τ, i, hej, by rw [tProbe_eq]; linarith⟩
  refine ⟨p, τ0, he, hτ0, hrun, fun r hr i ↦ ?_, fun r hr i ↦ ?_, fun m hm r hr i ↦ ?_⟩
  · obtain ⟨_, h2, h3⟩ := hdisp r hr
    by_cases hi : i = 0
    · subst hi; exact h2
    · exact (h3 i hi).trans (by norm_num)
  · obtain ⟨_, h2, h3⟩ := hpulse r hr
    by_cases hi : i = L.taught
    · subst hi; exact h2
    · exact (h3 i hi).trans (by linarith [uTeach_pos])
  · obtain ⟨c, hc, -⟩ := hrun m hm.le
    have hcap := L.cap_ge L.taught
    have hrB : r ≤ (H : ℝ) := by
      have h1 := hr.2
      have h2 : ((m : ℝ) + 1) ≤ (L.records L.taught).gates := by exact_mod_cast hm
      have := hτ0.2
      nlinarith
    rw [input_gate L ς hς G hG H ω hgood H c (by omega) hm he hτ0 hbefore hc hr hrB]
    exact gateInput_le _ (by unfold gateScale; linarith [gateRelation_ge m]) _ _ i

/-- (PG3.2)'s teaching intensity. -/
theorem uTeach_lt : uTeach + 1 / 1000 < 1230 * 10 ^ 11 := by
  unfold uTeach dTeach; norm_num

/-- The gate scales increase, so the largest of the first `n` is the last. -/
theorem gateScale_mono {i j : ℕ} (h : i ≤ j) : gateScale i ≤ gateScale j := by
  unfold gateScale gateRelation
  have : (103 / 100 : ℝ) ^ i ≤ (103 / 100) ^ j := pow_le_pow_right₀ (by norm_num) h
  nlinarith

end
end MindFormal.A705SupportPrograms.Page
