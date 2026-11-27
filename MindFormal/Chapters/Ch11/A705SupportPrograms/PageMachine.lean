import MindFormal.Example.A705SupportPrograms.PageMachine
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 25.7's machine tags: the learned controller executes any deterministic Turing machine's
transition circuit on the record interface, within (PG3.4)'s time, intensity and tape span. -/
namespace MindFormal.A705SupportPrograms
noncomputable section
open Set MeasureTheory Page
open scoped NNReal

/-- 25.7, clause 2: the one fixed PG3.1 controller (three contents, moving surprise gain in
`[.005,.01)`, two learned value elements with rates 1 and 2, native IV focus and V acts, eighteen
independent positive innovations of amplitude `ς`, activity reflected at zero only, links and values
unbounded, zero start) executes the transition circuit of any deterministic Turing machine with
finite control `Q` and alphabet `Γ` on the declared record interface. The record holds the machine's
one-hot transition table compiled into `L ≤ d_out(4d_in+4)2^{d_in}` NORs (`d_in = |Q|+|Γ|`,
`d_out = d_in+2`), the initial configuration's marks and registers; the interface loads the control
and scanned-symbol bits, presents each instruction's two register bits, stores each returned bit
and, at a circuit's end, copies the returned control and symbol bits and moves the head as returned;
it evaluates no gate. Taught at either address `k ≠ A` by part 2's lesson and run for `N` steps (`NL`
gates inside the horizon), on one event of failure at most `24e^{-𝔟²/(3ς²)} + NL·24e^{-10⁻⁶/(.4ς²)}`
the probe act is `k` at `τ₀ ∈ [t_probe, t_deadline]` and for every `s ≤ N` the acts `p+1+i`, `i < sL`,
occur at `τ₀+(i+1)/5` and leave the record holding the machine's `s`-th configuration. Supplied
steps: none. -/
@[clause "25.7" 2]
theorem result_25_7_2_L706 {Ω : Type*} [MeasurableSpace Ω] {Q Γ : Type*} [Fintype Q] [Fintype Γ]
    [Nonempty Q] [Nonempty Γ] (M : Machine Q Γ) (c0 : Machine.Config Q Γ) (N : ℕ) (L : Lesson)
    {k' : Fin 3} (hrec : L.records L.taught = machineRecord M c0 N)
    (hk : L.taught ≠ 0) (hk' : k' ≠ 0) (hkk : L.taught ≠ k') (hslots : L.cap + 8 ≤ L.slots)
    (ς : ℝ) (hς : 0 < ς) (G : EquationGround Ω (PageFamily.Coord 3))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (hH1 : (3 / 2 : ℝ≥0) ≤ H)
    (hH2 : tDead + (N * M.program.length : ℕ) * (1 / 5) ≤ H) :
    let E := experiment L ς hς G hG H
    let len := M.program.length
    len ≤ (Fintype.card Q + Fintype.card Γ + 2) *
      ((4 * (Fintype.card Q + Fintype.card Γ) + 4) * 2 ^ (Fintype.card Q + Fintype.card Γ)) ∧
    ∃ cert : Set Ω,
      G.μ.real certᶜ ≤ 24 * Real.exp (-(bPrep ^ 2 / (2 * ς ^ 2 * (3 / 2)))) +
        (N * len : ℕ) * (24 * Real.exp (-((1 / 1000) ^ 2 / (2 * ς ^ 2 * (1 / 5))))) ∧
      ∀ ω ∈ cert, ∃ p τ0,
        ((((E).supportHistory ω).native H false).search p).event = some (τ0, L.taught) ∧
        τ0 ∈ Icc tProbe tDead ∧
        ∀ s ≤ N, ∃ c : ℕ → Fin 3,
          (∀ i < s * len, ((((E).supportHistory ω).native H false).search (p + 1 + i)).event =
            some (τ0 + (i + 1 : ℝ) * (1 / 5), c i)) ∧
          ((List.range (s * len)).map fun i ↦ c i == 2).foldl (Desk.store M.program)
            (Desk.start (Machine.sheet c0)) = Desk.start (Machine.sheet (M.step^[s] c0)) := by
  intro E len
  refine ⟨M.program_length, joinCert L ς hς G hG H (N * len),
    joinCert_price L ς hς G hG H _ hH1 hH2, fun ω hω ↦ ?_⟩
  exact machine_on_cert L ς hς G hG H M c0 N hrec hk hk' hkk hslots hH2 hω

/-- 25.7, clause 8 (PG3.4): the certified finite computation of clause 2 (`G = NL` gates) uses
running time below `1.5 + .2G`: every one of its acts occurs at `τ₀+(i+1)/5 < 1.5 + .2G`; sensory
intensity: each received coordinate is at most `600.001` through the display, `U_teach + .001 <
1.230·10¹⁴` through the teaching pulse (PG3.2), and `10 U_m` through gate `m`, where the gate scales
`U_m = 100(1+46(1.03)^m)` increase, so their maximum over `m < G` is `100[1+46(1.03)^{G-1}]`; and
visited tape span: for an initially specified span `[a,b]` holding the head, the record's head
through all `N` steps stays in one interval of at most `(b-a+1)+N` cells containing `[a,b]`. All on
the same event, of failure at most `24e^{-𝔟²/(3ς²)} + G·24e^{-10⁻⁶/(.4ς²)}`. Supplied steps: none. -/
@[clause "25.7" 8]
theorem result_25_7_8_L706 {Ω : Type*} [MeasurableSpace Ω] {Q Γ : Type*} [Fintype Q] [Fintype Γ]
    [Nonempty Q] [Nonempty Γ] (M : Machine Q Γ) (c0 : Machine.Config Q Γ) (N : ℕ) (L : Lesson)
    {k' : Fin 3} (hrec : L.records L.taught = machineRecord M c0 N)
    (hk : L.taught ≠ 0) (hk' : k' ≠ 0) (hkk : L.taught ≠ k') (hslots : L.cap + 8 ≤ L.slots)
    (ς : ℝ) (hς : 0 < ς) (G : EquationGround Ω (PageFamily.Coord 3))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (hH1 : (3 / 2 : ℝ≥0) ≤ H)
    (hH2 : tDead + (N * M.program.length : ℕ) * (1 / 5) ≤ H) :
    let E := experiment L ς hς G hG H
    let n := N * M.program.length
    (uTeach + 1 / 1000 < 1230 * 10 ^ 11 ∧ (∀ m < n, gateScale m ≤ gateScale (n - 1)) ∧
      gateScale (n - 1) = 100 * (1 + 46 * (103 / 100) ^ (n - 1))) ∧
    ∃ cert : Set Ω,
      G.μ.real certᶜ ≤ 24 * Real.exp (-(bPrep ^ 2 / (2 * ς ^ 2 * (3 / 2)))) +
        (n : ℕ) * (24 * Real.exp (-((1 / 1000) ^ 2 / (2 * ς ^ 2 * (1 / 5))))) ∧
      ∀ ω ∈ cert, ∃ p τ0,
        ((((E).supportHistory ω).native H false).search p).event = some (τ0, L.taught) ∧
        (∀ i < n, ∃ c, ((((E).supportHistory ω).native H false).search (p + 1 + i)).event =
          some (τ0 + (i + 1 : ℝ) * (1 / 5), c) ∧ τ0 + (i + 1 : ℝ) * (1 / 5) < 3 / 2 + n * (1 / 5)) ∧
        (∀ r ∈ Ioc (0 : ℝ) 1, ∀ i, ((E).supportHistory ω).input r i ≤ 600001 / 1000) ∧
        (∀ r ∈ Ioc (1 : ℝ) (1 + dTeach), ∀ i, ((E).supportHistory ω).input r i ≤ uTeach + 1 / 1000) ∧
        (∀ m < n, ∀ r ∈ Ioc (τ0 + m * (1 / 5)) (τ0 + m * (1 / 5) + 1 / 5),
          ∀ i, ((E).supportHistory ω).input r i ≤ 10 * gateScale m) ∧
        ∀ a b : ℤ, a ≤ c0.head → c0.head ≤ b → ∃ lo hi : ℤ, lo ≤ a ∧ b ≤ hi ∧
          hi - lo + 1 ≤ (b - a + 1) + N ∧
          ∀ s ≤ N, ∃ c : ℕ → Fin 3,
            (∀ i < s * M.program.length,
              ((((E).supportHistory ω).native H false).search (p + 1 + i)).event =
                some (τ0 + (i + 1 : ℝ) * (1 / 5), c i)) ∧
            lo ≤ (((List.range (s * M.program.length)).map fun i ↦ c i == 2).foldl
              (Desk.store M.program) (Desk.start (Machine.sheet c0))).sheet.head ∧
            (((List.range (s * M.program.length)).map fun i ↦ c i == 2).foldl
              (Desk.store M.program) (Desk.start (Machine.sheet c0))).sheet.head ≤ hi := by
  intro E n
  have hg : (L.records L.taught).gates = n := by rw [hrec]; rfl
  refine ⟨⟨uTeach_lt, fun m hm ↦ gateScale_mono (by omega), rfl⟩, joinCert L ς hς G hG H n,
    joinCert_price L ς hς G hG H _ hH1 hH2, fun ω hω ↦ ?_⟩
  obtain ⟨p, τ0, he, hτ0, hrun, hdisp, hpulse, hgate⟩ :=
    join_intensity L ς hς G hG H hk hk' hkk hslots (by rw [hg]; exact hH2) (by rw [hg]; exact hω)
  refine ⟨p, τ0, he, fun i hi ↦ ?_, hdisp, hpulse, fun m hm ↦ hgate m (by rw [hg]; exact hm),
    fun a b ha hb ↦ ?_⟩
  · obtain ⟨c, hc, -⟩ := hrun (L.records L.taught).gates le_rfl
    refine ⟨c i, hc i (by rw [hg]; exact hi), ?_⟩
    have h1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have := hτ0.2
    unfold tDead tProbe dTeach at this
    nlinarith
  · obtain ⟨lo, hi, hla, hbh, hspan, hsize⟩ := M.visited_span c0 a b ha hb N
    refine ⟨lo, hi, hla, hbh, hsize, fun s hs ↦ ?_⟩
    obtain ⟨c, hc, hbits⟩ := hrun (s * M.program.length) (by
      rw [hg]; exact Nat.mul_le_mul_right _ hs)
    refine ⟨c, hc, ?_⟩
    rw [hbits, refBits_eq, hrec, show (machineRecord M c0 N).operands =
      deskOperands M.program (Machine.sheet c0) from rfl, M.desk_after c0 s]
    exact hspan s hs

end
end MindFormal.A705SupportPrograms
