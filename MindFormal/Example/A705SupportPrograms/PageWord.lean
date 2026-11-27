import MindFormal.Example.A705SupportPrograms.PageMachine

set_option linter.style.header false
set_option linter.style.longLine false

/-! The submitted word of a lesson-world run, read from its own native record: the bits of the
slots after the first act in the probe window, measurable in the run, and on the join's certificate
the reference bits of the taught record. -/
namespace MindFormal.A705SupportPrograms.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The first `n` bits a record returned after its probe act. -/
def recordWord {K : ℕ} (n : ℕ) (rd : Reading K) : List Bool :=
  match probeSlot rd.2.1 rd.2.2 with
  | none => []
  | some s => (List.range n).map fun i ↦ slotBit rd.2.2 (s.val + 1 + i)

/-- The symbol under the head of a machine's record after a returned word. -/
def deskSymbol {Q Γ : Type*} [Fintype Q] [Fintype Γ] [Nonempty Q] [Nonempty Γ]
    (M : Machine Q Γ) (c0 : Machine.Config Q Γ) (bits : List Bool) : Γ :=
  let w := bits.foldl (Desk.store M.program) (Desk.start (Machine.sheet c0))
  uncode Γ (w.sheet.tape w.sheet.head)

variable {Ω : Type*} [MeasurableSpace Ω] (L : Lesson) (ς : ℝ) (hς : 0 < ς)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)

local notation "E" => experiment L ς hς G hG H

/-- The run's own native record, read at the horizon. -/
def nativeReading (ω : Ω) : Reading L.slots :=
  reading L.slots H ((((E).supportHistory ω).toFinite H).coupledHistory false).val

theorem nativeReading_measurable : Measurable (nativeReading L ς hς G hG H) := by
  have hm := (physicalBrownian_adapted_stopping (E).own.data.toPhysicalNoiseData).2.1 H
  have hh : Measurable fun ω ↦ ((((E).supportHistory ω).toFinite H).coupledHistory false).val :=
    (measurable_subtype_coe.comp ((measurable_pi_apply false).comp hm)).mono
      ((E).ground.filtration.le H) le_rfl
  exact (reading_measurable L.slots).comp (measurable_const.prodMk hh)

/-- After the probe act and `n` acts at its releases, the record's word is their decoded bits. -/
theorem nativeReading_word (ω : Ω) {p n : ℕ} {τ0 : ℝ} {k : Fin 3} (c : ℕ → Fin 3)
    (hpK : p + n < L.slots)
    (hprobe : ((((E).supportHistory ω).native H false).search p).event = some (τ0, k))
    (hτ0 : τ0 ∈ Icc tProbe tDead)
    (hbefore : ∀ j < p, ∃ τ i, ((((E).supportHistory ω).native H false).search j).event =
      some (τ, i) ∧ τ < tProbe)
    (hacts : ∀ i < n, ((((E).supportHistory ω).native H false).search (p + 1 + i)).event =
      some (τ0 + (i + 1 : ℝ) * (1 / 5), c i)) :
    recordWord n (nativeReading L ς hς G hG H ω) = (List.range n).map fun i ↦ c i == 2 := by
  have hslot (j : ℕ) : ((((E).supportHistory ω).toFinite H).coupledHistory false).val.val j = match ((((E).supportHistory ω).native H false).search j).event with
      | none => emptyActionSlot (Fin 3)
      | some p => (p.1, Sum.inl p.2) := slot_of_event L ς hς G hG H ω H j
  unfold recordWord nativeReading reading
  dsimp only
  rw [probeSlot_some _ _ ⟨p, by omega⟩]
  · dsimp only
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    unfold slotBit
    rw [dite_eq_left (by omega)]
    dsimp only
    rw [hslot (p + 1 + i), hacts i hi]
  · show IsProbe _ _ ⟨p, _⟩
    simp only [IsProbe]
    rw [hslot p, hprobe]
    simp [inWindow, hτ0.1, hτ0.2]
  · intro j hj hprobej
    obtain ⟨τ, i, he, hτ⟩ := hbefore j.val hj
    simp only [IsProbe] at hprobej
    rw [hslot j.val, he] at hprobej
    simp only [inWindow, decide_eq_true_eq] at hprobej
    linarith [hprobej.1.1]

/-- On the join's certificate the record's first `m` returned bits, for every `m` up to the taught
record's gate count, are its reference bits. -/
theorem join_word {k' : Fin 3} (hk : L.taught ≠ 0) (hk' : k' ≠ 0) (hkk : L.taught ≠ k')
    (hslots : L.cap + 8 ≤ L.slots)
    (hH2 : tDead + (L.records L.taught).gates * (1 / 5) ≤ H)
    {ω : Ω} (hω : ω ∈ joinCert L ς hς G hG H (L.records L.taught).gates) :
    ∀ m ≤ (L.records L.taught).gates,
      recordWord m (nativeReading L ς hς G hG H ω) = refBits (L.records L.taught) m := by
  obtain ⟨p, τ0, he, hτ0, hearly, -, hrun⟩ := join_on_cert L ς hς G hG H hk hk' hkk hslots hH2 hω
  have hp6 := probe_slot_small L ς hς G hG H hearly
  have hbefore : ∀ j < p, ∃ τ i, ((((E).supportHistory ω).native H false).search j).event =
      some (τ, i) ∧ τ < tProbe := by
    intro j hj
    obtain ⟨τ, i, hej, hτ⟩ := hearly j hj
    exact ⟨τ, i, hej, by rw [tProbe_eq]; linarith⟩
  intro m hm
  obtain ⟨c, hc, hbits⟩ := hrun m hm
  have hcap := L.cap_ge L.taught
  rw [nativeReading_word L ς hς G hG H ω c (by omega) he hτ0 hbefore hc, hbits]

/-- On the join's certificate a machine record's symbol under the head after `s` circuits is the
`s`-th configuration's scanned symbol. -/
theorem machine_symbol {Q Γ : Type*} [Fintype Q] [Fintype Γ] [Nonempty Q] [Nonempty Γ]
    (M : Machine Q Γ) (c0 : Machine.Config Q Γ) (N : ℕ)
    (hrec : L.records L.taught = machineRecord M c0 N) {k' : Fin 3}
    (hk : L.taught ≠ 0) (hk' : k' ≠ 0) (hkk : L.taught ≠ k') (hslots : L.cap + 8 ≤ L.slots)
    (hH2 : tDead + (N * M.program.length : ℕ) * (1 / 5) ≤ H)
    {ω : Ω} (hω : ω ∈ joinCert L ς hς G hG H (N * M.program.length)) :
    ∀ s ≤ N, deskSymbol M c0 (recordWord (s * M.program.length) (nativeReading L ς hς G hG H ω)) =
      (M.step^[s] c0).tape (M.step^[s] c0).head := by
  have hg : (L.records L.taught).gates = N * M.program.length := by rw [hrec]; rfl
  intro s hs
  rw [join_word L ς hς G hG H hk hk' hkk hslots (by rw [hg]; exact hH2) (by rw [hg]; exact hω)
    (s * M.program.length) (by rw [hg]; exact Nat.mul_le_mul_right _ hs), refBits_eq, hrec]
  unfold deskSymbol
  rw [show (machineRecord M c0 N).operands = deskOperands M.program (Machine.sheet c0) from rfl,
    M.desk_after c0 s]
  exact uncode_code Γ _

end
end MindFormal.A705SupportPrograms.Page
