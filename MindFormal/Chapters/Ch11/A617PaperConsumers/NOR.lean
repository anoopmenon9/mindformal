import MindFormal.Example.A617PaperConsumers.NORGain
import MindTag

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- 25.2.15. P: the finite supplied operand/intermediate mark interface,
its actual-return copier, finitely many original independent Brownian sources
and N ≥ 5 existing contents. H: an arbitrary finite NOR program and a finite
horizon covering its G+1 release blocks. C: the exact CO1.20 moving family,
starting at zero, has positive activity/relation/value innovations and a
finite noisy native implementation with any prescribed finite error < 1.
Every gate bit is an actual V act at its retained .2 release and has a real
native IV event. Both records belong to the same full original run; copied
marks equal ideal evaluation only on the derived success event. The last
read copies the declared literals or the neutral refusal spacer. The full
II/III writers, full pool, all rivals, two horizons and unequal value rates
remain, while value effects are bounded globally, without a value cap.
The separate native mark family does not assert acquisition of a program.
The actual-return selector routes even incorrect bits; it never evaluates
NOR. The explicit probability and input bills are retained below. -/
@[clause "25.2" 15]
theorem result_25_2_15_L622 {Ω : Type*} [MeasurableSpace Ω] {N M n : ℕ}
    (hN : 5 ≤ N) (P : PageBank.Program M n)
    (G : EquationGround Ω (Moving.NOR.Coord N)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hH : (1 / 100 : ℝ) + (n + 1) * (1 / 5) ≤ H) :
    (∃ s : ℝ, ∃ hs : 0 < s, InstanceAdmission (Moving.NOR.mind hN s) ∧
      (∀ z : InstanceArguments N 2 (Fin 2) Unit,
        (∀ i, 0 < (Moving.NOR.mind hN s).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
        (∀ i j, 0 < (Moving.NOR.mind hN s).amplitude z (.inl (i, j)) (.inl (i, j))) ∧
        (∀ i b t, 0 < (Moving.NOR.mind hN s).amplitude z (.inr (.inr (.inl (i, b, t))))
          (.inr (.inr (.inl (i, b, t)))))) ∧
      (∃ good : Set Ω, MeasurableSet good ∧ G.μ.real goodᶜ < ε ∧
        ∀ ω ∈ good, Moving.NOR.readbackCorrect hN s hs P G hG H ω H ∧
          (∀ k ≤ n, PageBank.copiedMarks P (fun j ↦ Moving.NOR.toGate
            (((((Moving.NOR.experiment hN s hs P G hG H).supportHistory ω).native H false).search
                (j.val + 1)).event.elim (Moving.NOR.label hN 0) Prod.snd)) k =
                PageBank.idealMarks P k) ∧
          (actualGain ((Moving.NOR.experiment hN s hs P G hG H).supportHistory ω) 0 =
            (1 / 100 : ℝ) / (2 * N ^ 2) ∧
            ∃ t ∈ Ioc (0 : ℝ) H, (1 / 100 : ℝ) / (2 * N ^ 2) <
              actualGain ((Moving.NOR.experiment hN s hs P G hG H).supportHistory ω) t))) ∧
    (Moving.gain ((1 / 100 : ℝ) / (2 * N ^ 2)) 1 0 <
      Moving.gain ((1 / 100 : ℝ) / (2 * N ^ 2)) 1 (fun _ _ ↦ 1)) ∧
    (∀ m : Moving.NOR.ReceivedMode n, ‖Moving.NOR.menu hN m‖ ≤
      1000 * N ^ 2 * (1 + 5 * (103 / 100 : ℝ) ^ n)) := by
  obtain ⟨s, hs, had, hn, good, hm, hb, hc⟩ :=
    Moving.NOR.finite_native_implementation hN P G hG H hε hε1 hH
  have hHpos : (0 : ℝ) < H := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  obtain ⟨A, hA, hbA, hcA⟩ :=
    Moving.NOR.actual_gain_event hN s hs P G hG H hHpos hm hb hc
  refine ⟨⟨s, hs, had, hn, A, hA, hbA, ?_⟩,
    Moving.gain_nonconstant (Moving.NOR.base_gain_pos hN) (by norm_num),
    Moving.NOR.menu_bound hN⟩
  intro ω hω
  exact ⟨(hcA ω hω).1.1, (hcA ω hω).1.2, (hcA ω hω).2⟩

end
end MindFormal.A617PaperConsumers
