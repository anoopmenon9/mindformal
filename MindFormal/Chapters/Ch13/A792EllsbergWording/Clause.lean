import MindFormal.Chapters.Ch13.A792EllsbergWording.Native
import MindTag

set_option linter.style.header false

/-! 16.20.5: the word "lose" alone does not supply the changed-task and
owned-reference reversal. -/
namespace MindFormal.A792EllsbergWording
noncomputable section
open Set MeasureTheory A617Choice
open scoped NNReal BigOperators

theorem loss_dominates (x : ℝ) (hx : 0 < x) : Gc x < Lc x := by
  have hd : 0 < 1 + x := by linarith
  dsimp [Gc, Lc, DescribedChoice.framingGainCorner, DescribedChoice.framingLossCorner]
  exact (div_lt_div_iff_of_pos_right hd).mpr (by linarith)

theorem curve_facts (q : Bool) :
    ∑ j : Fin 2, (1 / 2 : ℝ) * deduction q j = known q ∧ 0 ≤ known q - h ∧
      0 < Lc (known q) - ∑ j : Fin 2, (1 / 2 : ℝ) * Lc (deduction q j) := by
  obtain ⟨-, -, g3, g4, g5, g6⟩ := value_numbers
  refine ⟨?_, ?_, ?_⟩
  · simp only [deduction, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  · cases q <;> norm_num [known, h]
  · have h1 : Lc (known q) = ownedKnown q := rfl
    have h2 : ∑ j : Fin 2, (1 / 2 : ℝ) * Lc (deduction q j) = ownedAmb q := rfl
    rw [h1, h2]
    cases q
    · rw [g3, g5]; norm_num
    · rw [g4, g6]; norm_num

/-- 16.20.5 (Claim: "not reversal from the word 'lose' alone"; proof §5,
(PI5b.8), (PI5b.10), (PI5b.11)). The word "lose" alone does not supply the
changed-task and owned-reference reversal. The same learned curves
`G(h) = h/(1+h)`, `L(h) = 2h/(1+h)` (loss dominance at every `h > 0`) serve
both references. At equal paired weights the comparative reference (the
known bet as zero) gives the ambiguous bet `G(h)/2 − L(h)/2 < 0`, `h = 1/3`;
on the same loss curve the represented deductions `l ± h` keep the known
mean `l` (`1/3` red, `2/3` black-or-yellow, no negative deduction) and give
clause 4's flattening `L(l) − ½[L(l−h) + L(l+h)] > 0` with no fragmentation
and no persisting comparative cost.

For every drive and learning coupling `e > 0`, noise size `s > 0` and
completed original ground, the deduction task's mind (`mindOf`, eleven
contents) is admitted, carries strictly positive original noise on every
activity, link and value row, and learns two value kinds at unequal rates.
For each query `q` (red versus black; black-or-yellow versus red-or-yellow)
and each recruited reference `owned`, its complete native experiment
(`experiment`: the mind on its own original noise, activity reflected at
zero, a strictly causal return after the first act) starts on every path in
the prepared state `prep owned q`, where:
- the task's description carries the loss wording: content `2` receives
  input and is active, and no relation leaves it;
- every preparation has the same learned reads `link` (comparative codes
  `±3`, owned codes `−1`, into the bets), zero banks and zero traces, and the
  two references' inputs differ only on the four reference codes;
- the comparative reference recruits codes `3, 4` at `χ/3·G(h)/2` and
  `χ/3·L(h)/2` and leaves the owned codes `5, 6` at zero; the owned
  reference recruits `5, 6` at `χ·½[L(l−h) + L(l+h)]` and `χ·L(l)` and leaves
  `3, 4` at zero (`χ = 1/10`);
- every activity is its complete Eq. I target at the query's input,
  unattended, the pool being one; the ambiguous bet's transformed input
  exceeds the known bet's by exactly `χ` times the recruited reference's
  contrast (PI5b.8 with zero routing residual), and under the comparative
  reference the known bet's transformed input is its received input alone
  (the known bet as zero).
On every path and at every horizon the first native act is at time zero:
the known bet — red, then black-or-yellow, the original pair — under the
comparative reference, and the ambiguous bet — black, then red-or-yellow —
under the owned reference. The loss wording, the curves and the mind are the
same in both; only the recruited reference differs. -/
@[clause "16.20" 5]
theorem result_16_20_5_L792 :
    (∀ x : ℝ, 0 < x → Gc x < Lc x) ∧ h = 1 / 3 ∧ Gc h / 2 - Lc h / 2 < 0 ∧
    (∀ q : Bool, ∑ j : Fin 2, (1 / 2 : ℝ) * deduction q j = known q ∧ 0 ≤ known q - h ∧
      0 < Lc (known q) - ∑ j : Fin 2, (1 / 2 : ℝ) * Lc (deduction q j)) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (e s : ℝ) (he : 0 < e) (hs : 0 < s)
      (G : EquationGround Ω (PageFamily.Coord 11)) (hG : CompletedEquationGround G),
      InstanceAdmission (mindOf he hs) ∧
      (∀ z, (∀ i, 0 < (mindOf he hs).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
        (∀ i j, 0 < (mindOf he hs).amplitude z (.inl (i, j)) (.inl (i, j))) ∧
        (∀ i b t, 0 < (mindOf he hs).amplitude z (.inr (.inr (.inl (i, b, t))))
          (.inr (.inr (.inl (i, b, t)))))) ∧
      (∀ b, 0 < (mindOf he hs).η b) ∧ (mindOf he hs).η 0 ≠ (mindOf he hs).η 1 ∧
      ∀ owned q : Bool,
        (experiment he hs owned q G hG).mind = mindOf he hs ∧
        (∀ ω, ((experiment he hs owned q G hG).supportHistory ω).state 0 = (prep owned q).val) ∧
        (0 < input owned q 2 ∧ 0 < mindActivity (prep owned q).val 2 ∧
          ∀ i, mindRelation (prep owned q).val i 2 = 0) ∧
        (∀ i j, mindRelation (prep owned q).val i j = link i j) ∧
        (∀ i b, mindValue (prep owned q).val i b () = 0) ∧
        (∀ i, mindTrace (prep owned q).val i () = 0) ∧
        (∀ i : Fin 11, i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 6 → input owned q i = input (!owned) q i) ∧
        (mindActivity (prep owned q).val 3 = (if owned then 0 else χ / 3 * (Gc h / 2)) ∧
          mindActivity (prep owned q).val 4 = (if owned then 0 else χ / 3 * (Lc h / 2)) ∧
          mindActivity (prep owned q).val 5 =
            (if owned then χ * ∑ j : Fin 2, (1 / 2) * Lc (deduction q j) else 0) ∧
          mindActivity (prep owned q).val 6 = (if owned then χ * Lc (known q) else 0)) ∧
        pool (mindOf he hs).activity.σ
          (assembledInputs (mindOf he hs).drift (input owned q) (fun _ ↦ 0)
            (prep owned q).val) = 1 ∧
        (∀ i, mindActivity (prep owned q).val i =
          normalizedTarget (mindOf he hs).activity.σ (mindOf he hs).activity.g
            (assembledInputs (mindOf he hs).drift (input owned q) (fun _ ↦ 0)
              (prep owned q).val) i) ∧
        assembledInputs (mindOf he hs).drift (input owned q) (fun _ ↦ 0) (prep owned q).val
            (ambPort q) -
          assembledInputs (mindOf he hs).drift (input owned q) (fun _ ↦ 0) (prep owned q).val
            (knownPort q) =
          χ * (if owned then Lc (known q) - ∑ j : Fin 2, (1 / 2) * Lc (deduction q j)
            else Gc h / 2 - Lc h / 2) ∧
        (owned = false →
          assembledInputs (mindOf he hs).drift (input owned q) (fun _ ↦ 0) (prep owned q).val
            (knownPort q) = input owned q (knownPort q)) ∧
        ∀ (H : ℝ≥0) (ω : Ω), (experiment he hs owned q G hG).supportRecord H false 0 ω =
          (0, Sum.inl (if owned then ambPort q else knownPort q)) := by
  obtain ⟨c1, c2, -, -, -⟩ := curve_values
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := value_numbers
  refine ⟨loss_dominates, rfl, by rw [c1, c2]; norm_num, curve_facts,
    fun {Ω} _ e s he hs G hG ↦ ?_⟩
  have hη : ∀ b, 0 < (mindOf he hs).η b := fun b ↦ by
    have := he
    fin_cases b <;> simp [DescriptionFamily.mind, params] <;> linarith
  refine ⟨DescriptionFamily.admission _ _ _, DescriptionFamily.noise_positive _ _ _, hη,
    DescriptionFamily.rates_differ _ _ _, fun owned q ↦ ?_⟩
  obtain ⟨j1, j2, j3, j4⟩ := inputs_values he hs
  obtain ⟨a1, a2, a3, a4⟩ := act_values
  obtain ⟨u1, u2, u3, u4⟩ := input_values
  refine ⟨rfl, DescriptionFamily.own_start _ _ _ _ _ _ _ _, ⟨?_, ?_, ?_⟩, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl, fun _ ↦ rfl, ?_, ⟨?_, ?_, ?_, ?_⟩, (settled he hs owned q 0).1,
    fun i ↦ (settled he hs owned q i).2, ?_, ?_, ?_⟩
  · cases owned <;> cases q <;> simp [u1, u2, u3, u4]
  · change 0 < act owned q 2
    cases owned <;> cases q <;> simp [a1, a2, a3, a4]
  · intro i
    change link i 2 = 0
    fin_cases i <;> simp [link]
  · intro i h3 h4 h5 h6
    cases owned <;> cases q <;> fin_cases i <;> simp_all
  · change act owned q 3 = _
    cases owned <;> cases q <;> simp [act, codeAct, knownPort, ambPort, gainValue]
  · change act owned q 4 = _
    cases owned <;> cases q <;> simp [act, codeAct, knownPort, ambPort, lossValue]
  · change act owned q 5 = _
    cases owned <;> cases q <;> simp [act, codeAct, knownPort, ambPort, ownedAmb]
  · change act owned q 6 = _
    cases owned <;> cases q <;> simp [act, codeAct, knownPort, ambPort, ownedKnown]
  · have k1 : Lc (known false) - ∑ j : Fin 2, (1 / 2 : ℝ) * Lc (deduction false j) = 1 / 10 := by
      rw [show Lc (known false) = ownedKnown false from rfl,
        show ∑ j : Fin 2, (1 / 2 : ℝ) * Lc (deduction false j) = ownedAmb false from rfl, g3, g5]
      norm_num
    have k2 : Lc (known true) - ∑ j : Fin 2, (1 / 2 : ℝ) * Lc (deduction true j) = 1 / 20 := by
      rw [show Lc (known true) = ownedKnown true from rfl,
        show ∑ j : Fin 2, (1 / 2 : ℝ) * Lc (deduction true j) = ownedAmb true from rfl, g4, g6]
      norm_num
    cases owned <;> cases q
    · rw [show (assembledInputs (mindOf he hs).drift (input false false) (fun _ ↦ 0)
          (prep false false).val) = _ from j1]
      simp [ambPort, knownPort, c1, c2, χ]; norm_num
    · rw [show (assembledInputs (mindOf he hs).drift (input false true) (fun _ ↦ 0)
          (prep false true).val) = _ from j2]
      simp [ambPort, knownPort, c1, c2, χ]; norm_num
    · rw [show (assembledInputs (mindOf he hs).drift (input true false) (fun _ ↦ 0)
          (prep true false).val) = _ from j3]
      simp only [ambPort, knownPort, ite_true, k1, χ]; norm_num
    · rw [show (assembledInputs (mindOf he hs).drift (input true true) (fun _ ↦ 0)
          (prep true true).val) = _ from j4]
      simp only [ambPort, knownPort, ite_true, k2, χ]; norm_num
  · intro ho
    subst ho
    cases q
    · rw [show (assembledInputs (mindOf he hs).drift (input false false) (fun _ ↦ 0)
          (prep false false).val) = _ from j1, u1]
      simp [knownPort]
    · rw [show (assembledInputs (mindOf he hs).drift (input false true) (fun _ ↦ 0)
          (prep false true).val) = _ from j2, u2]
      simp [knownPort]
  · intro H ω
    have hf := first_act he hs owned q G hG H ω
    cases owned <;> simpa [chosen] using hf

end
end MindFormal.A792EllsbergWording
