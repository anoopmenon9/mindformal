import MindFormal.Chapters.Ch10.A695LogicPaper.Mechanisms
import MindFormal.Example.A695LogicPaper.World
import MindFormal.Example.A695LogicPaper.Mechanisms
import MindFormal.Run.ResidualClockIdentity
import MindTag
set_option linter.style.header false

/-! 06.17.9: every part of the finite read helps in one case and hurts in
another, on the admitted live family of 06.17.10 (content 0 the
conclusion, content 1 its cue or rival). -/

namespace MindFormal.A728ReadRepairs
noncomputable section
open Set A617Judgment.EpisodeFamily A695LogicPaper
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem two_pool (σ : ℝ) (J : Fin 2 → ℝ) : pool σ J = σ + J 0 + J 1 := by
  simp only [pool, Fin.sum_univ_two]
  ring

theorem share_above {σ g : ℝ} {J : Fin 2 → ℝ}
    (hpos : 0 < normalizedTarget σ g J 0) : 0 < J 0 / pool σ J - g := by
  by_contra h
  push Not at h
  have he : normalizedTarget σ g J 0 = 0 := max_eq_right h
  linarith

/-- Raising the conclusion's own transformed input raises its target. -/
theorem own_raise {σ g : ℝ} (hσ : 0 < σ) {J : Fin 2 → ℝ} (h0 : 0 ≤ J 0) (h1 : 0 ≤ J 1)
    {Δ : ℝ} (hΔ : 0 < Δ) (hpos : 0 < normalizedTarget σ g J 0) :
    normalizedTarget σ g J 0 < normalizedTarget σ g (Function.update J 0 (J 0 + Δ)) 0 := by
  have hs := share_above hpos
  have hP : 0 < σ + J 0 + J 1 := by linarith
  have hu0 : Function.update J 0 (J 0 + Δ) 0 = J 0 + Δ := Function.update_self _ _ _
  have hu1 : Function.update J 0 (J 0 + Δ) 1 = J 1 :=
    Function.update_of_ne (by decide) _ _
  have hlt : J 0 / (σ + J 0 + J 1) < (J 0 + Δ) / (σ + (J 0 + Δ) + J 1) := by
    rw [div_lt_div_iff₀ hP (by linarith)]
    nlinarith
  unfold normalizedTarget
  rw [two_pool, two_pool, hu0, hu1]
  rw [two_pool] at hs
  rw [max_eq_left hs.le, max_eq_left (by linarith)]
  linarith

/-- Raising a rival's transformed input lowers the conclusion's target. -/
theorem rival_lower {σ g : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g) {J : Fin 2 → ℝ} (h0 : 0 ≤ J 0)
    (h1 : 0 ≤ J 1) {Δ : ℝ} (hΔ : 0 < Δ) (hpos : 0 < normalizedTarget σ g J 0) :
    normalizedTarget σ g (Function.update J 1 (J 1 + Δ)) 0 < normalizedTarget σ g J 0 := by
  have hs := share_above hpos
  have hP : 0 < σ + J 0 + J 1 := by linarith
  rw [two_pool] at hs
  have hJ0 : 0 < J 0 := by
    by_contra h
    have hz : J 0 = 0 := le_antisymm (not_lt.mp h) h0
    rw [hz, zero_div] at hs
    linarith
  have hu0 : Function.update J 1 (J 1 + Δ) 0 = J 0 :=
    Function.update_of_ne (by decide) _ _
  have hu1 : Function.update J 1 (J 1 + Δ) 1 = J 1 + Δ := Function.update_self _ _ _
  have hlt : J 0 / (σ + J 0 + (J 1 + Δ)) < J 0 / (σ + J 0 + J 1) :=
    div_lt_div_of_pos_left hJ0 hP (by linarith)
  unfold normalizedTarget
  rw [two_pool, two_pool, hu0, hu1, max_eq_left hs.le]
  rcases le_total (J 0 / (σ + J 0 + (J 1 + Δ)) - g) 0 with h | h
  · rw [max_eq_right h]
    exact hs
  · rw [max_eq_left h]
    linarith

/-! ### Activity delay -/

/-- LG1.6's finite read margin at a held complete target. -/
def readMargin (ν x₀ T α H : ℝ) : ℝ :=
  Real.exp (-ν * H) * x₀ + (1 - Real.exp (-ν * H)) * T - α

theorem readMargin_eq (ν x₀ T α H : ℝ) :
    readMargin ν x₀ T α H = (T - α) + Real.exp (-ν * H) * (x₀ - T) := by
  unfold readMargin
  ring

theorem exp_quarter {ν : ℝ} (hν : 0 < ν) : Real.exp (-ν * (Real.log 4 / ν)) = 1 / 4 := by
  rw [show -ν * (Real.log 4 / ν) = -Real.log 4 by field_simp, Real.exp_neg,
    Real.exp_log (by norm_num)]
  norm_num

/-- Delay helps a conclusion whose held target clears the bar from below,
and hurts one entering above the bar with a lower target. -/
theorem delay_both_ways {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) :
    StrictMonoOn (readMargin ν 0 (2 * α) α) (Ici 0) ∧
      readMargin ν 0 (2 * α) α 0 < 0 ∧ 0 < readMargin ν 0 (2 * α) α (Real.log 4 / ν) ∧
    StrictAntiOn (readMargin ν (2 * α) 0 α) (Ici 0) ∧
      0 < readMargin ν (2 * α) 0 α 0 ∧ readMargin ν (2 * α) 0 α (Real.log 4 / ν) < 0 := by
  have hanti : StrictAnti (fun H : ℝ ↦ Real.exp (-ν * H)) := by
    intro a b hab
    exact Real.exp_lt_exp.mpr (by nlinarith)
  refine ⟨fun a _ b _ hab ↦ ?_, ?_, ?_, fun a _ b _ hab ↦ ?_, ?_, ?_⟩
  · simp only [readMargin_eq]
    have := hanti hab
    nlinarith
  · simp only [readMargin, mul_zero, Real.exp_zero]
    linarith
  · simp only [readMargin, exp_quarter hν]
    linarith
  · simp only [readMargin_eq]
    have := hanti hab
    nlinarith
  · simp only [readMargin, mul_zero, Real.exp_zero]
    linarith
  · simp only [readMargin, exp_quarter hν]
    linarith

/-! ### The live family's instantaneous bill -/

variable (P : Parameters) {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α)

/-- The conclusion's complete target at input `u`, attention `q` and state `s`. -/
def conclusionTarget (u q : Fin 2 → ℝ) (s : MindState (Fin 2) 2 Unit Unit) : ℝ :=
  normalizedTarget P.activity.σ P.activity.g
    (assembledInputs (Live.liveMind (N := 2) P ε α hε hα).drift u q s) 0

theorem live_inputs (u q : Fin 2 → ℝ) (s : MindState (Fin 2) 2 Unit Unit) (i : Fin 2) :
    assembledInputs (Live.liveMind (N := 2) P ε α hε hα).drift u q s i =
      max (Live.liveDrive ε (u i) (q i) (mindValue s i) +
        ∑ j, mindRelation s i j * mindActivity s j) 0 := by
  change max (Live.liveDrive ε (u i) (q i) (mindValue s i) + 0 +
    ∑ j, mindRelation s i j * mindActivity s j) 0 = _
  rw [add_zero]

theorem conclusionTarget_eq (u q : Fin 2 → ℝ) (s : MindState (Fin 2) 2 Unit Unit) :
    conclusionTarget P hε hα u q s = normalizedTarget P.activity.σ P.activity.g
      (fun i ↦ max (Live.liveDrive ε (u i) (q i) (mindValue s i) +
        ∑ j, mindRelation s i j * mindActivity s j) 0) 0 := by
  unfold conclusionTarget
  congr 1
  funext i
  exact live_inputs P hε hα u q s i

/-- The entering state with every coordinate zero. -/
def blank : MindState (Fin 2) 2 Unit Unit := fun _ ↦ 0

/-- Value element 0 of content `k` at one; every other coordinate zero. -/
def valued (k : Fin 2) : MindState (Fin 2) 2 Unit Unit := fun c ↦
  match c with
  | .inr (.inr (.inl (i, b, _))) => if i = k ∧ b = 0 then 1 else 0
  | _ => 0

/-- A strong sensed input on the conclusion and a unit one on the rival. -/
def baseInput : Fin 2 → ℝ :=
  ![(P.activity.σ + 1) / (1 - P.activity.g), 1]

theorem baseInput_pos : 0 < (P.activity.σ + 1) / (1 - P.activity.g) :=
  div_pos (by linarith [P.activity.σ_pos]) (by linarith [P.activity.g_lt_one])

theorem magnitude_zero : Saturation.magnitude 0 = 0 := by
  simp [Saturation.magnitude, Saturation.ratio]

theorem magnitude_one : Saturation.magnitude 1 = 1 / 2 := by
  norm_num [Saturation.magnitude, Saturation.ratio]

theorem drive_blank (u q : ℝ) (i : Fin 2) :
    Live.liveDrive ε u q (mindValue blank i) = u + ε * q := by
  rw [Live.liveDrive_formula]
  simp only [blank, mindValue, magnitude_zero]
  ring

theorem blank_sum (i : Fin 2) : ∑ j, mindRelation blank i j * mindActivity blank j = 0 := by
  simp [blank, mindRelation]

theorem valued_sum (k i : Fin 2) :
    ∑ j, mindRelation (valued k) i j * mindActivity (valued k) j = 0 := by
  simp [valued, mindRelation]

include hε in
/-- The transformed inputs at the blank state are the sensed inputs plus focus. -/
theorem blank_inputs (u q : Fin 2 → ℝ) (hu : 0 ≤ u) (hq : 0 ≤ q) :
    (fun i ↦ max (Live.liveDrive ε (u i) (q i) (mindValue blank i) +
      ∑ j, mindRelation blank i j * mindActivity blank j) 0) = fun i ↦ u i + ε * q i := by
  funext i
  rw [drive_blank, blank_sum, add_zero]
  exact max_eq_left (add_nonneg (hu i) (mul_nonneg hε.le (hq i)))

theorem base_target_pos :
    0 < normalizedTarget P.activity.σ P.activity.g
      (fun i ↦ baseInput P i + ε * (0 : Fin 2 → ℝ) i) 0 := by
  have hσ := P.activity.σ_pos
  have hg := P.activity.g_lt_one
  have hK := baseInput_pos P
  set K := (P.activity.σ + 1) / (1 - P.activity.g) with hKdef
  have hne : 1 - P.activity.g ≠ 0 := by linarith
  have hKe : K * (1 - P.activity.g) = P.activity.σ + 1 := by
    rw [hKdef]; field_simp
  unfold normalizedTarget
  rw [two_pool]
  simp only [baseInput, Pi.zero_apply, mul_zero, add_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← hKdef]
  apply lt_max_of_lt_left
  rw [sub_pos, lt_div_iff₀ (by linarith)]
  nlinarith [P.activity.g_pos]

theorem base_fun : (fun i ↦ baseInput P i + ε * (0 : Fin 2 → ℝ) i) = baseInput P := by
  funext i
  simp

theorem base_nonneg (i : Fin 2) : 0 ≤ baseInput P i + ε * (0 : Fin 2 → ℝ) i := by
  fin_cases i
  · simpa [baseInput] using (baseInput_pos P).le
  · simp [baseInput]

/-- Focus on the conclusion raises its target; focus on the rival lowers it. -/
theorem focus_both_ways :
    conclusionTarget P hε hα (baseInput P) 0 blank <
        conclusionTarget P hε hα (baseInput P) (Pi.single 0 1) blank ∧
      conclusionTarget P hε hα (baseInput P) (Pi.single 1 1) blank <
        conclusionTarget P hε hα (baseInput P) 0 blank := by
  have hu : 0 ≤ baseInput P := fun i ↦ by
    have := base_nonneg P (ε := ε) i
    simpa using this
  have hσ := P.activity.σ_pos
  simp only [conclusionTarget_eq]
  rw [blank_inputs hε _ _ hu le_rfl, blank_inputs hε _ _ hu (fun i ↦ by
      fin_cases i <;> simp),
    blank_inputs hε _ _ hu (fun i ↦ by fin_cases i <;> simp)]
  have hpos := base_target_pos P (ε := ε)
  set J := fun i ↦ baseInput P i + ε * (0 : Fin 2 → ℝ) i with hJ
  have h0 : 0 ≤ J 0 := base_nonneg P 0
  have h1 : 0 ≤ J 1 := base_nonneg P 1
  have e0 : (fun i ↦ baseInput P i + ε * (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) i) =
      Function.update J 0 (J 0 + ε) := by
    funext i; fin_cases i <;> simp [hJ]
  have e1 : (fun i ↦ baseInput P i + ε * (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) i) =
      Function.update J 1 (J 1 + ε) := by
    funext i; fin_cases i <;> simp [hJ]
  rw [e0, e1]
  exact ⟨own_raise hσ h0 h1 hε hpos, rival_lower hσ P.activity.g_pos.le h0 h1 hε hpos⟩

theorem drive_valued_self (k : Fin 2) (u : ℝ) :
    Live.liveDrive ε u 0 (mindValue (valued k) k) = u + ε / 4 * Saturation.ratio u := by
  rw [Live.liveDrive_formula]
  simp only [valued, mindValue, and_true, ite_true, and_false,
    ite_false, magnitude_one, magnitude_zero, one_ne_zero]
  ring

theorem drive_valued_other {k i : Fin 2} (h : i ≠ k) (u : ℝ) :
    Live.liveDrive ε u 0 (mindValue (valued k) i) = u := by
  rw [Live.liveDrive_formula]
  simp only [valued, mindValue, h, false_and, ite_false, magnitude_zero]
  ring

theorem ratio_pos {x : ℝ} (hx : 0 < x) : 0 < Saturation.ratio x :=
  div_pos hx (by linarith)

/-- A larger value magnitude on the conclusion raises its target, through
D; the same increase on the rival lowers it. -/
theorem value_both_ways :
    conclusionTarget P hε hα (baseInput P) 0 blank <
        conclusionTarget P hε hα (baseInput P) 0 (valued 0) ∧
      conclusionTarget P hε hα (baseInput P) 0 (valued 1) <
        conclusionTarget P hε hα (baseInput P) 0 blank := by
  have hu : 0 ≤ baseInput P := fun i ↦ by
    have := base_nonneg P (ε := ε) i
    simpa using this
  have hσ := P.activity.σ_pos
  simp only [conclusionTarget_eq]
  rw [blank_inputs hε _ _ hu le_rfl, base_fun]
  have hpos := base_target_pos P (ε := ε)
  rw [base_fun] at hpos
  have h0 : 0 ≤ baseInput P 0 := hu 0
  have h1 : 0 ≤ baseInput P 1 := hu 1
  have hb0 : 0 < baseInput P 0 := baseInput_pos P
  have hb1 : baseInput P 1 = 1 := rfl
  have hr0 : 0 < ε / 4 * Saturation.ratio (baseInput P 0) :=
    mul_pos (by positivity) (ratio_pos hb0)
  have hr1 : 0 < ε / 4 * Saturation.ratio (baseInput P 1) :=
    mul_pos (by positivity) (by rw [hb1]; exact ratio_pos one_pos)
  have e (k : Fin 2) : (fun i ↦ max (Live.liveDrive ε (baseInput P i) ((0 : Fin 2 → ℝ) i)
      (mindValue (valued k) i) + ∑ j, mindRelation (valued k) i j *
        mindActivity (valued k) j) 0) =
      Function.update (baseInput P) k
        (baseInput P k + ε / 4 * Saturation.ratio (baseInput P k)) := by
    funext i
    rw [valued_sum, add_zero, Pi.zero_apply]
    by_cases h : i = k
    · subst h
      rw [drive_valued_self, Function.update_self]
      exact max_eq_left (add_nonneg (hu i)
        (mul_nonneg (by positivity) (Saturation.ratio_bounds (hu i)).1))
    · rw [drive_valued_other h, Function.update_of_ne h]
      exact max_eq_left (hu i)
  rw [e 0, e 1]
  exact ⟨own_raise hσ h0 h1 hr0 hpos, rival_lower hσ P.activity.g_pos.le h0 h1 hr1 hpos⟩

/-! ### Action-dependent returns -/

/-- One act on content `k` at time zero. -/
def oneAct (k : Fin 2) : FiniteActionHistory (Fin 2) :=
  ⟨fun i ↦ if i = 0 then (0, Sum.inl k) else emptyActionSlot (Fin 2), ⟨1, fun j hj ↦ by
    have : j ≠ 0 := by omega
    simp [this]⟩⟩

theorem oneAct_next (k : Fin 2) : RetainedClock.nextIndex (oneAct k) = 1 := by
  have he := RetainedClock.nextIndex_empty (oneAct k)
  rcases Nat.lt_or_ge (RetainedClock.nextIndex (oneAct k)) 1 with h | h
  · have h0 : RetainedClock.nextIndex (oneAct k) = 0 := by omega
    rw [h0] at he
    simp [oneAct] at he
  · rcases Nat.eq_or_lt_of_le h with h1 | h1
    · exact h1.symm
    · have := RetainedClock.nextIndex_minimal (oneAct k) h1
      simp [oneAct, emptyActionSlot] at this

theorem oneAct_mark (k : Fin 2) :
    TaskPreparations.pulseMark (1 / 24) (1 / 48) (oneAct k) = Sum.inl k := by
  unfold TaskPreparations.pulseMark TaskPreparations.lastSlot
  rw [oneAct_next]
  norm_num [oneAct]

/-- The live world's returned input after an act: `ε` on the acted content. -/
theorem actReturn_mark {p : ℝ × FiniteActionHistory (Fin 2)} {k : Fin 2}
    (hp : TaskPreparations.pulseMark (1 / 24) p.1 p.2 = Sum.inl k) (i : Fin 2) :
    Live.actReturn ε p i = if i = k then ε else 0 := by
  unfold Live.actReturn
  rw [hp]
  by_cases h : i = k
  · simp [h]
  · have hne : (Sum.inl k : Fin 2 ⊕ Unit) ≠ Sum.inl i := fun he ↦ h (Sum.inl_injective he).symm
    simp [h, hne]

/-- A return to the conclusion helps it; a return to the rival hurts it. -/
theorem return_both_ways :
    (∀ p : ℝ × FiniteActionHistory (Fin 2),
      TaskPreparations.pulseMark (1 / 24) p.1 p.2 = Sum.inl 0 →
        conclusionTarget P hε hα (baseInput P) 0 blank <
          conclusionTarget P hε hα (baseInput P + Live.actReturn ε p) 0 blank) ∧
    (∀ p : ℝ × FiniteActionHistory (Fin 2),
      TaskPreparations.pulseMark (1 / 24) p.1 p.2 = Sum.inl 1 →
        conclusionTarget P hε hα (baseInput P + Live.actReturn ε p) 0 blank <
          conclusionTarget P hε hα (baseInput P) 0 blank) ∧
    TaskPreparations.pulseMark (1 / 24) (1 / 48) (oneAct 0) = Sum.inl 0 ∧
    TaskPreparations.pulseMark (1 / 24) (1 / 48) (oneAct 1) = Sum.inl 1 := by
  have hu : 0 ≤ baseInput P := fun i ↦ by
    have := base_nonneg P (ε := ε) i
    simpa using this
  have hσ := P.activity.σ_pos
  have hpos := base_target_pos P (ε := ε)
  set J := fun i ↦ baseInput P i + ε * (0 : Fin 2 → ℝ) i with hJ
  have h0 : 0 ≤ J 0 := base_nonneg P 0
  have h1 : 0 ≤ J 1 := base_nonneg P 1
  have hret (p : ℝ × FiniteActionHistory (Fin 2)) (k : Fin 2)
      (hp : TaskPreparations.pulseMark (1 / 24) p.1 p.2 = Sum.inl k) :
      0 ≤ baseInput P + Live.actReturn ε p := fun i ↦ by
    rw [Pi.add_apply, actReturn_mark hp]
    have := hu i
    split_ifs <;> simp only [Pi.zero_apply] at this ⊢ <;> linarith
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, oneAct_mark 0, oneAct_mark 1⟩
  · simp only [conclusionTarget_eq]
    rw [blank_inputs hε _ _ hu le_rfl, blank_inputs hε _ _ (hret p 0 hp) le_rfl]
    have e : (fun i ↦ (baseInput P + Live.actReturn ε p) i + ε * (0 : Fin 2 → ℝ) i) =
        Function.update J 0 (J 0 + ε) := by
      funext i
      rw [Pi.add_apply, actReturn_mark hp]
      fin_cases i <;> simp [hJ]
    rw [e]
    exact own_raise hσ h0 h1 hε hpos
  · simp only [conclusionTarget_eq]
    rw [blank_inputs hε _ _ hu le_rfl, blank_inputs hε _ _ (hret p 1 hp) le_rfl]
    have e : (fun i ↦ (baseInput P + Live.actReturn ε p) i + ε * (0 : Fin 2 → ℝ) i) =
        Function.update J 1 (J 1 + ε) := by
      funext i
      rw [Pi.add_apply, actReturn_mark hp]
      fin_cases i <;> simp [hJ]
    rw [e]
    exact rival_lower hσ P.activity.g_pos.le h0 h1 hε hpos

/-! ### Continuing learning and its gain -/

/-- The conclusion active at one, the cue's trace at one, and the cue-to-
conclusion link at `w`; everything else zero. -/
def cued (w : ℝ) : MindState (Fin 2) 2 Unit Unit := fun c ↦
  match c with
  | .inl ij => if ij = (0, 1) then w else 0
  | .inr (.inl i) => if i = 0 then 1 else 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr il)) => if il.1 = 1 then 1 else 0

theorem cued_bracket (w : ℝ) :
    structuralBracket (Live.liveMind (N := 2) P ε α hε hα).drift 0 0 (cued w) 0 1 =
      P.β * (1 - w) := by
  have hd : Live.liveDrive ε 0 0 (mindValue (cued w) 0) = 0 := by
    rw [Live.liveDrive_formula]
    simp [Saturation.ratio]
  change (1 - P.β) * (mindTrace (cued w) 1 ()) *
      (Live.liveDrive ε 0 0 (mindValue (cued w) 0) -
        ∑ l, mindRelation (cued w) 0 l * mindActivity (cued w) l) +
    P.β * mindActivity (cued w) 0 * (mindTrace (cued w) 1 () - mindRelation (cued w) 0 1) = _
  rw [hd]
  simp [cued, mindTrace, mindRelation, mindActivity]

theorem live_gain_pos (z : Unit → Fin 2 → ℝ) (hz : 0 ≤ z () 0 + z () 1) :
    0 < (Live.liveMind (N := 2) P ε α hε hα).gain z := by
  rw [Live.live_gain_formula]
  have hr : 0 ≤ Saturation.ratio (z () 0 + z () 1) :=
    (Saturation.ratio_bounds hz).1
  have := P.m_pos
  positivity

/-- II's write from cue to conclusion is positive at a fresh link and
negative at a link above the cue's presence, at the same activities; a
larger gain enlarges whichever it is. -/
theorem learning_both_ways :
    0 < assembledDrift (Live.liveMind (N := 2) P ε α hε hα).drift 0 0 (cued 0) (.inl (0, 1)) ∧
    assembledDrift (Live.liveMind (N := 2) P ε α hε hα).drift 0 0 (cued 2) (.inl (0, 1)) < 0 ∧
    (∀ g₁ g₂ : ℝ, g₁ < g₂ →
      g₁ * structuralBracket (Live.liveMind (N := 2) P ε α hε hα).drift 0 0 (cued 0) 0 1 <
        g₂ * structuralBracket (Live.liveMind (N := 2) P ε α hε hα).drift 0 0 (cued 0) 0 1 ∧
      g₂ * structuralBracket (Live.liveMind (N := 2) P ε α hε hα).drift 0 0 (cued 2) 0 1 <
        g₁ * structuralBracket (Live.liveMind (N := 2) P ε α hε hα).drift 0 0 (cued 2) 0 1) ∧
    (Live.liveMind (N := 2) P ε α hε hα).gain 0 <
      (Live.liveMind (N := 2) P ε α hε hα).gain (fun _ _ ↦ 1) := by
  have hβ := P.β_pos
  have hg (w : ℝ) := live_gain_pos P hε hα
    (fun a b ↦ |assembledResidual (Live.liveMind (N := 2) P ε α hε hα).drift 0 (cued w) a b|)
    (add_nonneg (abs_nonneg _) (abs_nonneg _))
  refine ⟨?_, ?_, fun g₁ g₂ h ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [relation_drift_eq, cued_bracket]
    exact mul_pos (hg 0) (by linarith)
  · rw [relation_drift_eq, cued_bracket]
    exact mul_neg_of_pos_of_neg (hg 2) (by linarith)
  · rw [cued_bracket]
    nlinarith
  · rw [cued_bracket]
    nlinarith
  · rw [Live.live_gain_formula, Live.live_gain_formula]
    have := P.m_pos
    have hr : Saturation.ratio ((0 : Unit → Fin 2 → ℝ) () 0 + (0 : Unit → Fin 2 → ℝ) () 1) = 0 := by
      simp [Saturation.ratio]
    rw [hr]
    have hr2 : 0 < Saturation.ratio ((fun _ _ ↦ (1 : ℝ)) () 0 + (fun _ _ ↦ (1 : ℝ)) () 1) :=
      ratio_pos (by norm_num)
    nlinarith [mul_pos hε hr2]

/-- 06.17.9; L728. The exact bill: II's write sign criterion (LG1.2), the
gain's multiplication of the whole relation write, the strict focus-drive
increment with its complete pool, share and incoming-row changes, every III
coordinate with its own rate and residual vector, value-magnitude drive
monotonicity with independently oriented attention and output reads, and
the strict-past causal return of actual acts (any admitted mind or complete
native experiment). No universal beneficial direction: on the admitted live
family of 06.17.10 (nonconstant surprise gain, two value elements at unequal
rates, primary delivery, native focus, acts whose returns change later
input), for every parameter choice, with content 0 the conclusion and 1 its
cue or rival: a longer activity delay raises the finite read margin when the
held target is above the start and lowers it when below, crossing the bar
either way; II's cue-to-conclusion write is positive at a fresh link and
negative at a link above the cue's presence, and a larger gain enlarges it
in either sign; a larger value magnitude raises the conclusion's complete
target on the conclusion and lowers it on the rival; focus on the
conclusion raises that target and focus on the rival lowers it; an act's
returned input raises it when the act was the conclusion and lowers it when
the act was the rival, with a one-act history for each. Supplied steps:
none. -/
@[clause "06.17" 9]
theorem result_06_17_9_L728 :
    (type_of% @A695LogicPaper.native_retrieval_write_sign) ∧
    (type_of% @gain_write_change) ∧
    (type_of% @A695LogicPaper.native_attention_pulse_change) ∧
    (type_of% @A695LogicPaper.native_value_dependences) ∧
    (type_of% @A695LogicPaper.native_temporal_dependences) ∧
    (type_of% @pool_share_change) ∧
    (type_of% @Live.live_admission) ∧
    (type_of% @delay_both_ways) ∧
    (type_of% @learning_both_ways) ∧
    (type_of% @value_both_ways) ∧
    (type_of% @focus_both_ways) ∧
    (type_of% @return_both_ways) :=
  ⟨@A695LogicPaper.native_retrieval_write_sign, @gain_write_change,
    @A695LogicPaper.native_attention_pulse_change, @A695LogicPaper.native_value_dependences,
    @A695LogicPaper.native_temporal_dependences, @pool_share_change, @Live.live_admission,
    @delay_both_ways, @learning_both_ways, @value_both_ways, @focus_both_ways,
    @return_both_ways⟩

end
end MindFormal.A728ReadRepairs
