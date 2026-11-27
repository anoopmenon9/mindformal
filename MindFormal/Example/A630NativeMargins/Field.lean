import MindFormal.Example.A630NativeMargins.Reference

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins.Learning
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology BigOperators

/-- This is an open smooth branch of the complete native field, not a
replacement model. The physical trace condition supplies its canonical gradient. -/
theorem field_eq (γ ε : ℝ) (negative : Bool) (s : State)
    (hp : 0 ≤ mindTrace s 0 ()) (hr : 1 / 3 < raw negative s) :
    assembledDrift (mind γ ε).drift (fun _ ↦ input negative) 0 s =
      smoothField γ negative s := by
  have hdc : (mind γ ε).drift.presenceDerivative (mindTrace s 0) () = 1 := by
    change canonicalPresenceGradient (fun r : Unit → ℝ ↦ r ()) (mindTrace s 0) () = 1
    unfold canonicalPresenceGradient
    rw [learned_presence_derivative _ (by intro l; cases l; exact hp)]
    simp
  have hI : assembledInputs (mind γ ε).drift (fun _ ↦ input negative) 0 s =
      fun _ ↦ raw negative s := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    dsimp only [assembledInputs, mind, EquationInstance.drift, learnedInstance,
      baseInstance, oneContentDriftData, rawInput, Pi.zero_apply]
    change max (input negative + 0 + mindTrace s 0 () +
      ∑ j : Fin 1, mindRelation s 0 j * mindActivity s j) 0 = raw negative s
    simp only [Fin.sum_univ_one]
    have he : input negative + mindTrace s 0 () + mindRelation s 0 0 * mindActivity s 0 =
        raw negative s := by unfold raw; ring
    rw [add_zero, he, max_eq_left (by linarith)]
  have ht : normalizedTarget 1 (1/4) (fun _ : Fin 1 ↦ raw negative s) 0 =
      raw negative s/(1+raw negative s)-1/4 := by
    simp only [normalizedTarget, pool, Fin.sum_univ_one]
    apply max_eq_left
    have hd : 0 < 1+raw negative s := by linarith
    have hh : 1/4 ≤ raw negative s/(1+raw negative s) := by
      apply (le_div_iff₀ hd).mpr
      linarith
    linarith
  funext c
  rcases c with ij | (i | (iba | il))
  · obtain ⟨i,j⟩ := ij
    have hi : i=0 := Subsingleton.elim _ _
    have hj : j=0 := Subsingleton.elim _ _
    subst i; subst j
    norm_num [assembledDrift, mind, EquationInstance.drift, learnedInstance,
      baseInstance, oneContentDriftData, smoothField, Fin.sum_univ_one]
    ring
  · have hi : i=0 := Subsingleton.elim _ _
    subst i
    change (1:ℝ)*(normalizedTarget 1 (1/4)
      (assembledInputs (mind γ ε).drift (fun _ ↦ input negative) 0 s) 0 - mindActivity s 0) = _
    rw [hI, ht]
    simp [smoothField]
  · obtain ⟨i,b,a⟩ := iba
    have hi : i=0 := Subsingleton.elim _ _
    have hb : b=0 := Subsingleton.elim _ _
    subst i; subst b; cases a
    change mindTrace s 0 () * 1 * assembledResidual (mind γ ε).drift
      (fun _ ↦ input negative) s () 0 = _
    have he : assembledResidual (mind γ ε).drift (fun _ ↦ input negative) s () 0 =
        input negative + (mindActivity s 0-2*mindTrace s 0 ()) * mindValue s 0 0 () := by
      simp only [assembledResidual, assembledPresenceRate,
        Fintype.sum_unique]
      change input negative + ((mind γ ε).drift.presenceDerivative (mindTrace s 0) () *
        1 * (mindActivity s 0-mindTrace s 0 ()) - mindTrace s 0 ()/1) *
          mindValue s 0 0 () = _
      rw [hdc]
      ring
    rw [he]
    simp only [smoothField, mul_one]
  · obtain ⟨i,l⟩ := il
    have hi : i=0 := Subsingleton.elim _ _
    subst i; cases l
    change (1:ℝ)*(mindActivity s 0-mindTrace s 0 ()) = _
    simp [smoothField]

/-- All derivatives used below are taken in this open native branch. -/
theorem smoothField_contDiffOn (γ : ℝ) (negative : Bool) (n : ℕ) :
    ContDiffOn ℝ n (smoothField γ negative) {s | 1/3 < raw negative s} := by
  apply contDiffOn_pi.mpr
  intro c
  rcases c with _ | (_ | (_ | _))
  · simp only [smoothField, raw, mindActivity, mindRelation, mindTrace]
    fun_prop
  · have hn : ContDiffOn ℝ n (raw negative) {s | 1/3 < raw negative s} := by
      exact (show ContDiff ℝ n (fun s : State ↦ input negative +
        s (.inl (0,0)) * s (.inr (.inl 0)) + s (.inr (.inr (.inr (0,()))))) by
          fun_prop).contDiffOn
    have hd := hn.div (contDiffOn_const.add hn) (fun s hs ↦
      ne_of_gt (show 0 < 1+raw negative s by change 1/3 < raw negative s at hs; linarith))
    exact (hd.sub contDiffOn_const).sub (by unfold mindActivity; fun_prop)
  · simp only [smoothField, raw, mindActivity, mindRelation, mindTrace, mindValue]
    fun_prop
  · simp only [smoothField, raw, mindActivity, mindRelation, mindTrace]
    fun_prop

end
end MindFormal.A630NativeMargins.Learning
