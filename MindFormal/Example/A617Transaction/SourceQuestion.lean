import MindFormal.Example.A617Transaction.SourceFamily
import MindFormal.Run.A617Transaction.SourceQuery
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A617Transaction.Source
noncomputable section
open Set MeasureTheory OmissionTests
open scoped NNReal BigOperators

/-- A familiar question cue, with no direct command to either source
output and no external delivery on the event's primary channel. -/
def question (Q : ℝ) (i : Fin 6) : ℝ := if i=2 then Q else 0

theorem question_bounds {Q : ℝ} (hQ : 0 ≤ Q) (i : Fin 6) :
    0 ≤ question Q i ∧ question Q i ≤ Q := by
  unfold question
  split_ifs
  · exact ⟨hQ,le_rfl⟩
  · exact ⟨le_rfl,hQ⟩

theorem question_not_presented (Q : ℝ) : question Q 5=0 ∧ question Q 0=0 ∧ question Q 1=0 := by
  norm_num [question]

variable {ν lam : ℚ} (hν : 0 < ν) (hlam : 0 < lam) (ε : ℝ) (hε : 0 < ε)

def questionBackground (s : MindState (Fin 6) 1 Unit Unit) (i : Fin 6) : ℝ :=
  tc7Residue ε (mindTrace s i ())+∑ j,mindRelation s i j*mindActivity s j

theorem question_raw (noise Q : ℝ) (q : Fin 6 → ℝ)
    (s : MindState (Fin 6) 1 Unit Unit) (i : Fin 6) :
    corridorRaw (mind hν hlam ε hε noise).drift (question Q) q s i=
      question Q i+(1/1000:ℝ)*q i+questionBackground ε s i := by
  simp only [corridorRaw,rawInput,questionBackground,mind,tc7Instance,tc7Data,omissionData,
    RationalMind.toInstance,EquationInstance.drift,Rat.cast_one,one_mul,Rat.cast_div,Rat.cast_ofNat]
  ring

/-- A complete coefficient check for the common question: the cue's
large positive external drive dominates the context's full residue and
relation sum in the SAME normalization pool. Neither source output
receives external input. The target suppression is a conclusion. -/
theorem question_context_target_zero (noise A : ℝ) (hA : 0 ≤ A)
    (q : Fin 6 → ℝ) (hq : ∀ i,q i ∈ ({0,1}:Set ℝ))
    (s : MindState (Fin 6) 1 Unit Unit)
    (hc : questionBackground ε s 3 ≤ A) (hqcue : -A ≤ questionBackground ε s 2) :
    normalizedTarget 1 (1/100)
      (assembledInputs (mind hν hlam ε hε noise).drift
        (question (102*(A+1))) q s) 3=0 := by
  let J := assembledInputs (mind hν hlam ε hε noise).drift (question (102*(A+1))) q s
  have he (i : Fin 6) : J i=ε*max
      (question (102*(A+1)) i+(1/1000:ℝ)*q i+questionBackground ε s i) 0 := by
    change (scaledPositivePart ε hε).ψ
      (corridorRaw (mind hν hlam ε hε noise).drift (question (102*(A+1))) q s i)=_
    rw [question_raw]
    rfl
  have hq0 (i : Fin 6) : 0 ≤ q i ∧ q i ≤ 1 := by
    have h := hq i
    simp only [mem_insert_iff,mem_singleton_iff] at h
    rcases h with h | h <;> rw [h] <;> norm_num
  have hn (i : Fin 6) : 0 ≤ J i := by rw [he]; positivity
  have hcontext : J 3 ≤ ε*(A+1/1000) := by
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hε.le
    apply max_le
    · norm_num only [question,Fin.reduceEq,ite_false]
      linarith [(hq0 3).2]
    · positivity
  have hcue : ε*(102*(A+1)-A) ≤ J 2 := by
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hε.le
    apply le_trans _ (le_max_left _ _)
    norm_num only [question,ite_true]
    linarith [(hq0 2).1]
  apply query_normalized_zero J 2 3 (A:=ε*(A+1/1000)) (B:=ε*(102*(A+1)-A))
    (by norm_num) (by norm_num) hn hcontext hcue
  nlinarith [mul_nonneg hε.le hA]

/-- Substitution into the actual I and IV, including all current rows,
residue, native focus, original innovations and the whole pool. -/
theorem native_question_context_suppression (noise : ℝ)
    (R : PhysicalGlobalData 6 1 Unit Unit) (hdata : R.data=(mind hν hlam ε hε noise).drift)
    {S H A b : ℝ} (hS : 0 ≤ S) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hu : ∀ t ∈ Icc 0 H,R.input (S+t)=question (102*(A+1)))
    (hc : ∀ t ∈ Icc 0 H,questionBackground ε (R.state (S+t)) 3 ≤ A)
    (hqcue : ∀ t ∈ Icc 0 H,-A ≤ questionBackground ε (R.state (S+t)) 2)
    (hn : ∀ t ∈ Icc 0 (S+H),|R.driver t.toNNReal (.inr (.inl 3))| ≤ b) :
    ∀ t ∈ Icc 0 H,
      mindActivity (R.state (S+t)) 3 ≤ Real.exp (-R.data.activity.ν*t)*mindActivity (R.state S) 3+4*b ∧
      (Real.exp (-R.data.activity.ν*t)*mindActivity (R.state S) 3+4*b < R.reads.awarenessBar →
        R.reads.guards true (R.realPath (S+t)) 3 < 0) := by
  have ht : ∀ t ∈ Icc 0 H,R.target 3 (S+t) ≤ 0 := by
    intro t ht
    unfold PhysicalGlobalData.target
    rw [hdata,hu t ht]
    have hσ : (mind hν hlam ε hε noise).drift.activity.σ=(1:ℝ) := by
      norm_num [mind,tc7Instance,tc7Data,omissionData,RationalMind.toInstance,EquationInstance.drift]
    have hg : (mind hν hlam ε hε noise).drift.activity.g=(1/100:ℝ) := by
      norm_num [mind,tc7Instance,tc7Data,omissionData,RationalMind.toInstance,EquationInstance.drift]
    rw [hσ,hg]
    rw [question_context_target_zero hν hlam ε hε noise A hA
      _ (fun i ↦ R.pulse_mem (S+t) i) _ (hc t ht) (hqcue t ht)]
  simpa only [mul_zero,add_zero] using native_context_window_suppression R 3 hS hb ht hn

end
end MindFormal.A617Transaction.Source
