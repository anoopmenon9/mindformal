import MindFormal.Example.A617Judgment.FiveWorld
import MindFormal.Equations.NativeCompletion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Native J15 acts are derived from the moving path and original V gates.
No deterministic act history is an input to the source experiment. -/
namespace MindFormal.A617Judgment.FiveContent
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem action_at_release (path : ℝ → PhysicalState 5 2 Unit Unit)
    {r H : ℝ} (S : NativeSearch (fun t ↦ mind.reads.guards false (path t))
      (fun t ↦ mind.reads.scores false (path t)) r H) (hr : r ≤ H) :
    S.event = some (r,4) := by
  apply (native_release_iff S hr 4).mpr
  have only (j : Fin 5) (hj : 0 ≤ mind.reads.guards false (path r) j) : j=4 := by
    by_contra hne
    exact (not_lt.mpr hj) ((action_guards (path r)).2 j hne)
  exact ⟨(action_guards (path r)).1,
    fun j hj ↦ by rw [only j hj],fun j hj _ ↦ by rw [only j hj]⟩

theorem focus_at_release (path : ℝ → PhysicalState 5 2 Unit Unit)
    {r H : ℝ} (S : NativeSearch (fun t ↦ mind.reads.guards true (path t))
      (fun t ↦ mind.reads.scores true (path t)) r H) (hr : r ≤ H) :
    ∃ i, S.event = some (r,i) := by
  obtain ⟨t,i,he,ht⟩ := native_qualified_by S ⟨le_rfl,hr⟩ 0
    (focus_guards (path r) 0)
  have htr : t=r := le_antisymm ht (S.attained t i he).1
  subst t
  exact ⟨i,he⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The actual first three output records are at 0, 1/4, 1/2 with the
original release rule, on every draw of the constructed experiment. -/
theorem act_calendar (G : EquationGround Ω Noise) (hG : CompletedEquationGround G)
    (ω : Ω) :
    (experiment G hG).supportRecord (1/2) false 0 ω = (0,Sum.inl 4) ∧
    (experiment G hG).supportRecord (1/2) false 1 ω = (1/4,Sum.inl 4) ∧
    (experiment G hG).supportRecord (1/2) false 2 ω = (1/2,Sum.inl 4) := by
  let E := experiment G hG
  let R := E.supportHistory ω
  let S := R.native (1/2) false
  have he (k : ℕ) (hr : S.release k ≤ 1/2) :
      (S.search k).event = some (S.release k,4) :=
    action_at_release R.realPath (S.search k) hr
  have hp : R.pause false = 1/4 := by
    change ((data.pause false : ℚ) : ℝ) = 1/4
    norm_num [data]
  have h0 : S.release 0 = 0 := S.initial_release
  have e0 : (S.search 0).event = some (0,4) := by
    simpa only [h0] using he 0 (by rw [h0]; norm_num)
  have h1 : S.release 1 = 1/4 := by
    have h := S.next_release 0 0 4 e0
    simpa only [hp, zero_add] using h
  have e1 : (S.search 1).event = some (1/4,4) := by
    simpa only [h1] using he 1 (by rw [h1]; norm_num)
  have h2 : S.release 2 = 1/2 := by
    have h := S.next_release 1 (1/4) 4 e1
    have hadd : (1/4 : ℝ) + R.pause false = 1/2 := by rw [hp]; norm_num
    exact h.trans hadd
  have e2 : (S.search 2).event = some (1/2,4) := by
    simpa only [h2] using he 2 (by rw [h2])
  constructor
  · rw [E.support_record_eq (1/2) false 0 ω]
    rw [show ((1/2 : ℝ≥0) : ℝ) = (1/2 : ℝ) by norm_num, e0]
    rfl
  constructor
  · rw [E.support_record_eq (1/2) false 1 ω]
    rw [show ((1/2 : ℝ≥0) : ℝ) = (1/2 : ℝ) by norm_num, e1]
    rfl
  · rw [E.support_record_eq (1/2) false 2 ω]
    rw [show ((1/2 : ℝ≥0) : ℝ) = (1/2 : ℝ) by norm_num, e2]
    rfl

/-- Native IV selects at all three releases. The selected label is allowed
 to depend on the full noisy state, as the printed J15 example requires. -/
theorem focus_calendar (G : EquationGround Ω Noise) (hG : CompletedEquationGround G)
    (ω : Ω) (k : ℕ) (hk : k ≤ 2) :
    ∃ i, (experiment G hG).supportRecord (1/2) true k ω =
      ((k : ℝ)/5,Sum.inl i) := by
  let E := experiment G hG
  let R := E.supportHistory ω
  let S := R.native (1/2) true
  have hp : R.pause true = 1/5 := by
    change ((data.pause true : ℚ) : ℝ) = 1/5
    norm_num [data]
  have hr : ∀ k : ℕ, k ≤ 2 → S.release k = (k:ℝ)/5 := by
    intro j
    induction j with
    | zero => intro _; simpa using S.initial_release
    | succ j ih =>
      intro hj
      have hj2 : j ≤ 2 := by omega
      have hj1 : (j:ℝ) ≤ 1 := by exact_mod_cast (show j ≤ 1 by omega)
      obtain ⟨i,he⟩ := focus_at_release R.realPath (S.search j)
        (by rw [ih hj2]; linarith)
      have hnext := S.next_release j (S.release j) i he
      calc
        S.release (j+1) = S.release j + R.pause true := hnext
        _ = ((j+1:ℕ):ℝ)/5 := by rw [ih hj2,hp]; push_cast; ring
  obtain ⟨i,he⟩ := focus_at_release R.realPath (S.search k)
    (by
      rw [hr k hk]
      have h : (k:ℝ) ≤ 2 := by exact_mod_cast hk
      linarith)
  refine ⟨i,?_⟩
  rw [E.support_record_eq (1/2) true k ω]
  rw [show ((1/2:ℝ≥0):ℝ) = (1/2:ℝ) by norm_num,he,hr k hk]
  rfl

end
end MindFormal.A617Judgment.FiveContent
