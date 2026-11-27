import MindFormal.Example.TaskPreparations.Tables
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.LeadConfidence
noncomputable section
open Set
open scoped NNReal BigOperators

/-- A source-compatible bounded nonlinear drive and surprise gain, reusing
the admitted saturation primitives. All positive coefficients remain free;
the full two-kind value vector is an argument of both functions. -/
def nonlinearMind {N : ℕ} {J : Type} (D : RationalMind N 2 Unit Unit J)
    (hD : D.Admissible) (ε m s : ℝ) :=
  { D.toInstance hD s with
    drive := PageFamily.drive ε
    gain := PageFamily.gain m }

theorem nonlinear_regular {N : ℕ} {J : Type} [Finite J]
    (D : RationalMind N 2 Unit Unit J) (hD : D.Admissible)
    {ε m s : ℝ} (hε : 0 < ε) (hm : 0 < m) (hs : 0 < s) :
    PresenceIndependentRegularity (nonlinearMind D hD ε m s).drift := by
  let := Fintype.ofFinite J
  have h := (D.admission hD hs).regular
  refine { h with
    drive := fun q _ ↦ PageFamily.drive_branch_regular ε q
    gain := PageFamily.gain_regular m
    drive_growth := ?_
    gain_bound := ?_ }
  · refine ⟨1+3*ε,by linarith,fun u hu q hq v ↦ ?_⟩
    have hb := PageFamily.drive_bounds hε.le hu hq v
    change |PageFamily.drive ε u q v| ≤ _
    rw [abs_of_nonneg (hu.trans hb.1)]
    nlinarith [norm_nonneg v]
  · refine ⟨2*m,by positivity,fun z hz ↦ ?_⟩
    have hb := PageFamily.gain_bounds hm z hz
    change |PageFamily.gain m z| ≤ _
    rw [abs_of_pos (hm.trans_le hb.1)]
    exact hb.2.le

/-- Complete admission is derived at every positive auxiliary parameter,
including arbitrary admissible correlated constant loading tables. -/
theorem nonlinear_admission {N : ℕ} {J : Type} [Fintype J]
    (D : RationalMind N 2 Unit Unit J) (hD : D.Admissible)
    {ε m s : ℝ} (hε : 0 < ε) (hm : 0 < m) (hs : 0 < s) :
    InstanceAdmission (nonlinearMind D hD ε m s) := by
  have h := D.admission hD hs
  refine { h with
    regular := nonlinear_regular D hD hε hm hs
    drive_bounded_lipschitz := PageFamily.drive_regular ε
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (PageFamily.drive_bounds hε.le hu hq v).1
    drive_input_monotone := fun q _ v ↦ PageFamily.drive_input_mono hε.le q v
    drive_attended := ?_
    drive_magnitude_monotone := fun u hu q _ v w h ↦ PageFamily.drive_magnitude_mono hε.le hu q v w h
    drive_magnitude_bounded := ?_
    drive_zero := ?_
    gain_positive := fun z hz ↦ hm.trans_le (PageFamily.gain_bounds hm z hz).1
    gain_monotone := PageFamily.gain_mono hm.le }
  · intro u _ v
    have hh := PageFamily.drive_focus ε u 0 1 v
    change PageFamily.drive ε u 0 v < PageFamily.drive ε u 1 v
    linarith
  · intro u hu q hq v b t
    have hall (w : PageFamily.Values) : |PageFamily.drive ε u q w| ≤ u+3*ε := by
      have hb := PageFamily.drive_bounds hε.le hu hq w
      exact abs_le.mpr ⟨by linarith [hb.1],hb.2⟩
    exact ⟨u+3*ε,fun _ ↦ hall _⟩
  · intro v
    simp [nonlinearMind,PageFamily.drive_zero_input]

abbrev LC := CoordinateIndex (Fin 6) 2 Unit Unit

/-- The two answers share one positive contrast source. Every relation,
every value element and every nonanswer activity has its own positive source;
the auxiliary parameter can decrease without reducing the contrast loading. -/
def loading (υ ρ : ℚ) (c j : LC) : ℚ :=
  match c with
  | .inr (.inr (.inr _)) => 0
  | .inr (.inl i) => if i=0 then (if j=.inr (.inl 0) then υ else 0)
      else if i=1 then (if j=.inr (.inl 0) then -υ else 0)
      else if j=c then ρ else 0
  | _ => if j=c then ρ else 0

/-- Six contents: answers 0,1; seen-answer and rating-prompt ports 2,3;
primary ports 4,5. The original rational-data interface supplies all banks,
rates, native clocks and the activity-only reads. -/
def table (υ ρ : ℚ) : RationalMind 6 2 Unit Unit LC :=
  { TaskPreparations.data 4 (fun _ _ ↦ ρ) 0
      (fun i ↦ if i=0 ∨ i=1 then 3/10 else 0) 0 ρ (2*ρ) (2/5) 1
      (fun i ↦ i==0 || i==1 || i==3) with
    σ := 1
    g := 1/20
    presence := fun _ ↦ ρ
    residue := fun _ ↦ ρ
    rate := fun _ ↦ 1
    delivery := fun b i ↦ if i=(if b=0 then 4 else 5) then 1 else 0
    attentionValue := 0
    outputValue := 0
    awarenessBar := 0
    loading := loading υ ρ }

theorem table_admissible {υ ρ : ℚ} (hυ : 0 < υ) (hρ : 0 < ρ) :
    (table υ ρ).Admissible := by
  have h := TaskPreparations.data_admissible 4 (fun _ _ ↦ ρ) 0
    (fun i ↦ if i=0 ∨ i=1 then 3/10 else 0) 0 ρ (2*ρ) (2/5) 1
    (fun i ↦ i==0 || i==1 || i==3) hρ (by positivity) (by norm_num)
  refine { h with
    σ_pos := by norm_num [table]
    g_pos := by norm_num [table]
    g_lt_one := by norm_num [table]
    presence_nonneg := fun _ ↦ hρ.le
    rate_pos := by norm_num [table]
    rate_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    delivery_nonneg := ?_
    awareness_nonneg := by norm_num [table]
    activity_noise := ?_
    relation_noise := ?_
    value_noise := ?_
    trace_noise := by simp [table,loading] }
  · intro b i
    dsimp [table]
    split_ifs <;> norm_num
  · intro i
    by_cases h0 : i=0
    · exact ⟨.inr (.inl 0),by simp [table,loading,h0,hυ.ne']⟩
    · by_cases h1 : i=1
      · exact ⟨.inr (.inl 0),by simp [table,loading,h1,hυ.ne']⟩
      · exact ⟨.inr (.inl i),by simp [table,loading,h0,h1,hρ.ne']⟩
  · intro i j
    exact ⟨.inl (i,j),by simp [table,loading,hρ.ne']⟩
  · intro i t
    exact ⟨0,.inr (.inr (.inl (i,0,t))),by simp [table,loading,hρ.ne']⟩

end
end MindFormal.LeadConfidence
