import MindFormal.Chapters.Ch17.ConstantReadout
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ConstantReadout
noncomputable section
open MeasureTheory Set
open scoped NNReal BigOperators

/-- The original native schedule, at every release within the horizon. -/
theorem constant_schedule {H pause : ℝ} {guard score : ℝ → Fin 2 → ℝ}
    (S : NativeSchedule guard score H pause)
    (hg : ∀ t i, guard t i = 1 - 1 / 2)
    (hs : ∀ t i, score t i = 1) (hp : pause = 1)
    (j : ℕ) (hj : (j : ℝ) ≤ H) :
    S.release j = j ∧ (S.search j).event = some ((j : ℝ), 0) := by
  have immediate (k : ℕ) (hk : S.release k ≤ H) :
      (S.search k).event = some (S.release k, 0) := by
    apply (native_release_iff (S.search k) hk 0).mpr
    simp only [hg, hs]
    exact ⟨by norm_num, fun _ _ ↦ le_rfl, fun i _ _ ↦ Fin.zero_le i⟩
  induction j with
  | zero =>
    refine ⟨by simpa using S.initial_release, ?_⟩
    have h0 : 0 ≤ H := by simpa using hj
    simpa only [S.initial_release, Nat.cast_zero] using
      immediate 0 (S.initial_release.trans_le h0)
  | succ j ih =>
    have hj' : (j : ℝ) ≤ H := by exact le_trans (by exact_mod_cast Nat.le_succ j) hj
    have hi := ih hj'
    have hr : S.release (j + 1) = (j + 1 : ℕ) := by
      rw [S.next_release j j 0 hi.2, hp]
      simp
    refine ⟨hr, ?_⟩
    simpa only [hr] using immediate (j + 1) (hr.trans_le hj)

/-- Every recorded mark has label zero, including searches whose release is beyond H. -/
theorem constant_mark {H pause : ℝ} {guard score : ℝ → Fin 2 → ℝ}
    (S : NativeSchedule guard score H pause)
    (hg : ∀ t i, guard t i = 1 - 1 / 2)
    (hs : ∀ t i, score t i = 1) {j : ℕ} {t : ℝ} {i : Fin 2}
    (he : (S.search j).event = some (t, i)) : i = 0 := by
  apply le_antisymm
  · exact (S.search j).priority t i he 0 (by rw [hg]; norm_num) (by rw [hs, hs])
  · exact Fin.zero_le i

/-- Applying the shape to the existing physical history changes no run interface. -/
theorem records {Ω : Type*} [MeasurableSpace Ω]
    (E : StateExperiment Ω 2 2 Unit Unit Unit) (hI : E.mind = mind)
    (ω : Ω) (H : ℝ≥0) (j : ℕ) (hj : (j : ℝ) ≤ H) :
    E.supportRecord H false j ω = ((j : ℝ), Sum.inl 0) := by
  have hreads : (E.supportHistory ω).reads = mind.reads := by
    change E.mind.reads = mind.reads
    rw [hI]
  have hpause : (E.supportHistory ω).pause false = 1 := by
    change E.mind.pause false = 1
    rw [hI]
    norm_num [mind, RationalMind.toInstance, data]
  apply (E.support_record_event_iff H false j ω j 0).mpr
  exact (constant_schedule ((E.supportHistory ω).native H false)
    (by intro t i; norm_num [hreads, PhysicalNativeReads.guards, mind,
      RationalMind.toInstance, data])
    (by intro t i; simp [hreads, PhysicalNativeReads.scores, mind]) hpause j hj).2

theorem no_other_label {Ω : Type*} [MeasurableSpace Ω]
    (E : StateExperiment Ω 2 2 Unit Unit Unit) (hI : E.mind = mind)
    (ω : Ω) (H : ℝ≥0) (j : ℕ) (t : ℝ) :
    E.supportRecord H false j ω ≠ (t, Sum.inl 1) := by
  intro he
  have hreads : (E.supportHistory ω).reads = mind.reads := by
    change E.mind.reads = mind.reads
    rw [hI]
  have hn := (E.support_record_event_iff H false j ω t 1).mp he
  have hz : (1 : Fin 2) = 0 := constant_mark ((E.supportHistory ω).native H false)
    (by intro t i; norm_num [hreads, PhysicalNativeReads.guards, mind,
      RationalMind.toInstance, data])
    (by intro t i; simp [hreads, PhysicalNativeReads.scores, mind]) hn
  exact (by decide : (1 : Fin 2) ≠ 0) hz

/-- All finite populations, all preparations, every path and every released slot.
The stronger arbitrary-index version needs no unused finiteness premise. -/
theorem population {A Ω : Type*} [MeasurableSpace Ω]
    (E : A → StateExperiment Ω 2 2 Unit Unit Unit) (hI : ∀ a, (E a).mind = mind) :
    ∀ a ω (H : ℝ≥0) (j : ℕ), (j : ℝ) ≤ (H : ℝ) →
      (E a).supportRecord H false j ω = ((j : ℝ), Sum.inl 0) :=
  fun a ω H j hj ↦ records (E a) (hI a) ω H j hj

def played : Fin 2 → ℝ := fun a ↦ if a = 0 then 1 else 0
def payoff : Fin 2 → ℝ := fun a ↦ if a = 1 then 1 else 0

theorem played_probability : FiniteDecision.Probability played := by
  constructor
  · intro a; unfold played; split_ifs <;> norm_num
  · simp [played]

theorem not_best_reply : ¬ FiniteDecision.BestReply played payoff := by
  intro h
  have hb := (FiniteDecision.bestReply_iff played payoff).mp h 1
  norm_num [FiniteDecision.mean, played, payoff, Fin.sum_univ_two] at hb

/-- Actual native mark law at every released slot. It is independent of
the elapsed experience, entering state and arbitrary causal returned input. -/
theorem native_law {Ω : Type*} [MeasurableSpace Ω]
    (E : StateExperiment Ω 2 2 Unit Unit Unit) (hI : E.mind = mind)
    (H : ℝ≥0) (j : ℕ) (hj : (j : ℝ) ≤ H) :
    E.ground.μ.map (fun ω ↦ (E.supportRecord H false j ω).2) =
      Measure.dirac (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Unit) := by
  have := E.ground.probability
  have hf : (fun ω ↦ (E.supportRecord H false j ω).2) =
      fun _ ↦ (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Unit) := by
    funext ω
    rw [records E hI ω H j hj]
  rw [hf]
  simp

theorem population_payoff {A : Type*} [DecidableEq A] (a : A) :
    (fun (b : A) (s : A → Fin 2) ↦ payoff (s b)) a (Function.update (fun _ ↦ 0) a 1) >
      (fun (b : A) (s : A → Fin 2) ↦ payoff (s b)) a (fun _ ↦ 0) := by
  classical
  simp [payoff]

/-- Nonnegative awareness/attention guards make every focus search immediate.
The selected label may vary with the live activities. -/
theorem qualifying_schedule {N : ℕ} [NeZero N] {H pause : ℝ}
    {guard score : ℝ → Fin N → ℝ} (S : NativeSchedule guard score H pause)
    (hg : ∀ t i, 0 ≤ guard t i) (hp : pause = 1)
    (j : ℕ) (hj : (j : ℝ) ≤ H) :
    S.release j = j ∧ ∃ i, (S.search j).event = some ((j : ℝ), i) := by
  have immediate (k : ℕ) (hk : S.release k ≤ H) :
      ∃ i, (S.search k).event = some (S.release k, i) := by
    obtain ⟨t, i, he, ht⟩ := native_qualified_by (S.search k) ⟨le_rfl, hk⟩ 0 (hg _ 0)
    have ht' := (S.search k).attained t i he
    have htr : t = S.release k := le_antisymm ht ht'.1
    exact ⟨i, by simpa [htr] using he⟩
  induction j with
  | zero =>
    have h0 : 0 ≤ H := by simpa using hj
    refine ⟨by simpa using S.initial_release, ?_⟩
    simpa only [S.initial_release, Nat.cast_zero] using
      immediate 0 (S.initial_release.trans_le h0)
  | succ j ih =>
    obtain ⟨_, i, hi⟩ := ih (le_trans (by exact_mod_cast Nat.le_succ j) hj)
    have hr : S.release (j + 1) = ((j + 1 : ℕ) : ℝ) := by
      rw [S.next_release j j i hi, hp]
      simp
    exact ⟨hr, by simpa only [hr] using immediate (j + 1) (hr.trans_le hj)⟩

theorem focus_records {Ω : Type*} [MeasurableSpace Ω]
    (E : StateExperiment Ω 2 2 Unit Unit Unit) (hI : E.mind = mind)
    (ω : Ω) (H : ℝ≥0) (j : ℕ) (hj : (j : ℝ) ≤ H) :
    ∃ i, E.supportRecord H true j ω = ((j : ℝ), Sum.inl i) := by
  have hreads : (E.supportHistory ω).reads = mind.reads := by
    change E.mind.reads = mind.reads
    rw [hI]
  have hpause : (E.supportHistory ω).pause true = 1 := by
    change E.mind.pause true = 1
    rw [hI]
    norm_num [mind, RationalMind.toInstance, data]
  have hg (t : ℝ) (i : Fin 2) :
      0 ≤ (E.supportHistory ω).reads.guards true ((E.supportHistory ω).realPath t) i := by
    have hx := ((E.supportHistory ω).realPath t).property.1 i
    simpa [hreads, PhysicalNativeReads.guards, physicalReadState, mind,
      RationalMind.toInstance, RationalMind.readMap, linearRead, data] using hx
  obtain ⟨_, i, hi⟩ := qualifying_schedule ((E.supportHistory ω).native H true) hg hpause j hj
  exact ⟨i, (E.support_record_event_iff H true j ω j i).mpr hi⟩

/-- The native law is already constant at every released slot, although its
underlying values, relations, gain, focus and innovations remain live. -/
theorem obstruction {A Ω : Type*} [DecidableEq A] [MeasurableSpace Ω]
    (E : A → StateExperiment Ω 2 2 Unit Unit Unit) (hI : ∀ a, (E a).mind = mind) :
    InstanceAdmission mind ∧
    mind.gain 0 < mind.gain (fun _ _ ↦ 1) ∧
    (∀ a ω (H : ℝ≥0) (j : ℕ), (j : ℝ) ≤ (H : ℝ) →
      (E a).supportRecord H false j ω = ((j : ℝ), Sum.inl 0)) ∧
    (∀ a ω (H : ℝ≥0) (j : ℕ), (j : ℝ) ≤ (H : ℝ) →
      ∃ i, (E a).supportRecord H true j ω = ((j : ℝ), Sum.inl i)) ∧
    (∀ a ω H j t, (E a).supportRecord H false j ω ≠ (t, Sum.inl 1)) ∧
    ¬ FiniteDecision.BestReply played payoff ∧
    (∀ a : A, payoff (Function.update (fun _ : A ↦ (0 : Fin 2)) a 1 a) >
      payoff ((fun _ : A ↦ (0 : Fin 2)) a)) := by
  exact ⟨admission, gain_nonconstant, population E hI,
    fun a ω H j hj ↦ focus_records (E a) (hI a) ω H j hj,
    fun a ω H j t ↦ no_other_label (E a) (hI a) ω H j t,
    not_best_reply, population_payoff⟩

end
end MindFormal.ConstantReadout
