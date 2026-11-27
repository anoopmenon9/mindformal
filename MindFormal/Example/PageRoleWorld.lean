import MindFormal.Example.PageRoleDisplay
set_option linter.style.header false

/-! The concrete causal page, using the existing finite-menu constructor. -/
namespace MindFormal.PageRole
noncomputable section
open Set MeasureTheory PageFamily RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def chooseActive (v : Fin 17 → Bool) : Option (Fin 17) :=
  if h : ∃ k, v k = true then some (Classical.choose h) else none

def active (t : ℝ) : Option (Fin 17) :=
  chooseActive (fun k ↦ decide (t ∈ Ioc (pulseStart k) (pulseEnd k)))

theorem active_spec (t : ℝ) :
    (∀ k, active t = some k → t ∈ Ioc (pulseStart k) (pulseEnd k)) ∧
    (active t = none → ∀ k, t ∉ Ioc (pulseStart k) (pulseEnd k)) := by
  unfold active chooseActive
  split_ifs with h
  · obtain hh := Classical.choose_spec h
    simp only [decide_eq_true_eq] at hh
    constructor
    · intro k hk
      rw [← Option.some.inj hk]
      exact of_decide_eq_true (Classical.choose_spec h)
    · simp
  · simpa using h

theorem active_measurable : Measurable active := by
  apply (measurable_of_finite chooseActive).comp
  apply Measurable.of_eval
  intro k
  have he : (fun t : ℝ ↦ decide (t ∈ Ioc (pulseStart k) (pulseEnd k))) =
      (fun t ↦ if t ∈ Ioc (pulseStart k) (pulseEnd k) then true else false) := by
    funext t
    split_ifs <;> simp_all
  rw [he]
  exact measurable_const.ite measurableSet_Ioc measurable_const

/-- The last occupied original slot determines the bounded role return. -/
def lastRequest (h : FiniteActionHistory (Fin 11)) : Option (Fin 11) :=
  if nextIndex h = 0 then none else
    match (h.val (nextIndex h - 1)).2 with
    | Sum.inl i => some i
    | Sum.inr _ => none

theorem lastRequest_measurable : Measurable lastRequest := by
  have hn : Measurable fun h : FiniteActionHistory (Fin 11) ↦ nextIndex h - 1 :=
    (measurable_of_countable (fun n : ℕ ↦ n - 1)).comp nextIndex_measurable
  have he := (history_slot_measurable.comp (measurable_id.prodMk hn)).snd
  apply Measurable.ite (measurableSet_eq_fun nextIndex_measurable measurable_const)
    measurable_const
  exact (measurable_of_finite (fun l : Fin 11 ⊕ Unit ↦ match l with
    | Sum.inl i => some i
    | Sum.inr _ => none)).comp he

/-- Between an actual received act and the next one, the selector reads
that act's original slot. No postulated response record is used. -/
theorem lastRequest_after (hist : FiniteActionHistory (Fin 11))
    (hc : ChronologicalHistory hist) {n : ℕ} {τ s : ℝ} {i : Fin 11}
    (hn : hist.val n = (τ, Sum.inl i)) (hs : τ < s)
    (hafter : ∀ m r j, n < m → hist.val m = (r, Sum.inl j) → s ≤ r) :
    lastRequest (actionPast s hist) = some i := by
  let : DecidableEq (Fin 11) := fun a b ↦ Classical.propDecidable (a = b)
  have hh : nextIndex (actionPast s hist) = n + 1 := by
    apply (Nat.find_eq_iff _).mpr
    constructor
    · cases he : (hist.val (n + 1)).2 with
      | inl j =>
        have hj : hist.val (n + 1) = ((hist.val (n + 1)).1, Sum.inl j) := by rw [← he]
        have htime := hafter (n + 1) (hist.val (n + 1)).1 j (by omega) hj
        simp [actionPast, not_lt.mpr htime, emptyActionSlot]
      | inr u =>
        cases u
        simp only [actionPast]
        split_ifs <;> simp_all [emptyActionSlot]
    · intro k hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
      · obtain ⟨j,hj⟩ := hc.2.2.1 k n i h (congrArg Prod.snd hn)
        have htime : (hist.val k).1 < τ := by
          simpa only [hn] using hc.2.1 k n j i h hj (congrArg Prod.snd hn)
        simp [actionPast, htime.trans hs, hj]
      · simp [actionPast, hn, hs]
  unfold lastRequest
  rw [hh]
  simp [actionPast, hn, hs]

theorem lastRequest_zero (hist : FiniteActionHistory (Fin 11))
    (hc : ChronologicalHistory hist) : lastRequest (actionPast 0 hist) = none := by
  let : DecidableEq (Fin 11) := fun a b ↦ Classical.propDecidable (a = b)
  have hh : nextIndex (actionPast 0 hist) = 0 := by
    apply (Nat.find_eq_zero _).mpr
    cases he : (hist.val 0).2 with
    | inl i => simp [actionPast, not_lt.mpr (hc.1 0 i he), emptyActionSlot]
    | inr u =>
      cases u
      simp only [actionPast]
      split_ifs <;> simp_all [emptyActionSlot]
  simp [lastRequest, hh]

/-- These are finite menu indices, not an additional world or record interface. -/
abbrev Mode := (Option (Fin 17) ⊕ Option (Fin 11)) × Option (Fin 11)

local instance : MeasurableSingletonClass (Option (Fin 17) ⊕ Option (Fin 11)) where
  measurableSet_singleton x := by
    cases x <;> simp [measurableSet_sum_iff]

def selectMode (t : ℝ) (h : FiniteActionHistory (Fin 11)) : Mode :=
  (if t ≤ acquisitionEnd then Sum.inl (active t)
    else Sum.inr (firstQueryRole acquisitionEnd h), lastRequest h)

def menuVector (π : Equiv.Perm (Fin 11)) (taught : Option Bool) (mode : Mode)
    (i : Fin 11) : ℝ :=
  (match mode.1 with
    | Sum.inl none => 0
    | Sum.inl (some k) => displayVector π taught k i
    | Sum.inr none => roleCueInput (parameters π) (π 2) i
    | Sum.inr (some role) =>
      roleCueInput (parameters π) (π (novelName (decide (role = π 4)))) i) +
  (if mode.2 = some i ∧ (parameters π).outputs i = true then (parameters π).a else 0)

theorem selectMode_measurable : Measurable (Function.uncurry selectMode) := by
  have hl : Measurable (fun p : ℝ × FiniteActionHistory (Fin 11) ↦
      (Sum.inl (active p.1) : Option (Fin 17) ⊕ Option (Fin 11))) :=
    measurable_inl.comp (active_measurable.comp measurable_fst)
  have hr : Measurable (fun p : ℝ × FiniteActionHistory (Fin 11) ↦
      (Sum.inr (firstQueryRole acquisitionEnd p.2) : Option (Fin 17) ⊕ Option (Fin 11))) :=
    measurable_inr.comp ((firstQueryRole_measurable acquisitionEnd).comp measurable_snd)
  exact (hl.ite (measurableSet_le measurable_fst measurable_const) hr).prodMk
    (lastRequest_measurable.comp measurable_snd)

theorem menu_nonnegative (π : Equiv.Perm (Fin 11)) (taught : Option Bool) (m : Mode) :
    0 ≤ menuVector π taught m := by
  intro i
  unfold menuVector
  have hbase : 0 ≤ (match m.1 with
    | Sum.inl none => (0 : ℝ)
    | Sum.inl (some k) => displayVector π taught k i
    | Sum.inr none => roleCueInput (parameters π) (π 2) i
    | Sum.inr (some role) =>
        roleCueInput (parameters π) (π (novelName (decide (role = π 4)))) i) := by
    rcases m.1 with k | k <;> cases k <;>
      dsimp only [displayVector, roleCueInput, parameters] <;> positivity
  apply add_nonneg hbase
  split_ifs
  · exact (parameters π).a_pos.le
  · rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The requested page world: finite display, last-role return, cue, and
the first requested novel literal. The instance with a fallible interface
is covered by the general-world guarantee's reliability hold. -/
def world (π : Equiv.Perm (Fin 11)) (taught : Option Bool)
    (B : EquationGround Ω (Coord 11)) : ConstructedWorld (mind (parameters π)) B :=
  PageFamily.world (parameters π) B
    (fun k ↦ menuVector π taught ((Fintype.equivFin Mode).symm k))
    (fun _ ↦ menu_nonnegative π taught _)
    (fun t h ↦ Fintype.equivFin Mode (selectMode t h))
    ((measurable_of_finite (Fintype.equivFin Mode)).comp selectMode_measurable)

theorem world_read (π : Equiv.Perm (Fin 11)) (taught : Option Bool)
    (B : EquationGround Ω (Coord 11)) (t : ℝ) (hist : FiniteActionHistory (Fin 11)) (ω : Ω) :
    strictPastInput (world π taught B).world t hist ω =
      menuVector π taught (selectMode t (actionPast t hist)) := by
  simp [world, PageFamily.world, strictPastInput, inputRead]

theorem active_display (π : Equiv.Perm (Fin 11)) (taught : Option Bool) (t : ℝ) :
    (match active t with | none => 0 | some k => displayVector π taught k) =
      display π taught t := by
  cases he : active t with
  | none => exact (Page.pulse_zero pulseStart pulseEnd (displayVector π taught) pulse_order
      ((active_spec t).2 he)).symm
  | some k => exact (Page.pulse_value pulseStart pulseEnd
      (displayVector π taught) pulse_order pulse_disjoint
      ((active_spec t).1 k he)).symm

theorem world_acquisition (π : Equiv.Perm (Fin 11)) (taught : Option Bool)
    (B : EquationGround Ω (Coord 11)) (t : ℝ) (ht : t ≤ acquisitionEnd)
    (hist : FiniteActionHistory (Fin 11)) (ω : Ω) (i : Fin 11) :
    0 ≤ strictPastInput (world π taught B).world t hist ω i - display π taught t i ∧
    strictPastInput (world π taught B).world t hist ω i - display π taught t i ≤
      (parameters π).a := by
  rw [world_read]
  have he := congrFun (active_display π taught t) i
  simp only [selectMode, ht, ↓reduceIte, menuVector]
  cases ha : active t <;> simp only [ha] at he ⊢
  all_goals
    rw [← he]
    split_ifs <;> simp [(parameters π).a_pos.le]

theorem world_blank (π : Equiv.Perm (Fin 11)) (taught : Option Bool)
    (B : EquationGround Ω (Coord 11)) {t : ℝ}
    (ht : t ∈ Ioc (blankStart : ℝ) acquisitionEnd)
    (hist : FiniteActionHistory (Fin 11)) (ω : Ω) (i : Fin 11) :
    strictPastInput (world π taught B).world t hist ω i ≤ (parameters π).a := by
  have hh := (world_acquisition π taught B t ht.2 hist ω i).2
  simpa [display_blank π taught ht.1] using hh

/-- The bounded return is exactly χ on the last requested eligible role. -/
theorem world_return (π : Equiv.Perm (Fin 11)) (taught : Option Bool)
    (B : EquationGround Ω (Coord 11)) {t : ℝ} (ht : t ≤ acquisitionEnd)
    (hist : FiniteActionHistory (Fin 11)) (ω : Ω) (i : Fin 11)
    (hi : (parameters π).outputs i = true)
    (hl : lastRequest (actionPast t hist) = some i) :
    strictPastInput (world π taught B).world t hist ω i - display π taught t i =
      (parameters π).a := by
  rw [world_read]
  have he := congrFun (active_display π taught t) i
  simp only [selectMode, ht, ↓reduceIte, menuVector, hl, hi, and_self]
  cases ha : active t <;> simp only [ha] at he ⊢
  all_goals rw [← he]; simp

theorem world_post_bound (π : Equiv.Perm (Fin 11)) (taught : Option Bool)
    (B : EquationGround Ω (Coord 11)) {t : ℝ} (ht : (acquisitionEnd : ℝ) < t)
    (hist : FiniteActionHistory (Fin 11)) (ω : Ω) (i : Fin 11) :
    strictPastInput (world π taught B).world t hist ω i ≤ (parameters π).activity.σ +
      (parameters π).a := by
  rw [world_read]
  simp only [selectMode, not_le.mpr ht, ↓reduceIte, menuVector]
  have ha : (if lastRequest (actionPast t hist) = some i ∧ (parameters π).outputs i = true
      then (parameters π).a else 0) ≤ (parameters π).a := by
    split_ifs <;> simp [(parameters π).a_pos.le]
  apply add_le_add _ ha
  cases firstQueryRole acquisitionEnd (actionPast t hist) <;>
    simp [roleCueInput, parameters] <;> split_ifs <;> norm_num

theorem world_query (π : Equiv.Perm (Fin 11)) (taught : Option Bool)
    (B : EquationGround Ω (Coord 11)) {t : ℝ} (ht : (acquisitionEnd : ℝ) < t)
    (hist : FiniteActionHistory (Fin 11)) (ω : Ω)
    (hn : ∀ n τ i, hist.val n = (τ, Sum.inl i) → (acquisitionEnd : ℝ) ≤ τ → t ≤ τ)
    (i : Fin 11) :
    |strictPastInput (world π taught B).world t hist ω i -
      roleCueInput (parameters π) (π 2) i| ≤ (parameters π).a := by
  rw [world_read]
  simp only [selectMode, not_le.mpr ht, ↓reduceIte,
    firstQueryRole_none acquisitionEnd t hist hn, menuVector]
  split_ifs <;> simp [(parameters π).a_pos.le, abs_of_pos (parameters π).a_pos]

theorem world_copy (π : Equiv.Perm (Fin 11)) (taught : Option Bool)
    (B : EquationGround Ω (Coord 11)) (r : Bool)
    (hist : FiniteActionHistory (Fin 11)) (hc : ChronologicalHistory hist)
    {n : ℕ} {τ t : ℝ} (hn : hist.val n = (τ, Sum.inl (π (roleName r))))
    (hτ : (acquisitionEnd : ℝ) ≤ τ) (ht : τ < t)
    (hf : ∀ m s i, hist.val m = (s, Sum.inl i) → (acquisitionEnd : ℝ) ≤ s → τ ≤ s)
    (ω : Ω) (i : Fin 11) :
    |strictPastInput (world π taught B).world t hist ω i -
      roleCueInput (parameters π) (π (novelName r)) i| ≤ (parameters π).a := by
  have hl := firstQueryRole_latched acquisitionEnd hist hc hn hτ ht hf
  rw [world_read]
  simp only [selectMode, not_le.mpr (hτ.trans_lt ht), ↓reduceIte, hl, menuVector]
  have he : decide (π (roleName r) = π 4) = r := by
    cases r <;> simp [roleName, π.injective.eq_iff]
  rw [he]
  split_ifs <;> simp [(parameters π).a_pos.le, abs_of_pos (parameters π).a_pos]

theorem world_zero (π : Equiv.Perm (Fin 11)) (taught : Option Bool)
    (B : EquationGround Ω (Coord 11)) (hist : FiniteActionHistory (Fin 11))
    (hc : ChronologicalHistory hist) (ω : Ω) :
    strictPastInput (world π taught B).world 0 hist ω = 0 := by
  have ha : active 0 = none := by
    cases he : active 0 with
    | none => rfl
    | some k => exact False.elim ((not_lt_of_ge (pulseStart_nonneg k)) ((active_spec 0).1 k he).1)
  rw [world_read]
  ext i
  simp [selectMode, acquisitionEnd.coe_nonneg, ha, menuVector, lastRequest_zero hist hc]

end
end MindFormal.PageRole
