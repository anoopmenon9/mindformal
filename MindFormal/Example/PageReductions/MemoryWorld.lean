import MindFormal.Example.PageReductions.MemoryPrimitives
import MindFormal.Equations.NativeCompletion
import MindFormal.Run.GroupReplayClocks
set_option linter.style.header false
set_option linter.style.longLine false

/-! The part 6 memory uses a single source-independent strict-past world and
prepared starts differing only in the stored contrast. -/
namespace MindFormal.PageReductions.Memory
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- The received input alternates one and two after successive acts. -/
def menu (k : Fin 2) : Fin 1 → ℝ := fun _ ↦ 1 + (k.val : ℝ)

def select (_t : ℝ) (h : FiniteActionHistory (Fin 1)) : Fin 2 :=
  ⟨nextIndex h % 2, Nat.mod_lt _ (by decide)⟩

theorem select_measurable : Measurable (Function.uncurry select) := by
  exact (measurable_of_countable (f := fun k : ℕ ↦
    (⟨k % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))).comp
      (nextIndex_measurable.comp measurable_snd)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The constructed world reads only strict-past act counts; it has no stored-bit argument. -/
def world (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Coord) :
    ConstructedWorld (mind s hs) G :=
  { PageFamily.world (parameters s hs) G menu (fun _ _ ↦ by dsimp [menu]; positivity)
      select select_measurable with }

/-- The two physical preparations have opposite unit value contrast and
zero activity, relation and trace. Nothing is reset after the start. -/
def start (bit : Bool) : PhysicalState 1 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inr (.inr (.inl (_,b,_))) =>
        (if bit then 1/2 else -(1/2)) * (if b = 0 then 1 else -1)
    | _ => 0,
   by constructor <;> intros <;> exact le_rfl⟩

/-- The original StateExperiment, including admission, square-integrable start,
original completed ground and own correlated noise, for any finite horizon. -/
def experiment (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (bit : Bool) :
    StateExperiment Ω 1 2 Unit Unit Coord where
  mind := mind s hs
  admission := admission s hs
  ground := G
  completed := hG
  world := world s hs G
  start := ⟨fun _ ↦ start bit, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := H
  radius := 1
  radius_pos := by norm_num
  inputBound := 2
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ s
  bound_pos := fun _ ↦ hs
  amp_bound := by
    intro c z _ _ _
    rcases c with c | (c | (c | c)) <;> simp [mind, matrix, source, sq_nonneg]

/-- The one-content native guards are nonnegative at every physical state:
focus includes its zero awareness threshold, and both scores exceed .98. -/
theorem guards_qualify (s : ℝ) (hs : 0 < s) (z : PhysicalState 1 2 Unit Unit)
    (c : Bool) : 0 ≤ (mind s hs).reads.guards c z 0 := by
  have h := score_lower (z := physicalReadState 0 z)
  cases c <;> simp only [PhysicalNativeReads.guards, mind]
  · change 0 ≤ score (physicalReadState 0 z).val - 0
    linarith
  · change 0 ≤ min (mindActivity z.val 0 - 0) (score (physicalReadState 0 z).val - 0)
    exact le_min (by simpa using z.property.1 0) (by linarith)

/-- Every native event is at its actual release. This derives the clock;
no supplied calendar, pulse, act or behavioral certificate enters. -/
theorem native_release (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (bit : Bool) (ω : Ω)
    (B : ℝ) (c : Bool) (k : ℕ) (hk : (k : ℝ) ≤ B) :
    ((((experiment s hs G hG H bit).supportHistory ω).native B c).search k).event =
      some ((k : ℝ), 0) := by
  let R := (experiment s hs G hG H bit).supportHistory ω
  let S := R.native B c
  have hrel : ∀ j : ℕ, (j : ℝ) ≤ B → S.release j = j ∧
      (S.search j).event = some ((j : ℝ), 0) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have he := (native_release_iff (S.search 0) (by simpa [S.initial_release] using hj) 0).mpr
        ⟨guards_qualify s hs (R.realPath (S.release 0)) c,
          fun i _ ↦ by have hi : i = 0 := Subsingleton.elim _ _; subst i; exact le_rfl,
          fun i _ _ ↦ Fin.zero_le i⟩
      exact ⟨by simpa using S.initial_release, by simpa only [S.initial_release, Nat.cast_zero]
        using he⟩
    | succ j ih =>
      intro hj
      have hj' : (j : ℝ) ≤ B := by push_cast at hj; linarith
      obtain ⟨_, he⟩ := ih hj'
      have hr : S.release (j+1) = ((j+1 : ℕ) : ℝ) := by
        rw [S.next_release j j 0 he]
        change (j : ℝ) + 1 = _
        simp
      have he' := (native_release_iff (S.search (j+1)) (hr ▸ hj) 0).mpr
        ⟨guards_qualify s hs (R.realPath (S.release (j+1))) c,
          fun i _ ↦ by have hi : i = 0 := Subsingleton.elim _ _; subst i; exact le_rfl,
          fun i _ _ ↦ Fin.zero_le i⟩
      exact ⟨hr, by simpa only [hr] using he'⟩
  exact (hrel k hk).2

/-- The two actual value innovations agree on every time up to the horizon,
although each loading is strictly positive. This is derived from the own source. -/
theorem shared_value_driver (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (bit : Bool) :
    ∀ᵐ ω ∂G.μ, ∀ t ≤ H,
      ((experiment s hs G hG H bit).supportHistory ω).driver t (.inr (.inr (.inl (0,0,())))) =
      ((experiment s hs G hG H bit).supportHistory ω).driver t (.inr (.inr (.inl (0,1,())))) := by
  let E := experiment s hs G hG H bit
  filter_upwards [E.ownPath_constant (constantNoise s hs),
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω he hg t ht
  rw [E.own_driver_eq hg, E.own_driver_eq hg, he t ht, he t ht]
  rfl

end
end MindFormal.PageReductions.Memory
