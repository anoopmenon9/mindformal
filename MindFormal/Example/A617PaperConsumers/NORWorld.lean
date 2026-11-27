import MindFormal.Example.A617PaperConsumers.NORState
import MindFormal.Example.A617PaperConsumers.NORTargets
import MindFormal.Example.PageBankRouting
import MindFormal.Example.PageRun
import MindFormal.Run.A617PaperConsumers.FiniteMenuWorld
import MindFormal.Run.GroupReplayClocks

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def toGate {N : ℕ} (i : Fin N) : Fin 3 := ⟨i.val%3, by omega⟩

theorem toGate_label {N : ℕ} (hN : 5 ≤ N) (i : Fin 3) :
    toGate (label hN i) = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

def labels {N n : ℕ} (h : FiniteActionHistory (Fin N)) (j : Fin (n + 1)) : Fin 3 ⊕ Unit :=
  Sum.map toGate id (h.val j).2

theorem labels_measurable {N n : ℕ} : Measurable (labels (N := N) (n := n)) := by
  apply Measurable.of_eval
  intro j
  exact (measurable_of_finite (Sum.map toGate id)).comp
    (((measurable_pi_apply j.val).comp measurable_subtype_coe).snd)

/-- A finite mark router copies each actual returned label, including wrong
bits. NOR occurs only in its specification, never in this input selector. -/
def feedbackMode {M n : ℕ} (P : PageBank.Program M n)
    (l : Fin (n + 1) → Fin 3 ⊕ Unit) : PageBank.Mode n × Bool :=
  let m := PageBank.mode P l
  let k : Fin (n + 1) := match m with
    | none => 0
    | some none => ⟨n, by omega⟩
    | some (some (j, _, _)) => ⟨j.val, by omega⟩
  (m, match l k with | .inl i => i == 2 | .inr _ => false)

abbrev ReceivedMode (n : ℕ) := PageBank.Mode n × Bool × Bool

/-- The saved bit and the actual retained count both affect the primary
ports. Counting continues during and after the literal-copy aperture. -/
def receivedMode {N M n : ℕ} (P : PageBank.Program M n)
    (h : FiniteActionHistory (Fin N)) : ReceivedMode n :=
  let m := feedbackMode P (labels h)
  (m.1, m.2, decide (RetainedClock.nextIndex h % 2 = 0))

def primaryLevel {n : ℕ} (m : ReceivedMode n) : ℝ :=
  (if m.2.1 then 1 / 2 else 1 / 4) + (if m.2.2 then 1 / 8 else 0)

theorem primaryLevel_bounds {n : ℕ} (m : ReceivedMode n) :
    0 ≤ primaryLevel m ∧ primaryLevel m ≤ 1 := by
  rcases m with ⟨m, b, c⟩
  cases b <;> cases c <;> norm_num [primaryLevel]

def menu {N n : ℕ} (hN : 5 ≤ N) (m : ReceivedMode n) (i : Fin N) : ℝ :=
  (match m.1 with
    | none => display hN (600 * N ^ 2) false false i
    | some none => readbackDisplay hN (inputScale N n) m.2.1 i
    | some (some (j, a, b)) => display hN (inputScale N j) a b i) +
  (if i = port hN 0 then primaryLevel m else 0) +
  (if i = port hN 1 then 1 - primaryLevel m else 0)

theorem inputScale_pos (N k : ℕ) (hN : 5 ≤ N) : 0 < inputScale N k := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  dsimp [inputScale]
  have hr := relationScale_ge k
  positivity

theorem menu_nonnegative {N n : ℕ} (hN : 5 ≤ N) (m : ReceivedMode n) :
    0 ≤ menu hN m := by
  intro i
  change 0 ≤ menu hN m i
  have hm := primaryLevel_bounds m
  have hd : 0 ≤ (match m.1 with
    | none => display hN (600 * N ^ 2) false false i
    | some none => readbackDisplay hN (inputScale N n) m.2.1 i
    | some (some (j, a, b)) => display hN (inputScale N j) a b i) := by
      rcases m with ⟨_ | (_ | ⟨j, a, b⟩), _, _⟩
      · exact display_nonneg hN (by positivity) false false i
      · exact readback_nonnegative hN (inputScale_pos N n hN).le _ i
      · exact display_nonneg hN (inputScale_pos N j hN).le a b i
  dsimp only [menu]
  split_ifs <;> linarith

def select {N M n : ℕ} (P : PageBank.Program M n) (_t : ℝ)
    (h : FiniteActionHistory (Fin N)) : Fin (Fintype.card (ReceivedMode n)) :=
  Fintype.equivFin _ (receivedMode P h)

theorem select_measurable {N M n : ℕ} (P : PageBank.Program M n) :
    Measurable (Function.uncurry (select (N := N) P)) := by
  let e := Fintype.equivFin (PageBank.Mode n × Bool)
  have hm : Measurable (fun h : FiniteActionHistory (Fin N) ↦
      e (feedbackMode P (labels h))) :=
    (measurable_of_finite (fun l ↦ e (feedbackMode P l))).comp labels_measurable
  let c (h : FiniteActionHistory (Fin N)) : Fin 2 :=
    ⟨RetainedClock.nextIndex h % 2, Nat.mod_lt _ (by omega)⟩
  have hc : Measurable c :=
    (measurable_of_countable (fun k : ℕ ↦ (⟨k % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2))).comp
      RetainedClock.nextIndex_measurable
  let f (p : Fin (Fintype.card (PageBank.Mode n × Bool)) × Fin 2) :=
    Fintype.equivFin (ReceivedMode n) ((e.symm p.1).1, (e.symm p.1).2, decide (p.2.val = 0))
  convert ((measurable_of_finite f).comp (hm.prodMk hc)).comp measurable_snd using 1
  funext p
  simp only [Function.comp_apply, f, Equiv.symm_apply_apply, c]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Deliveries begin strictly after the zero start. The finite input menu
otherwise retains exactly the same header, operand and actual-return modes. -/
def timedSelect {N M n : ℕ} (P : PageBank.Program M n) (t : ℝ)
    (h : FiniteActionHistory (Fin N)) : Fin (Fintype.card (Bool × ReceivedMode n)) :=
  Fintype.equivFin _ (decide (0 < t), receivedMode P h)

theorem timedSelect_measurable {N M n : ℕ} (P : PageBank.Program M n) :
    Measurable (Function.uncurry (timedSelect (N := N) P)) := by
  have ht : Measurable (fun p : ℝ × FiniteActionHistory (Fin N) ↦
      if 0 < p.1 then true else false) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      measurable_const measurable_const
  let e := Fintype.equivFin (ReceivedMode n)
  let f (p : Bool × Fin (Fintype.card (ReceivedMode n))) :=
    Fintype.equivFin (Bool × ReceivedMode n) (p.1, e.symm p.2)
  convert (measurable_of_finite f).comp (ht.prodMk (select_measurable (N := N) P)) using 1
  funext p
  by_cases h : 0 < p.1 <;>
    simp [Function.uncurry, f, e, select, timedSelect, h]

def world {N M n : ℕ} (hN : 5 ≤ N) (s : ℝ) (P : PageBank.Program M n)
    (G : EquationGround Ω (Coord N)) : ConstructedWorld (mind hN s) G :=
  finiteMenuWorld (mind hN s) G (fun i ↦ Finset.mem_univ i)
    (fun i ↦ let m := (Fintype.equivFin (Bool × ReceivedMode n)).symm i
      if m.1 then menu hN m.2 else 0)
    (fun i ↦ by
      dsimp only
      split_ifs
      · exact menu_nonnegative hN _
      · exact le_rfl)
    (timedSelect P) (timedSelect_measurable P)

def zeroState (N : ℕ) : PhysicalState N 2 (Fin 2) Unit := ⟨0, by
  constructor <;> intros <;> simp [mindActivity, mindTrace]⟩

def experimentWorld {N : ℕ} (hN : 5 ≤ N) (s : ℝ) (hs : 0 < s)
    (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G) (H : ℝ≥0)
    (W : ConstructedWorld (mind hN s) G) : StateExperiment Ω N 2 (Fin 2) Unit (Coord N) where
  mind := mind hN s
  admission := admitted hN hs
  ground := G
  completed := hG
  world := W
  start := ⟨fun _ ↦ zeroState N, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := H
  radius := 1
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ s
  bound_pos := fun _ ↦ hs
  amp_bound := by
    intro c z _ _ _
    rcases c with c | (c | (c | c)) <;>
      simp [mind, RationalMind.toInstance, base, loading, sq_nonneg, apply_ite]

def experiment {N M n : ℕ} (hN : 5 ≤ N) (s : ℝ) (hs : 0 < s)
    (P : PageBank.Program M n) (G : EquationGround Ω (Coord N))
    (hG : CompletedEquationGround G) (H : ℝ≥0) : StateExperiment Ω N 2 (Fin 2) Unit (Coord N) :=
  experimentWorld hN s hs G hG H (world hN s P G)

end
end MindFormal.A617PaperConsumers.Moving.NOR
