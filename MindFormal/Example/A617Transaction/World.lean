import MindFormal.Example.A617Transaction.Primitives
import MindFormal.Example.PageRun
import MindFormal.Run.GroupReplayClocks
import MindFormal.Run.PhysicalPermutation
import MindFormal.Run.PhysicalGlobalNative
import MindFormal.Equations.NativeCompletion
set_option linter.style.header false

/-! TR3.3's D10 world and the actual global constant-amplitude construction.
The selector sees the number of strictly past native acts. It changes both
delivered value kinds through the z input; the Q inputs remain equal. -/

namespace MindFormal.A617Transaction.Symmetric
noncomputable section
open Set MeasureTheory ContentPermutation
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def menu (k : Fin 2) (i : Fin 3) : ℝ := if i=0 then 1+(k:ℕ) else 1

def select (_ : ℝ) (h : FiniteActionHistory (Fin 3)) : Fin 2 :=
  ⟨RetainedClock.nextIndex h % 2, Nat.mod_lt _ (by decide)⟩

theorem select_measurable : Measurable (Function.uncurry select) := by
  exact (measurable_of_countable (fun n : ℕ ↦
    (⟨n % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))).comp
      (RetainedClock.nextIndex_measurable.comp measurable_snd)

variable {Ω : Type*} [MeasurableSpace Ω]

def rawWorld (t : ℝ) (h : FiniteActionHistory (Fin 3)) (_ : Ω) : Fin 3 → ℝ :=
  PageFamily.inputRead menu select t h

attribute [local irreducible] select

theorem rawCausal (G : EquationGround Ω (Fin 5)) :
    CausalWorldHyp G.μ G.filtration rawWorld where
  joint := by
    let f : (ℝ≥0 × {h : FiniteActionHistory (Fin 3) // ChronologicalHistory h}) × Ω →
        ℝ × FiniteActionHistory (Fin 3) := fun p ↦ (p.1.1, p.1.2.val)
    have hf : Measurable f :=
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd))
    exact (PageFamily.inputRead_measurable menu select select_measurable).comp hf
  history_progressive := by
    intro H
    let f : (Iic H × {h : FiniteActionHistory (Fin 3) // ChronologicalHistory h}) × Ω →
        ℝ × FiniteActionHistory (Fin 3) := fun p ↦ ((p.1.1 : ℝ≥0), p.1.2.val)
    have hf : Measurable[(inferInstance : MeasurableSpace (Iic H ×
        {h : FiniteActionHistory (Fin 3) // ChronologicalHistory h})).prod
          (G.filtration H)] f :=
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    exact (PageFamily.inputRead_measurable menu select select_measurable).comp hf
  common_bound := .of_forall fun _ h _ _ _ ↦
    ⟨∑ k, ‖menu k‖, Finset.sum_nonneg (fun k _ ↦ norm_nonneg (menu k)),
      fun t _ ↦ PageFamily.inputRead_bound menu select t (actionPast t h)⟩

def world (ε : ℝ) (G : EquationGround Ω (Fin 5)) : ConstructedWorld (mind ε) G where
  world := rawWorld
  causal := rawCausal G
  nonnegative := fun _ _ _ _ _ i ↦ by
    change 0 ≤ menu _ i
    unfold menu
    split_ifs <;> positivity
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

def data {ε : ℝ} (hε : 0 < ε) (G : EquationGround Ω (Fin 5))
    (hG : CompletedEquationGround G) : ConstantAmplitudeData Ω 3 2 Unit (Fin 2) (Fin 5) :=
  admittedConstantData (mind ε) (admission hε) (constantNoise ε) G hG (world ε G)
    ⟨fun _ ↦ start, measurable_const⟩

def run {ε : ℝ} (hε : 0 < ε) (G : EquationGround Ω (Fin 5))
    (hG : CompletedEquationGround G) (ω : Ω) : PhysicalGlobalData 3 2 Unit (Fin 2) :=
  (data hε G hG).toPhysicalNoiseData.globalData ω

def swap : Equiv.Perm (Fin 3) := Equiv.swap 1 2

theorem swap_zero : swap 0 = 0 := by decide

theorem source_invariant (c : Coord) : source (coord swap c) = source c := by
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,t⟩ | ⟨i,l⟩)) <;> rfl

theorem menu_invariant (k : Fin 2) (i : Fin 3) : menu k (swap i) = menu k i := by
  fin_cases i <;> simp [menu, swap, Equiv.swap_apply_def]

theorem focus_label {ε : ℝ} (R : PhysicalGlobalData 3 2 Unit (Fin 2))
    (hread : R.reads = (mind ε).reads) (H : ℝ) (j : ℕ) (t : ℝ) (i : Fin 3)
    (he : ((R.native H true).search j).event = some (t, i)) : i=0 := by
  have hq : 0 ≤ R.reads.guards true (R.realPath t) 0 := by
    simp only [hread, PhysicalNativeReads.guards, ContinuousMap.coe_mk, ite_true,
      mind, RationalMind.toInstance, base]
    simpa using le_min ((R.realPath t).property.1 0) (zero_le_one : (0:ℝ) ≤ 1)
  apply le_antisymm _ (Fin.zero_le i)
  apply ((R.native H true).search j).priority t i he 0 hq
  simp [hread, PhysicalNativeReads.scores, mind]

theorem pulse_invariant {ε : ℝ} (R : PhysicalGlobalData 3 2 Unit (Fin 2))
    (hread : R.reads = (mind ε).reads) (t : ℝ) (i : Fin 3) :
    R.pulse t (swap i) = R.pulse t i := by
  have hp (i : Fin 3) (hi : i ≠ 0) : R.pulse t i = 0 := by
    unfold PhysicalGlobalData.pulse nativeFocusPulse
    rw [ite_eq_right]
    rintro ⟨j,s,he,_⟩
    exact hi (focus_label R hread t j s i he)
  by_cases hi : i=0
  · subst i
    rw [swap_zero]
  · rw [hp i hi, hp (swap i) (fun h ↦ hi (swap.injective (h.trans swap_zero.symm)))]

theorem global_symmetry (R : PhysicalGlobalData 3 2 Unit (Fin 2)) (H : ℝ≥0)
    (hs : state swap R.start.val = R.start.val)
    (hw : ∀ t ≤ H, state swap (R.driver t) = R.driver t)
    (hu : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, R.input t (swap i) = R.input t i)
    (hq : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, R.pulse t (swap i) = R.pulse t i) :
    ∀ t ∈ Icc (0 : ℝ) H, state swap (R.state t) = R.state t := by
  let D := R.toFinite H
  let h := D.coupledHistory
  have hf := candidate_fixed D h swap hs
    (fun t ↦ hw ⟨t,t.property.1⟩ t.property.2)
    (by
      intro t ht i
      rw [← physicalGlobal_input_eq R H t ht]
      exact hu t ht i)
    (by
      intro t ht i
      change historyPulse (R.pause true) (((R.toFinite H).coupledHistory true).val)
        t (swap i) = historyPulse (R.pause true)
          (((R.toFinite H).coupledHistory true).val) t i
      rw [← physicalGlobal_pulse_eq R H t ht, ← physicalGlobal_pulse_eq R H t ht]
      exact hq t ht i)
  have he := physical_candidate_response D (candidate D h swap) h hf
  intro t ht
  have hp := congrArg (fun x : C(HorizonTime (H:ℝ), PhysicalState 3 2 Unit (Fin 2)) ↦
    (x ⟨t,ht⟩).val) he
  have hz : R.state t = (D.response h) ⟨t,ht⟩ :=
    (physicalGlobal_state_eq R H t ht).trans (Set.IccExtend_val H.property _ ⟨t,ht⟩)
  rw [hz]
  exact hp

end
end MindFormal.A617Transaction.Symmetric
