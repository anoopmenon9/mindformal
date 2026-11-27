/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A1067NativeFlowKernel.Hits
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! **The deterministic observation functional and its rank** (P3-61 C.3, P3-14 "hidden selections
and their Baire costs"). The functional acts on fixed data: a start state and, for each word of
`k` labels, a continuous map from start states and `k` focus times to continuous paths on `[0, H]`.
Starting from no focus (all times at `H`, the word of zeros, release `0`), each step takes the path
of the current schedule, its first closed-guard hit at or after the release (class one), and the
priority selection at the hit (class one more); the hit is written into the schedule (capped at
`H`), the selection into the word weights, and the next release is the hit plus the pause. One step
costs two classes, so after `k` steps the path has class at most `2k`. The indicator that the action
guard is reached by `H` then has class `2k + 1`, and the indicator of each action label at the first
action hit class `2k + 2`. Discrete labels are carried by real weights on the finitely many words,
one-hot along a selection; ties and grazing hits are retained. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open Set Filter Topology
open scoped NNReal

theorem BaireClass.finset_sum' {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] {k : ℕ} {ι : Type*} (s : Finset ι) {f : ι → X → Y}
    (hf : ∀ i ∈ s, BaireClass k (f i)) : BaireClass k (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using baireClass_const k (0 : Y)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).binop continuous_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [LocallyCompactSpace V]
  {k N : ℕ} [NeZero N]

/-- The guard of a family of labels: its largest coordinate. -/
def gmax (G : V → Fin N → ℝ) (v : V) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ G v i

theorem continuous_gmax {G : V → Fin N → ℝ} (hG : Continuous G) : Continuous (gmax G) :=
  Continuous.finset_sup'_apply _ fun i _ ↦ (continuous_apply i).comp hG

theorem zero_le_gmax_iff (G : V → Fin N → ℝ) (v : V) : 0 ≤ gmax G v ↔ ∃ i, 0 ≤ G v i := by
  simp [gmax, Finset.le_sup'_iff]

/-- **The flow data**: a start state and, for each word, a continuous map from start states and
focus times to paths on `[0, H]`. -/
abbrev FData (V : Type*) [TopologicalSpace V] (k N : ℕ) (H : ℝ≥0) :=
  V × ((Fin k → Fin N) → C(V × (Fin k → ℝ), C(HorizonTime (H : ℝ), V)))

/-- **The step data**: the focus times so far, the weights of the words, the next release. -/
abbrev SData (k N : ℕ) := (Fin k → ℝ) × ((Fin k → Fin N) → ℝ) × ℝ

/-- The path of the step data: the weighted paths of the words at the current times. -/
def stepPath {H : ℝ≥0} (e : FData V k N H) (d : SData k N) : C(HorizonTime (H : ℝ), V) :=
  ∑ w, d.2.1 w • e.2 w (e.1, d.1)

theorem continuous_stepPath {H : ℝ≥0} :
    Continuous fun x : FData V k N H × SData k N ↦ stepPath x.1 x.2 := by
  refine continuous_finsetSum _ fun w _ ↦ ?_
  have hw : Continuous fun x : FData V k N H × SData k N ↦ x.2.2.1 w :=
    (continuous_apply w).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hf : Continuous fun x : FData V k N H × SData k N ↦ x.1.2 w :=
    (continuous_apply w).comp (continuous_snd.comp continuous_fst)
  have ha : Continuous fun x : FData V k N H × SData k N ↦ (x.1.1, x.2.1) :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
  exact hw.smul (continuous_eval.comp (hf.prodMk ha))

open Classical in
/-- The indicator of a hit by `H`. -/
def hitInd (H : ℝ≥0) (t : ℝ) : ℝ := if t ≤ (H : ℝ) then 1 else 0

open Classical in
/-- The selection weight of label `l` at a hit time: the priority weight at the hit when there is
one, the label `0` otherwise. -/
def selW (H : ℝ≥0) (G S : V → Fin N → ℝ) (P : C(HorizonTime (H : ℝ), V)) (t : ℝ) (l : Fin N) :
    ℝ :=
  hitInd H t * priorityWeight G S (evalAt H.2 P t) l + (1 - hitInd H t) * (if l = 0 then 1 else 0)

/-- **One focus step** at slot `j`. -/
def stepFn (H : ℝ≥0) (G S : V → Fin N → ℝ) (ρ : ℝ) (j : Fin k) (e : FData V k N H)
    (d : SData k N) : SData k N :=
  (Function.update d.1 j (min (hitTime (gmax G) H (stepPath e d, d.2.2)) H),
    fun w ↦ d.2.1 (Function.update w j 0) *
      selW H G S (stepPath e d) (hitTime (gmax G) H (stepPath e d, d.2.2)) (w j),
    hitTime (gmax G) H (stepPath e d, d.2.2) + ρ)

open Classical in
/-- The step data after `j` focus steps. -/
def iterData (H : ℝ≥0) (G S : V → Fin N → ℝ) (ρ : ℝ) : ℕ → FData V k N H → SData k N
  | 0, _ => (fun _ ↦ (H : ℝ), fun w ↦ if w = 0 then 1 else 0, 0)
  | j + 1, e => if h : j < k then stepFn H G S ρ ⟨j, h⟩ e (iterData H G S ρ j e)
      else iterData H G S ρ j e

/-- **The path functional**: the path after all `k` focus steps. -/
def pathFn (H : ℝ≥0) (G S : V → Fin N → ℝ) (ρ : ℝ) (e : FData V k N H) :
    C(HorizonTime (H : ℝ), V) :=
  stepPath e (iterData H G S ρ k e)

/-- The indicator that the action guard is reached by `H`. -/
def actFn (H : ℝ≥0) (G S : V → Fin N → ℝ) (ρ : ℝ) (GA : V → Fin N → ℝ) (e : FData V k N H) : ℝ :=
  (reachedSet (gmax GA) H).indicator (fun _ ↦ (1 : ℝ)) (pathFn H G S ρ e)

/-- The indicator that the first action has label `l`. -/
def markFn (H : ℝ≥0) (G S : V → Fin N → ℝ) (ρ : ℝ) (GA SA : V → Fin N → ℝ) (l : Fin N)
    (e : FData V k N H) : ℝ :=
  actFn H G S ρ GA e * priorityWeight GA SA
    (evalAt H.2 (pathFn H G S ρ e) (hitTime (gmax GA) H (pathFn H G S ρ e, 0))) l

/-! ### The rank -/

variable (H : ℝ≥0) {G S : V → Fin N → ℝ} (ρ : ℝ)

theorem baireClass_hitInd : BaireClass 1 (hitInd H) := by
  classical
  exact baireClass_ite_closed (V := ℝ) (P := fun t ↦ t ≤ (H : ℝ))
    (isClosed_le continuous_id continuous_const)

/-- **One focus step costs two classes.** -/
theorem baireClass_stepFn (hG : Continuous G) (hS : Continuous S) (j : Fin k) :
    BaireClass 2 (fun x : FData V k N H × SData k N ↦ stepFn H G S ρ j x.1 x.2) := by
  classical
  set P := fun x : FData V k N H × SData k N ↦ stepPath x.1 x.2
  have hP : Continuous P := continuous_stepPath
  set t := fun x : FData V k N H × SData k N ↦ hitTime (gmax G) H (P x, x.2.2.2)
  have ht : BaireClass 1 t :=
    (baireClass_hitTime (continuous_gmax hG) H.2).comp_right (hP.prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hi : BaireClass 2 fun x ↦ hitInd H (t x) :=
    ht.comp (a := 1) (baireClass_hitInd H)
  have hv : BaireClass 1 fun x ↦ evalAt H.2 (P x) (t x) :=
    ((BaireClass.of_continuous hP 1).prodMk ht).comp_left (continuous_evalAt H.2)
  have hsel : ∀ l : Fin N, BaireClass 2 fun x ↦ selW H G S (P x) (t x) l := fun l ↦
    (hi.mul (hv.comp (a := 1) (baireClass_priorityWeight hG hS l))).add
      ((hi.const_sub 1).mul (baireClass_const 2 _))
  refine BaireClass.prodMk ?_ (BaireClass.prodMk ?_ ?_)
  · have h1 : BaireClass 1 fun x : FData V k N H × SData k N ↦
        Function.update x.2.1 j (min (t x) H) :=
      ((BaireClass.of_continuous (continuous_fst.comp continuous_snd) 1).prodMk
        (ht.comp_left (continuous_id.min continuous_const))).comp_left
        (show Continuous fun p : (Fin k → ℝ) × ℝ ↦ Function.update p.1 j p.2 from
          continuous_pi fun i ↦ by
            by_cases hij : i = j
            · subst hij; simpa using continuous_snd
            · have he : (fun p : (Fin k → ℝ) × ℝ ↦ Function.update p.1 j p.2 i) =
                  fun p ↦ p.1 i := funext fun p ↦ Function.update_of_ne hij _ _
              rw [he]
              exact (continuous_apply i).comp continuous_fst)
    exact h1.mono (by norm_num)
  · refine BaireClass.pi fun w ↦ ?_
    exact (BaireClass.of_continuous ((continuous_apply (Function.update w j 0)).comp
      (continuous_fst.comp (continuous_snd.comp continuous_snd))) 2).mul (hsel (w j))
  · exact (ht.add (baireClass_const 1 ρ)).mono (by norm_num)

/-- **After `j` focus steps the step data have class `2j`.** -/
theorem baireClass_iterData (hG : Continuous G) (hS : Continuous S) :
    ∀ j : ℕ, BaireClass (2 * j) (iterData (V := V) (k := k) H G S ρ j) := by
  classical
  intro j
  induction j with
  | zero => exact baireClass_const 0 _
  | succ j ih =>
    by_cases h : j < k
    · have hpair : BaireClass (2 * j) fun e : FData V k N H ↦ (e, iterData H G S ρ j e) :=
        (BaireClass.of_continuous continuous_id _).prodMk ih
      have hc := hpair.comp (baireClass_stepFn H ρ hG hS ⟨j, h⟩)
      have he : iterData (V := V) (k := k) H G S ρ (j + 1) =
          (fun x : FData V k N H × SData k N ↦ stepFn H G S ρ ⟨j, h⟩ x.1 x.2) ∘
            fun e ↦ (e, iterData H G S ρ j e) := by
        funext e
        simp [iterData, h]
      rw [he, show 2 * (j + 1) = 2 + 2 * j by ring]
      exact hc
    · have he : iterData (V := V) (k := k) H G S ρ (j + 1) = iterData H G S ρ j := by
        funext e
        simp [iterData, h]
      rw [he]
      exact ih.mono (by omega)

/-- **The path functional has class `2k`.** -/
theorem baireClass_pathFn (hG : Continuous G) (hS : Continuous S) :
    BaireClass (2 * k) (pathFn (V := V) (k := k) H G S ρ) :=
  ((BaireClass.of_continuous continuous_id _).prodMk
    (baireClass_iterData H ρ hG hS k)).comp_left continuous_stepPath

/-- **Action by `H` has class `2k + 1`.** -/
theorem baireClass_actFn (hG : Continuous G) (hS : Continuous S) {GA : V → Fin N → ℝ}
    (hGA : Continuous GA) :
    BaireClass (2 * k + 1) (actFn (V := V) (k := k) H G S ρ GA) := by
  rw [add_comm]
  exact (baireClass_pathFn H ρ hG hS).comp (baireClass_reached (H := (H : ℝ)) (continuous_gmax hGA))

/-- **Each first action label has class `2k + 2`.** -/
theorem baireClass_markFn (hG : Continuous G) (hS : Continuous S) {GA SA : V → Fin N → ℝ}
    (hGA : Continuous GA) (hSA : Continuous SA) (l : Fin N) :
    BaireClass (2 * k + 2) (markFn (V := V) (k := k) H G S ρ GA SA l) := by
  have hp := baireClass_pathFn (V := V) (k := k) H ρ hG hS
  have hpt : BaireClass (2 * k + 1) fun e : FData V k N H ↦
      hitTime (gmax GA) H (pathFn H G S ρ e, 0) := by
    rw [add_comm]
    exact hp.comp ((baireClass_hitTime (continuous_gmax hGA) H.2).comp_right
      (continuous_id.prodMk continuous_const))
  have hv : BaireClass (2 * k + 1) fun e : FData V k N H ↦
      evalAt H.2 (pathFn H G S ρ e) (hitTime (gmax GA) H (pathFn H G S ρ e, 0)) :=
    ((hp.mono (by omega)).prodMk hpt).comp_left (continuous_evalAt H.2)
  have hw : BaireClass (2 * k + 2) fun e : FData V k N H ↦ priorityWeight GA SA
      (evalAt H.2 (pathFn H G S ρ e) (hitTime (gmax GA) H (pathFn H G S ρ e, 0))) l := by
    rw [show 2 * k + 2 = 1 + (2 * k + 1) by ring]
    exact hv.comp (baireClass_priorityWeight hGA hSA l)
  exact ((baireClass_actFn H ρ hG hS hGA).mono (by omega)).mul hw

/-! ### Values -/

theorem priorityWeight_mem (G S : V → Fin N → ℝ) (v : V) (i : Fin N) :
    priorityWeight G S v i ∈ Icc (0 : ℝ) 1 := by
  classical
  rw [priorityWeight_eq]
  split_ifs <;> simp

theorem actFn_mem (G S : V → Fin N → ℝ) (GA : V → Fin N → ℝ) (e : FData V k N H) :
    actFn H G S ρ GA e ∈ Icc (0 : ℝ) 1 := by
  unfold actFn
  by_cases h : pathFn H G S ρ e ∈ reachedSet (gmax GA) H
  · simp [h]
  · simp [h]

theorem markFn_mem (G S : V → Fin N → ℝ) (GA SA : V → Fin N → ℝ) (l : Fin N)
    (e : FData V k N H) :
    markFn H G S ρ GA SA l e ∈ Icc (0 : ℝ) 1 := by
  unfold markFn
  have h1 := actFn_mem H ρ G S GA e
  have h2 := priorityWeight_mem GA SA (evalAt H.2 (pathFn H G S ρ e)
    (hitTime (gmax GA) H (pathFn H G S ρ e, 0))) l
  exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans (by norm_num)⟩

end
end MindFormal.A1067NativeFlowKernel
