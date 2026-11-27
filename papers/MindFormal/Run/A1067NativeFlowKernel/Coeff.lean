/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.GroupsWorld.PhysicalNative
import MindFormal.Tools.A1067NativeFlowKernel.Stability
import MindFormal.Equations.AssembledRegularity
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! **The localized coefficients of an admitted mind** (P3-12 §1.1, P3-61 C.2). The complete drift
of Equations I–III and D4, with the presence derivative computed from the presence function, is
extended off the physical domain by the library's primitive retractions, and the loading by its
mode interpolation; both are then locally Lipschitz jointly in input, attention mode and state. At
an input bound `U` and a state radius `R`, clamping the input, the mode and the state into a fixed
compact set gives coefficients that are bounded and Lipschitz with one constant, uniformly in the
time-dependent input and mode they read; they are also Lipschitz in that input and mode. On a
physical state of size at most `R`, a nonnegative input of size at most `U` and a binary mode they
are the mind's own drift and loading. These are proof devices, not admitted capped minds. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open MeasureTheory Set GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology

variable {N n p q m : ℕ}

/-- The state coordinates of a mind. -/
abbrev Idx (N n p q : ℕ) := CoordinateIndex (Fin N) n (Fin p) (Fin q)

/-- The state space of a mind. -/
abbrev St (N n p q : ℕ) := MindState (Fin N) n (Fin p) (Fin q)

/-- Entries of a Hilbert loading. -/
def loadEntries {I J : Type*} (h : HilbertLoading I J) : I → J → ℝ := fun c j ↦ h c j

theorem norm_loadEntries_le {I J : Type*} [Fintype I] [Fintype J] (h : HilbertLoading I J) :
    ‖loadEntries h‖ ≤ ‖h‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun c ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
  calc ‖h c j‖ ≤ ‖h c‖ := lp.norm_apply_le_norm (by norm_num) _ _
    _ ≤ ‖h‖ := PiLp.norm_apply_le h c

theorem lipschitz_loadEntries {I J : Type*} [Fintype I] [Fintype J] :
    LipschitzWith 1 (loadEntries (I := I) (J := J)) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have : loadEntries a - loadEntries b = loadEntries (a - b) := rfl
  rw [this]
  exact norm_loadEntries_le _

variable (I : EquationInstance N n (Fin p) (Fin q) (Fin m)) (hI : HSInstanceAdmission I)

/-- **The extended native coefficient map**: drift and loading entries at input, mode and state. -/
def nativeMap (a : (Fin N → ℝ) × (Fin N → ℝ) × St N n p q) :
    St N n p q × (Idx N n p q → Fin m → ℝ) :=
  (assembledDrift (extendMindData I.drift) a.1 a.2.1 a.2.2, loadEntries (hI.nativeLoading.amp a))

theorem nativeMap_locallyLipschitz : LocallyLipschitz (nativeMap I hI) := by
  have hd := assembledDrift_localLipschitz (extendMindData I.drift)
    (extendMindData_regular I.drift hI.physical_regular)
  have ha := (lipschitz_loadEntries (I := Idx N n p q) (J := Fin m)).locallyLipschitz.comp
    hI.nativeLoading.regular
  exact hd.prodMk ha

/-- The mode clamped into `[0, 1]` coordinatewise. -/
def clampUnit (v : Fin N → ℝ) : Fin N → ℝ := fun i ↦ max 0 (min 1 (v i))

theorem clampUnit_lipschitz : LipschitzWith 1 (clampUnit (N := N)) := by
  have hs : LipschitzWith 1 (fun t : ℝ ↦ max 0 (min 1 t)) :=
    (LipschitzWith.id.const_min 1).const_max 0
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  exact (hs.dist_le_mul (a i) (b i)).trans (by simpa using dist_le_pi_dist a b i)

theorem norm_clampUnit_le (v : Fin N → ℝ) : ‖clampUnit v‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    simp only [clampUnit, Real.norm_eq_abs]
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)

theorem clampUnit_of_binary {v : Fin N → ℝ} (hv : ∀ i, v i ∈ ({0, 1} : Set ℝ)) :
    clampUnit v = v := by
  funext i
  have h := hv i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h
  · simp [clampUnit, h]
  · simp only [clampUnit, h, min_self]
    exact max_eq_right zero_le_one

/-- The clamped argument at input bound `U` and state radius `R`. -/
def clampArg (U R : ℝ≥0) (a : (Fin N → ℝ) × (Fin N → ℝ) × St N n p q) :
    (Fin N → ℝ) × (Fin N → ℝ) × St N n p q :=
  (clampBox U a.1, clampUnit a.2.1, clampBox R a.2.2)

theorem clampArg_lipschitz (U R : ℝ≥0) :
    LipschitzWith 1 (clampArg (N := N) (n := n) (p := p) (q := q) U R) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul]
  simp only [clampArg, Prod.dist_eq]
  refine max_le_max ((clampBox_lipschitz U).dist_le_mul _ _ |>.trans (by simp))
    (max_le_max ((clampUnit_lipschitz).dist_le_mul _ _ |>.trans (by simp))
      ((clampBox_lipschitz R).dist_le_mul _ _ |>.trans (by simp)))

/-- The compact set the clamped arguments lie in. -/
def argBall (U R : ℝ≥0) : Set ((Fin N → ℝ) × (Fin N → ℝ) × St N n p q) :=
  Metric.closedBall 0 (max U (max 1 R))

theorem clampArg_mem (U R : ℝ≥0) (a : (Fin N → ℝ) × (Fin N → ℝ) × St N n p q) :
    clampArg U R a ∈ argBall U R := by
  simp only [argBall, Metric.mem_closedBall, dist_zero_right, clampArg, Prod.norm_def,
    max_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact (mem_closedBall_zero_iff.mp (clampBox_mem U a.1)).trans (le_max_left _ _)
  · exact (norm_clampUnit_le _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (mem_closedBall_zero_iff.mp (clampBox_mem R a.2.2)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- The Lipschitz constant of the native map on the compact argument set. -/
def mapLip (U R : ℝ≥0) : ℝ≥0 :=
  (LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall (0 :
    (Fin N → ℝ) × (Fin N → ℝ) × St N n p q) (max U (max 1 R)))
    (nativeMap_locallyLipschitz I hI).locallyLipschitzOn).choose

theorem mapLip_spec (U R : ℝ≥0) :
    LipschitzOnWith (mapLip I hI U R) (nativeMap I hI) (argBall U R) :=
  (LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall (0 :
    (Fin N → ℝ) × (Fin N → ℝ) × St N n p q) (max U (max 1 R)))
    (nativeMap_locallyLipschitz I hI).locallyLipschitzOn).choose_spec

/-- A bound of the native map on the compact argument set. -/
def mapBound (U R : ℝ≥0) : ℝ≥0 :=
  ⟨max 0 ((isCompact_closedBall (0 : (Fin N → ℝ) × (Fin N → ℝ) × St N n p q)
    (max U (max 1 R))).exists_bound_of_continuousOn
      (nativeMap_locallyLipschitz I hI).continuous.continuousOn).choose, le_max_left _ _⟩

theorem mapBound_spec (U R : ℝ≥0) {a : (Fin N → ℝ) × (Fin N → ℝ) × St N n p q}
    (ha : a ∈ argBall U R) : ‖nativeMap I hI a‖ ≤ mapBound I hI U R :=
  (((isCompact_closedBall (0 : (Fin N → ℝ) × (Fin N → ℝ) × St N n p q)
    (max U (max 1 R))).exists_bound_of_continuousOn
      (nativeMap_locallyLipschitz I hI).continuous.continuousOn).choose_spec a ha).trans
        (le_max_right _ _)

/-- The clamped native map: Lipschitz with one constant everywhere, and bounded. -/
def clampedMap (U R : ℝ≥0) (a : (Fin N → ℝ) × (Fin N → ℝ) × St N n p q) :
    St N n p q × (Idx N n p q → Fin m → ℝ) :=
  nativeMap I hI (clampArg U R a)

theorem clampedMap_lipschitz (U R : ℝ≥0) :
    LipschitzWith (mapLip I hI U R) (clampedMap I hI U R) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  refine ((mapLip_spec I hI U R).dist_le_mul _ (clampArg_mem U R a) _ (clampArg_mem U R b)).trans ?_
  gcongr
  simpa using (clampArg_lipschitz U R).dist_le_mul a b

theorem norm_clampedMap_le (U R : ℝ≥0) (a : (Fin N → ℝ) × (Fin N → ℝ) × St N n p q) :
    ‖clampedMap I hI U R a‖ ≤ mapBound I hI U R :=
  mapBound_spec I hI U R (clampArg_mem U R a)

/-- **On physical arguments the clamped map is the mind's own drift and loading.** -/
theorem clampedMap_native {U R : ℝ≥0} {u v : Fin N → ℝ} {s : St N n p q}
    (hu : 0 ≤ u) (huU : ‖u‖ ≤ U) (hv : ∀ i, v i ∈ ({0, 1} : Set ℝ)) (hs : PhysicalMindState s)
    (hsR : ‖s‖ ≤ R) :
    clampedMap I hI U R (u, v, s) =
      (assembledDrift I.drift u v s, fun c j ↦ I.amplitude (s, u, v) c j) := by
  have hcu : clampBox U u = u := clampBox_of_mem (mem_closedBall_zero_iff.mpr huU)
  have hcs : clampBox R s = s := clampBox_of_mem (mem_closedBall_zero_iff.mpr hsR)
  simp only [clampedMap, clampArg, hcu, hcs, clampUnit_of_binary hv, nativeMap]
  refine Prod.ext (extendMindData_drift_eq I.drift u v s hu hv hs.2) ?_
  funext c j
  exact hI.nativeLoading_eq u v s hu hv hs c j

end
end MindFormal.A1067NativeFlowKernel
