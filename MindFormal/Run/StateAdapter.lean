import MindFormal.Run.StateExit
import MindFormal.Run.ChapterBundles
import MindFormal.Tools.BoundedStateNoise
set_option linter.style.header false

/-!
02.12: **the run adapter for noise that depends on the state.** An admitted instance carries its own
amplitude (C3): a function of the physical state, the nonnegative input and the binary focus. The
adapter reads it at every argument (`EquationInstance.extendedAmplitude`): the state through the
physical retraction, the input through its positive part, and the focus by weighting the binary
focus vectors with the mode weights of its coordinates. On the amplitude's own domain the two agree;
the reading keeps C1's regularity, its bound on the activity rows, its linear growth and its zero
trace rows, and a bound on a row where the state and input are bounded bounds the reading's row
there. With the instance's ground, world and start (square integrable), a horizon, a truncation
radius, an input clamp, an allowance and each row's loading bound over the truncation
(`StateExperiment`), it builds the bridge's data (`StateExperiment.bridge`) and the experiment
whose noise is the state's own driver with the exponential failure of its bounded rows
(`StateExperiment.toNoise`, at `boundedStateCase`; `StateLearning` for a learning application). At
the experiment, up to the truncation's exit the run is the state and on its own noise
(`StateExperiment.onOwnNoise_of_inside`, `onOwnNoise_of_exit`), and each row of the noise has the
exponential tail of its loading bound over the truncation (`StateExperiment.driver_tail`).
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

/-! ### Local Lipschitz algebra for vector values -/

/-- A real locally Lipschitz function times a vector one is locally Lipschitz. -/
theorem localLipschitz_smul {E V : Type*} [PseudoMetricSpace E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : E → ℝ} {g : E → V} (hf : LocallyLipschitz f)
    (hg : LocallyLipschitz g) : LocallyLipschitz (fun z ↦ f z • g z) :=
  (show ContDiff ℝ 1 (fun z : ℝ × V ↦ z.1 • z.2) by fun_prop).locallyLipschitz.comp
    (hf.prodMk hg)

/-- A finite sum of locally Lipschitz vector functions is locally Lipschitz. -/
theorem localLipschitz_vsum {E ι V : Type*} [PseudoMetricSpace E] [Fintype ι]
    [SeminormedAddCommGroup V] {f : ι → E → V} (hf : ∀ i, LocallyLipschitz (f i)) :
    LocallyLipschitz (fun z ↦ ∑ i, f i z) := by
  classical
  have h (s : Finset ι) : LocallyLipschitz (fun z ↦ ∑ i ∈ s, f i z) := by
    induction s using Finset.induction_on with
    | empty => simpa using (LocallyLipschitz.const (0 : V) : LocallyLipschitz (fun _ : E ↦ (0 : V)))
    | @insert j s hj ih => simpa [Finset.sum_insert hj] using (hf j).add ih
  exact h Finset.univ

/-- A finite product of locally Lipschitz real functions is locally Lipschitz. -/
theorem localLipschitz_finsetProd {E ι : Type*} [PseudoMetricSpace E] (s : Finset ι)
    {f : ι → E → ℝ} (hf : ∀ i, LocallyLipschitz (f i)) :
    LocallyLipschitz (fun z ↦ ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LocallyLipschitz.const (1 : ℝ) : LocallyLipschitz (fun _ : E ↦ (1 : ℝ)))
  | @insert j s hj ih => simpa [Finset.prod_insert hj] using localLipschitz_real_mul (hf j) ih

/-! ### The instance's amplitude at every argument -/

section Extension

variable {N n : ℕ} {T Λ J : Type*}

theorem modeWeight_mem (q : ℝ) : 0 ≤ modeWeight q ∧ modeWeight q ≤ 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

theorem modeWeight_of_mem {q : ℝ} (hq : q ∈ ({0, 1} : Set ℝ)) : modeWeight q = q := by
  rcases hq with rfl | hq
  · norm_num [modeWeight]
  · rw [Set.mem_singleton_iff] at hq
    subst hq
    norm_num [modeWeight]

/-- 02.12, C3: the binary focus vector of a set of contents. -/
def focusVector (S : Finset (Fin N)) : Fin N → ℝ := fun i ↦ if i ∈ S then 1 else 0

/-- 02.12, C3: the weight of the focus set `S` at a real focus argument `q`: the mode weights of
the contents in `S` times one minus those of the contents outside it. -/
def focusWeight (q : Fin N → ℝ) (S : Finset (Fin N)) : ℝ :=
  (∏ i ∈ S, modeWeight (q i)) * ∏ i ∈ Sᶜ, (1 - modeWeight (q i))

theorem focusWeight_nonneg (q : Fin N → ℝ) (S : Finset (Fin N)) : 0 ≤ focusWeight q S :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (modeWeight_mem _).1)
    (Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr (modeWeight_mem _).2)

/-- The weights of all focus sets sum to one. -/
theorem sum_focusWeight (q : Fin N → ℝ) : ∑ S, focusWeight q S = 1 := by
  have h := Fintype.prod_add (fun i ↦ modeWeight (q i)) (fun i ↦ 1 - modeWeight (q i))
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  exact h.symm

/-- The focus set of a binary focus vector. -/
def focusSet (q : Fin N → ℝ) : Finset (Fin N) := Finset.univ.filter fun i ↦ q i = 1

theorem focusVector_focusSet {q : Fin N → ℝ} (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) :
    focusVector (focusSet q) = q := by
  funext i
  simp only [focusVector, focusSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hq i with h | h
  · rw [h]; norm_num
  · rw [Set.mem_singleton_iff] at h; rw [h]; norm_num

/-- On a binary focus vector, the weight is one at its own focus set and zero at every other. -/
theorem focusWeight_binary {q : Fin N → ℝ} (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (S : Finset (Fin N)) :
    focusWeight q S = if S = focusSet q then 1 else 0 := by
  have hw : ∀ i, modeWeight (q i) = q i := fun i ↦ modeWeight_of_mem (hq i)
  have h01 : ∀ i, q i ≠ 1 → q i = 0 := fun i h ↦ by
    rcases hq i with h' | h'
    · exact h'
    · exact absurd (Set.mem_singleton_iff.mp h') h
  unfold focusWeight
  simp only [hw]
  split_ifs with hS
  · subst hS
    rw [Finset.prod_eq_one, Finset.prod_eq_one, mul_one]
    · intro i hi
      simp only [focusSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [h01 i hi, sub_zero]
    · intro i hi
      simp only [focusSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ focusSet q) := by
      by_contra h
      push Not at h
      exact hS (Finset.ext h)
    simp only [focusSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hiS : i ∈ S
    · have hq1 : q i ≠ 1 := fun h ↦ hi ⟨fun _ ↦ h, fun _ ↦ hiS⟩
      rw [Finset.prod_eq_zero hiS (h01 i hq1), zero_mul]
    · have hq1 : q i = 1 := by
        by_contra h
        exact hi ⟨fun h' ↦ absurd h' hiS, fun h' ↦ absurd h' h⟩
      rw [Finset.prod_eq_zero (Finset.mem_compl.mpr hiS) (by rw [hq1, sub_self]), mul_zero]

/-- 02.12: the instance's arguments read from any argument with the focus set `S`: the physical
retraction of the state, the positive part of the input and the binary focus of `S`. -/
def instanceArgs (S : Finset (Fin N)) (a : MindArguments (Fin N) n T Λ) :
    InstanceArguments N n T Λ :=
  ((physicalRetract a.2.2).val, positiveVector a.1, focusVector S)

theorem instanceArgs_mem (S : Finset (Fin N)) (a : MindArguments (Fin N) n T Λ) :
    instanceArgs S a ∈ instanceArgumentDomain := by
  refine ⟨(physicalRetract a.2.2).property, positiveVector_properties.2.2.1 a.1, fun i ↦ ?_⟩
  change (if i ∈ S then (1 : ℝ) else 0) ∈ ({0, 1} : Set ℝ)
  split_ifs <;> simp

/-- **02.12, C3: the instance's amplitude at every argument**: the amplitude at the physical
retraction of the state and the positive part of the input, its binary focus branches weighted by
the mode weights of the focus argument. -/
def EquationInstance.extendedAmplitude (I : EquationInstance N n T Λ J) :
    MindArguments (Fin N) n T Λ → CoordinateIndex (Fin N) n T Λ → J → ℝ :=
  fun a ↦ ∑ S : Finset (Fin N), focusWeight a.2.1 S • I.amplitude (instanceArgs S a)

/-- **On the amplitude's own domain the reading is the amplitude**: at a physical state, a
nonnegative input and a binary focus. -/
theorem extendedAmplitude_eq (I : EquationInstance N n T Λ J) {a : MindArguments (Fin N) n T Λ}
    (hx : PhysicalMindState a.2.2) (hu : 0 ≤ a.1) (hq : ∀ i, a.2.1 i ∈ ({0, 1} : Set ℝ)) :
    I.extendedAmplitude a = I.amplitude (a.2.2, a.1, a.2.1) := by
  unfold EquationInstance.extendedAmplitude
  rw [Finset.sum_eq_single (focusSet a.2.1)]
  · simp only [focusWeight_binary hq, ↓reduceIte, one_smul, instanceArgs,
      physicalRetract_of_physical hx, positiveVector_properties.2.2.2 a.1 hu,
      focusVector_focusSet hq]
  · intro S _ hS
    simp only [focusWeight_binary hq, hS, ↓reduceIte, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

variable [Fintype T] [Fintype Λ]

/-- The physical retraction is one-Lipschitz. -/
theorem physicalRetract_lipschitz :
    LipschitzWith 1 (fun x : MindState (Fin N) n T Λ ↦ (physicalRetract x).val) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).mpr fun k ↦ ?_
  have hk := dist_le_pi_dist x y k
  rcases k with ij | (i | (iba | il))
  · exact hk
  · change dist (max (x (.inr (.inl i))) 0) (max (y (.inr (.inl i))) 0) ≤ _
    rw [Real.dist_eq] at hk ⊢
    exact (abs_max_sub_max_le_abs _ _ _).trans hk
  · exact hk
  · change dist (max (x (.inr (.inr (.inr il)))) 0) (max (y (.inr (.inr (.inr il)))) 0) ≤ _
    rw [Real.dist_eq] at hk ⊢
    exact (abs_max_sub_max_le_abs _ _ _).trans hk

theorem norm_physicalRetract_le (x : MindState (Fin N) n T Λ) :
    ‖(physicalRetract x).val‖ ≤ ‖x‖ := by
  have h := (physicalRetract_lipschitz (N := N) (n := n) (T := T) (Λ := Λ)).dist_le_mul x 0
  have h0 : (physicalRetract (0 : MindState (Fin N) n T Λ)).val = 0 := by
    funext k
    rcases k with ij | (i | (iba | il)) <;> simp [physicalRetract]
  rwa [h0, dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul] at h

theorem instanceArgs_lipschitz (S : Finset (Fin N)) :
    LipschitzWith 1 (instanceArgs (n := n) (T := T) (Λ := Λ) S) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  have h1 := physicalRetract_lipschitz.dist_le_mul a.2.2 b.2.2
  have h2 := positiveVector_properties.1.dist_le_mul a.1 b.1
  rw [NNReal.coe_one, one_mul] at h1 h2 ⊢
  simp only [instanceArgs, Prod.dist_eq, dist_self]
  refine max_le (h1.trans ((le_max_right _ _).trans (le_max_right _ _)))
    (max_le (h2.trans (le_max_left _ _)) (le_max_of_le_left dist_nonneg))

theorem norm_instanceArgs_le (S : Finset (Fin N)) (a : MindArguments (Fin N) n T Λ) :
    ‖instanceArgs S a‖ ≤ ‖a‖ + 1 := by
  have hv : ‖focusVector S‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    simp only [focusVector]
    split_ifs <;> simp
  have hx := norm_physicalRetract_le a.2.2
  have hu := positiveVector_properties.2.1 a.1
  have h1 : ‖a.1‖ ≤ ‖a‖ := norm_fst_le a
  have h2 : ‖a.2.2‖ ≤ ‖a‖ := (norm_snd_le a.2).trans (norm_snd_le a)
  have e : ‖instanceArgs S a‖ =
      max ‖(physicalRetract a.2.2).val‖ (max ‖positiveVector a.1‖ ‖focusVector S‖) := by
    simp only [instanceArgs, Prod.norm_def]
  rw [e]
  exact max_le (by linarith) (max_le (by linarith) (by linarith [norm_nonneg a]))

variable [Fintype J]

/-- The instance's amplitude read through the arguments of a focus set is locally Lipschitz. -/
theorem localLipschitz_amplitude_args (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (S : Finset (Fin N)) : LocallyLipschitz (fun a ↦ I.amplitude (instanceArgs S a)) := by
  intro x
  obtain ⟨L, hL⟩ := A.amplitude_lipschitz (‖x‖ + 2) (by positivity)
  refine ⟨L * 1, Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  refine hL.comp (instanceArgs_lipschitz S).lipschitzOnWith fun z hz ↦
    ⟨instanceArgs_mem S z, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 := norm_instanceArgs_le S z
  have h2 : dist z x < 1 := Metric.mem_ball.mp hz
  have h3 := norm_sub_norm_le z x
  rw [dist_eq_norm] at h2
  linarith

theorem localLipschitz_focusWeight (S : Finset (Fin N)) :
    LocallyLipschitz (fun a : MindArguments (Fin N) n T Λ ↦ focusWeight a.2.1 S) := by
  have hw : ∀ i, LocallyLipschitz (fun a : MindArguments (Fin N) n T Λ ↦ modeWeight (a.2.1 i)) :=
    fun i ↦ ((((LipschitzWith.eval i).comp (LipschitzWith.prod_fst.comp
      LipschitzWith.prod_snd)).locallyLipschitz.max_const 0).min_const 1)
  exact localLipschitz_real_mul (localLipschitz_finsetProd S hw)
    (localLipschitz_finsetProd Sᶜ fun i ↦ (LocallyLipschitz.const 1).sub (hw i))

/-- The reading is locally Lipschitz (C1). -/
theorem extendedAmplitude_regular {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) :
    LocallyLipschitz I.extendedAmplitude :=
  localLipschitz_vsum fun S ↦ localLipschitz_smul (localLipschitz_focusWeight S)
    (localLipschitz_amplitude_args I A S)

/-- The reading loads no trace row (D12). -/
theorem extendedAmplitude_trace {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (a : MindArguments (Fin N) n T Λ) (i : Fin N) (l : Λ) :
    I.extendedAmplitude a (.inr (.inr (.inr (i, l)))) = 0 := by
  funext j
  simp only [EquationInstance.extendedAmplitude, Finset.sum_apply, Pi.smul_apply,
    A.trace_noise_zero, smul_zero, Finset.sum_const_zero, Pi.zero_apply]

/-- The reading's activity rows are bounded, by the admission's bound (C1). -/
theorem extendedAmplitude_activity_le {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) :
    ∃ G : ℝ≥0, ∀ a i k, |I.extendedAmplitude a (.inr (.inl i)) k| ≤ G := by
  obtain ⟨K, hK⟩ := A.activity_amplitude_bounded
  refine ⟨⟨max K 0, le_max_right _ _⟩, fun a i k ↦ ?_⟩
  change |(∑ S : Finset (Fin N), focusWeight a.2.1 S • I.amplitude (instanceArgs S a))
    (.inr (.inl i)) k| ≤ max K 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ S, |focusWeight a.2.1 S * I.amplitude (instanceArgs S a) (.inr (.inl i)) k|
      ≤ ∑ S, focusWeight a.2.1 S * max K 0 := Finset.sum_le_sum fun S _ ↦ by
        rw [abs_mul, abs_of_nonneg (focusWeight_nonneg _ _)]
        refine mul_le_mul_of_nonneg_left ?_ (focusWeight_nonneg _ _)
        have h := norm_le_pi_norm (I.amplitude (instanceArgs S a) (.inr (.inl i))) k
        rw [Real.norm_eq_abs] at h
        exact (h.trans (hK _ (instanceArgs_mem S a) i)).trans (le_max_left _ _)
    _ = max K 0 := by rw [← Finset.sum_mul, sum_focusWeight, one_mul]

/-- The reading grows at most linearly (C1). -/
theorem extendedAmplitude_growth {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) :
    ∃ Ka : ℝ≥0, ∀ a, ‖I.extendedAmplitude a‖ ≤ Ka * (1 + ‖a‖) := by
  obtain ⟨K, hK0, hK⟩ := A.amplitude_growth
  refine ⟨⟨2 * K, by positivity⟩, fun a ↦ ?_⟩
  change ‖∑ S : Finset (Fin N), focusWeight a.2.1 S • I.amplitude (instanceArgs S a)‖ ≤ 2 * K * _
  refine (norm_sum_le _ _).trans ?_
  calc ∑ S, ‖focusWeight a.2.1 S • I.amplitude (instanceArgs S a)‖
      ≤ ∑ S, focusWeight a.2.1 S * (K * (2 + ‖a‖)) := Finset.sum_le_sum fun S _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (focusWeight_nonneg _ _)]
        refine mul_le_mul_of_nonneg_left ((hK _ (instanceArgs_mem S a)).trans ?_)
          (focusWeight_nonneg _ _)
        have := norm_instanceArgs_le S a
        exact mul_le_mul_of_nonneg_left (by linarith) hK0
    _ = K * (2 + ‖a‖) := by rw [← Finset.sum_mul, sum_focusWeight, one_mul]
    _ ≤ 2 * K * (1 + ‖a‖) := by nlinarith [norm_nonneg a]

/-- **A row of the reading is bounded where the amplitude's is**: if row `c` of the amplitude has
squared size at most `G²` at every admissible argument whose state has size at most `R` and whose
input at most `U`, so has the reading's at every argument with state and input so bounded (the
focus weights average the binary branches). -/
theorem extendedAmplitude_row_le (I : EquationInstance N n T Λ J)
    {c : CoordinateIndex (Fin N) n T Λ} {G R U : ℝ}
    (hrow : ∀ z ∈ instanceArgumentDomain, ‖z.1‖ ≤ R → ‖z.2.1‖ ≤ U →
      ∑ k, (I.amplitude z c k) ^ 2 ≤ G ^ 2)
    {a : MindArguments (Fin N) n T Λ} (hx : ‖a.2.2‖ ≤ R) (hu : ‖a.1‖ ≤ U) :
    ∑ k, (I.extendedAmplitude a c k) ^ 2 ≤ G ^ 2 := by
  have hjen : ∀ k, (I.extendedAmplitude a c k) ^ 2 ≤
      ∑ S, focusWeight a.2.1 S * (I.amplitude (instanceArgs S a) c k) ^ 2 := by
    intro k
    have h := (Even.convexOn_pow (𝕜 := ℝ) even_two).map_sum_le
      (t := (Finset.univ : Finset (Finset (Fin N)))) (w := fun S ↦ focusWeight a.2.1 S)
      (p := fun S ↦ I.amplitude (instanceArgs S a) c k) (fun S _ ↦ focusWeight_nonneg _ _)
      (sum_focusWeight _) (fun _ _ ↦ Set.mem_univ _)
    simpa [EquationInstance.extendedAmplitude, Finset.sum_apply, smul_eq_mul] using h
  calc ∑ k, (I.extendedAmplitude a c k) ^ 2
      ≤ ∑ k, ∑ S, focusWeight a.2.1 S * (I.amplitude (instanceArgs S a) c k) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hjen k
    _ = ∑ S, focusWeight a.2.1 S * ∑ k, (I.amplitude (instanceArgs S a) c k) ^ 2 := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ S, focusWeight a.2.1 S * G ^ 2 := Finset.sum_le_sum fun S _ ↦
        mul_le_mul_of_nonneg_left (hrow _ (instanceArgs_mem S a)
          ((norm_physicalRetract_le _).trans hx) ((positiveVector_properties.2.1 _).trans hu))
          (focusWeight_nonneg _ _)
    _ = G ^ 2 := by rw [← Finset.sum_mul, sum_focusWeight, one_mul]

end Extension

/-! ### The amplitude along the bridge's state -/

namespace StateMindData

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J] {M : StateMindData Ω N n T Λ J}

/-- A later stage's amplitude is an earlier one's up to the earlier one's next switch. -/
theorem stage_amp_eq {ω : Ω} {k m : ℕ} (hkm : k + 1 ≤ m) {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) ≤ (M.stage (k + 1)).time ω) (x : MindState (Fin N) n T Λ) :
    (M.stage m).coeff.amp (s, ω) x = (M.stage k).coeff.amp (s, ω) x := by
  induction m, hkm using Nat.le_induction with
  | base => exact ((M.stage k).next_coeff_of_le hs x).2
  | succ m hm ih =>
    rw [← ih]
    exact ((M.stage m).next_coeff_of_le (hs.trans (M.stage_time_mono (m := m + 1) (by omega) ω))
      x).2

/-- After its switch, a stage's amplitude is its piece's. -/
theorem stage_amp_piece {ω : Ω} (k : ℕ) {s : ℝ≥0} (hs : (M.stage k).time ω < (s : WithTop ℝ≥0))
    (x : MindState (Fin N) n T Λ) :
    (M.stage k).coeff.amp (s, ω) x =
      M.amp (M.pieceArgs (M.stage k).time (M.stage k).hist (s, ω) x) := by
  cases k with
  | zero => rfl
  | succ k =>
    change (M.stage k).next.coeff.amp (s, ω) x =
      M.amp (M.pieceArgs (M.stage k).next.time (M.stage k).next.hist (s, ω) x)
    have hm : (s, ω) ∉ ItoFiltration.stopSet (M.stage k).nextTime := not_le.mpr hs
    simp [Stage.next, ItoFiltration.LocalCoeff.switchAt, hm, piece]

/-- **Every stage's amplitude row is bounded where the mind's is at the pieces' arguments**: at
states in the ball of the radius and inputs within the clamp. -/
theorem stage_amp_row_le {c : CoordinateIndex (Fin N) n T Λ} {G : ℝ}
    (hrow : ∀ a : MindArguments (Fin N) n T Λ, ‖a.2.2‖ ≤ M.radius → ‖a.1‖ ≤ M.inputBound →
      ∑ l, (M.amp a c l) ^ 2 ≤ G ^ 2) (k : ℕ) (z : ℝ≥0 × Ω) (x : MindState (Fin N) n T Λ) :
    ∑ l, ((M.stage k).coeff.amp z x c l) ^ 2 ≤ G ^ 2 := by
  classical
  have hpiece : ∀ {θ : Ω → WithTop ℝ≥0} (h : Ω → ClockHistories N),
      ∑ l, (M.amp (M.pieceArgs θ h z x) c l) ^ 2 ≤ G ^ 2 := fun h ↦
    hrow _ (mem_closedBall_zero_iff.mp (clampBox_mem _ _))
      (mem_closedBall_zero_iff.mp (clampBox_mem _ _))
  induction k with
  | zero => exact hpiece _
  | succ k ih =>
    change ∑ l, ((if z ∈ ItoFiltration.stopSet (M.stage k).nextTime
      then (M.stage k).coeff.amp z x
      else M.amp (M.pieceArgs (M.stage k).nextTime (M.stage k).nextHist z x)) c l) ^ 2 ≤ G ^ 2
    split_ifs
    · exact ih
    · exact hpiece _

variable (M) in
/-- **02.12, C3: the state's noise is the amplitude at its own native records, at each time it is
inside the truncation**: almost surely, at almost every positive time at which the state lies in
the ball of the truncation radius and its world input within the clamp, the final stage's amplitude
along its state is the mind's amplitude read at the world input of its own action record and the
pulse of its own focus record. -/
theorem amp_own_at :
    ∀ᵐ ω ∂M.μ, ∀ᵐ s ∂timeMeasure, 0 < s → ‖M.finalStage.state s ω‖ ≤ M.radius →
      ‖strictPastInput M.world s (M.finalStage.records ω false) ω‖ ≤ M.inputBound →
      M.finalStage.coeff.amp (s, ω) (M.finalStage.state s ω) =
        M.amp (strictPastInput M.world s (M.finalStage.records ω false) ω,
          historyPulse (M.pause true) (M.finalStage.records ω true) s,
          M.finalStage.state s ω) := by
  classical
  filter_upwards [M.ae_agree] with ω hag
  have hpv : ∀ k : ℕ, ∀ᵐ s : ℝ≥0 ∂timeMeasure,
      predVersion (pieceInput M.world M.inputBound (M.stage k).time (M.stage k).hist) (s, ω) =
        pieceInput M.world M.inputBound (M.stage k).time (M.stage k).hist s ω ∧
      predVersion (piecePulse (M.pause true) (M.stage k).time (M.stage k).hist) (s, ω) =
        piecePulse (M.pause true) (M.stage k).time (M.stage k).hist s ω := fun k ↦
    (ae_predVersion_eq (norm_pieceInput_le _ _ _ _) (measurable_pieceInput_time M.causal _ _ _)
      ω).and (ae_predVersion_eq (norm_piecePulse_le _ _ _) (measurable_piecePulse_time _ _ _) ω)
  have hpt : ∀ k : ℕ, ∀ᵐ s : ℝ≥0 ∂timeMeasure, ((s : ℝ≥0) : WithTop ℝ≥0) ≠ (M.stage k).time ω := by
    intro k
    by_cases htop : (M.stage k).time ω = ⊤
    · exact Eventually.of_forall fun s ↦ by rw [htop]; exact WithTop.coe_ne_top
    · obtain ⟨θ0, hθ0⟩ := WithTop.ne_top_iff_exists.mp htop
      have hz : ∀ᵐ s : ℝ≥0 ∂timeMeasure, s ≠ θ0 := by
        refine ae_iff.mpr ?_
        simpa using MathFin.ItoIntegralL2.timeMeasure_singleton θ0
      filter_upwards [hz] with s hs
      rw [← hθ0]
      exact fun h ↦ hs (WithTop.coe_injective h)
  filter_upwards [ae_all_iff.mpr hpv, ae_all_iff.mpr hpt] with s hs1 hs2 hs0 hbR hbU
  have hone : 1 ≤ M.stages := by simp [stages]
  have hsK : (s : WithTop ℝ≥0) ≤ (M.stage (M.stages - 1 + 1)).time ω := by
    rw [show M.stages - 1 + 1 = M.stages by omega]
    rw [show (M.stage M.stages).time ω = ⊤ from finalStage_time hag]
    exact le_top
  have hex : ∃ k, (s : WithTop ℝ≥0) ≤ (M.stage (k + 1)).time ω := ⟨_, hsK⟩
  have hk1 : (s : WithTop ℝ≥0) ≤ (M.stage (Nat.find hex + 1)).time ω := Nat.find_spec hex
  have hkK : Nat.find hex + 1 ≤ M.stages := by
    have := Nat.find_min' hex hsK
    omega
  have hk0 : (M.stage (Nat.find hex)).time ω < (s : WithTop ℝ≥0) := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]
      change ((0 : ℝ≥0) : WithTop ℝ≥0) < s
      exact WithTop.coe_lt_coe.mpr hs0
    · have hm := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hm
      exact not_le.mp hm
  set k := Nat.find hex
  have hb' : _ ∧ _ := ⟨hbR, hbU⟩
  have hlt : (s : WithTop ℝ≥0) < (M.stage (k + 1)).time ω := lt_of_le_of_ne hk1 (hs2 (k + 1))
  have hstate := stage_state_eq hag hkK
  have hinv := stage_inv hag k
  have hacc1 : ∀ c j, SlotFull (((M.stage k).hist ω c).val.val j) →
      ((M.stage k).hist ω c).val.val j = (M.finalStage.records ω c).val j := by
    intro c j hf
    obtain ⟨h1, h2⟩ := hinv.1 c j hf
    rw [h1]
    have hf' : SlotFull (((M.stage k).records ω c).val j) := by rw [← h1]; exact hf
    have h2' : slotTime (((M.stage k).records ω c).val j) ≤ (M.stage (k + 1)).time ω := by
      rw [← h1]
      exact h2.trans ((M.stage k).le_next ω)
    exact (M.records_transfer (M.stage k).cont M.finalStage.cont hstate c j hf' h2').symm
  have hacc2 : ∀ c j, SlotFull ((M.finalStage.records ω c).val j) →
      slotTime ((M.finalStage.records ω c).val j) < (M.stage (k + 1)).time ω →
        SlotFull (((M.stage k).hist ω c).val.val j) := by
    intro c j hf hlt'
    have htr : ((M.stage k).records ω c).val j = (M.finalStage.records ω c).val j :=
      M.records_transfer M.finalStage.cont (M.stage k).cont (fun t ht ↦ (hstate t ht).symm) c j
        hf hlt'.le
    have hf' : SlotFull (((M.stage k).records ω c).val j) := by rw [htr]; exact hf
    have hlt'' : slotTime (((M.stage k).records ω c).val j) < (M.stage k).next.time ω := by
      rw [htr]
      exact hlt'
    exact (M.stage k).accepted hinv c j hf' hlt''
  have hpast : actionPast s ((M.stage k).hist ω false).val =
      actionPast s (M.finalStage.records ω false) :=
    actionPast_eq_of_accept ((M.stage k).hist ω false).property
      (pathRecord_chronological _ _ _ _ _ _) (hacc1 false) (hacc2 false) hk1
  have hpulse : historyPulse (M.pause true) ((M.stage k).hist ω true).val s =
      historyPulse (M.pause true) (M.finalStage.records ω true) s :=
    historyPulse_eq_of_accept (pathRecord_chronological _ _ _ _ _ _) (hacc1 true) (hacc2 true)
      _ hlt
  change (M.stage M.stages).coeff.amp (s, ω) _ = _
  rw [stage_amp_eq hkK hk1, stage_amp_piece k hk0]
  obtain ⟨hu, hq⟩ := hs1 k
  simp only [pieceArgs]
  rw [hu, hq]
  simp only [pieceInput, piecePulse, ite_eq_left hk0]
  have hin : strictPastInput M.world s ((M.stage k).hist ω false).val ω =
      strictPastInput M.world s (M.finalStage.records ω false) ω := by
    simp only [strictPastInput, hpast]
  rw [hin, hpulse, clampBox_of_mem (mem_closedBall_zero_iff.mpr hb'.2),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr hb'.2),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr (by exact_mod_cast norm_historyPulse_le _ _ _)),
    clampBox_of_mem (mem_closedBall_zero_iff.mpr hb'.1)]

end StateMindData

/-! ### The experiment -/

/-- **02.12: admission-and-adapter inputs for noise that depends on the state**: the instance with
its own amplitude (C3), its admission, the ground, the world, the start (square integrable), and the
bridge's truncation: a horizon, a radius, a clamp on the world input, an allowance of the noise
at given source levels, and the loading bound of each row over the truncation. The reference, the
controls and chapter-specific steps are not fields here. -/
structure StateExperiment (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] where
  mind : EquationInstance N n T Λ J
  admission : InstanceAdmission mind
  ground : EquationGround Ω J
  completed : CompletedEquationGround ground
  world : ConstructedWorld mind ground
  start : EquationStart ground N n T Λ
  start_sq : MemLp (fun z ↦ (start.state z).val) 2 ground.μ
  horizon : ℝ≥0
  radius : ℝ≥0
  radius_pos : 0 < radius
  inputBound : ℝ≥0
  allow : (J → ℝ) → CoordinateIndex (Fin N) n T Λ → ℝ
  allow_pos : ∀ a, (∀ j, 0 < a j) → ∀ i, 0 < allow a i
  /-- The loading bound of each row over the truncation: at admissible arguments whose state lies
  in the ball of the radius and whose input lies within the clamp. -/
  bound : CoordinateIndex (Fin N) n T Λ → ℝ
  bound_pos : ∀ c, 0 < bound c
  amp_bound : ∀ c, ∀ z ∈ instanceArgumentDomain, ‖z.1‖ ≤ radius → ‖z.2.1‖ ≤ inputBound →
    ∑ k, (mind.amplitude z c k) ^ 2 ≤ bound c ^ 2

namespace StateExperiment

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- 02.12: the bridge's data computed from the experiment: the ground's sources, the instance's
coefficients with the canonical presence gradient, its amplitude read at every argument, its world,
start, reads and pauses, the experiment's truncation, and the activity floor (`floorRanges`), at
which the bridge's state is the experiment's run. -/
def bridge : StateMindData Ω N n T Λ J where
  μ := E.ground.μ
  probability := E.ground.probability
  filtration := E.ground.filtration
  complete := E.completed
  sources := E.ground.brownian
  brownian := ⟨E.ground.isBrownian, E.ground.adapted, E.ground.joint_independent,
    E.ground.future_independent⟩
  data := canonicalPresenceData E.mind.drift
  regular := canonicalPresence_regular_of_primitives E.mind.drift E.admission.regular
    E.admission.presence_derivative_lipschitz
  rate_nonneg l := (E.admission.rate_positive l).le
  amp := E.mind.extendedAmplitude
  amp_regular := extendedAmplitude_regular E.admission
  amp_trace := extendedAmplitude_trace E.admission
  start := E.start.state
  start_measurable := E.start.measurable
  start_sq := E.start_sq
  world := E.world.world
  causal := E.world.causal
  nonnegative := E.world.nonnegative
  pause := E.mind.pause
  pause_pos := E.admission.pause_positive
  reads := E.mind.reads
  horizon := E.horizon
  radius := E.radius
  radius_pos := E.radius_pos
  inputBound := E.inputBound
  allow := E.allow
  allow_pos := E.allow_pos
  ranges := floorRanges
  ranges_floor _ := by simp [floorRanges, mindFloor]
  ranges_order _ _ _ _ h := by simp [floorRanges] at h

/-- 02.12: **the bridge at an instance's declared ranges**: the experiment's bridge with its state
reflected at the declared floors and caps `bd` (the floor `0` on every activity, each floor at most
its cap); at `floorRanges` it is the bridge itself (`rangedBridge_floor`). -/
def rangedBridge (bd : Boundary (CoordinateIndex (Fin N) n T Λ))
    (hfloor : ∀ i, bd.lower (.inr (.inl i)) = some 0)
    (horder : ∀ v a b, bd.lower v = some a → bd.upper v = some b → a ≤ b) :
    StateMindData Ω N n T Λ J :=
  { E.bridge with ranges := bd, ranges_floor := hfloor, ranges_order := horder }

theorem rangedBridge_floor :
    E.rangedBridge floorRanges E.bridge.ranges_floor E.bridge.ranges_order = E.bridge := rfl

/-- **02.12: the experiment on the mind's own noise**: the general experiment whose noise is the
state's own driver, read from the bridge, with the exponential failure of its bounded rows
(`boundedStateCase`). -/
def toNoise : NoiseExperiment Ω N n T Λ J
    (ItoFiltration.boundedStateCase Ω (CoordinateIndex (Fin N) n T Λ) J) where
  mind := E.mind
  admission := E.admission
  ground := E.ground
  completed := E.completed
  world := E.world
  start := E.start
  noise :=
    { toStateNoise := E.bridge.noiseOf E.bridge.finalStage.coeff
      bound := E.bound
      bound_pos := E.bound_pos
      amp_le := fun z x c ↦ E.bridge.stage_amp_row_le
        (fun _ hx hu ↦ extendedAmplitude_row_le E.mind (E.amp_bound c) hx hu) _ z x }
  trace_zero := E.bridge.toNoiseData.trace_zero

/-- 02.12: the experiment's primitive data, derived through the general adapter. -/
def data : AmplitudeData Ω N n T Λ J
    (ItoFiltration.boundedStateCase Ω (CoordinateIndex (Fin N) n T Λ) J) :=
  E.toNoise.data

/-- 02.12: on a well-constructed draw, the run's driver is the noise's own driver. -/
theorem driver_eq {z : Ω} (hz : E.data.toPhysicalNoiseData.Good z) (t : ℝ≥0)
    (c : CoordinateIndex (Fin N) n T Λ) :
    (E.data.toPhysicalNoiseData.globalData z).driver t c =
      E.toNoise.noise.driverPath t z c := by
  simp only [PhysicalNoiseData.globalData, hz, dite_true]
  rfl

/-- **The exponential tail of a row of the mind's own noise.** If row `c` of the instance's
amplitude has squared size at most `G²` (`G > 0`) at every admissible argument whose state lies in
the ball of the truncation radius and whose input lies within the clamp, the noise's coordinate
`c` reaches `a > 0` in absolute value by `H` with chance at most `2 exp(-a²/(2G²H))`. -/
theorem driver_tail (c : CoordinateIndex (Fin N) n T Λ) {G : ℝ} (hG : 0 < G)
    (hrow : ∀ z ∈ instanceArgumentDomain, ‖z.1‖ ≤ E.radius → ‖z.2.1‖ ≤ E.inputBound →
      ∑ k, (E.mind.amplitude z c k) ^ 2 ≤ G ^ 2) (H : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    E.ground.μ.real {ω | ∃ t ≤ H, a ≤ |E.toNoise.noise.driverPath t ω c|}
      ≤ 2 * Real.exp (-a ^ 2 / (2 * (G ^ 2 * H))) := by
  have : IsProbabilityMeasure E.toNoise.ground.μ := E.ground.probability
  set S := E.toNoise.noise
  by_cases hi : ∀ z x k, S.coeff.amp z x c k = 0
  · have hempty : {ω | ∃ t ≤ H, a ≤ |S.driverPath t ω c|} = ∅ := by
      ext ω
      simp only [S.driverPath_of_amp_zero hi, abs_zero, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_le]
      exact fun _ _ ↦ ha
    rw [hempty, measureReal_empty]
    positivity
  · have he : ∀ t ω, S.driverPath t ω c =
        ItoFiltration.itoVecCont S.sources S.horizon (S.coeff.ampLp S.stateLp c) t ω := by
      intro t ω
      simp only [ItoFiltration.StateNoise.driverPath, hi, ↓reduceIte]
    simp_rw [he]
    refine ItoFiltration.itoVecCont_exp_bounded S.brownian _ hG ?_ H ha
    filter_upwards [ae_all_iff.mpr fun k ↦ S.coeff.coeFn_ampLp S.stateLp c k] with z hz
    simp only [hz]
    exact E.bridge.stage_amp_row_le (fun b hx hu ↦ extendedAmplitude_row_le E.mind hrow hx hu)
      _ _ _

end StateExperiment

/-- 04.20, 05.26: own conditions for a continuing-learning reference on the mind's own noise: a
horizon, a verified preparation-indexed reference and its quantitative control. -/
structure StateLearning (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ) (T Λ J : Type*)
    [Fintype T] [Fintype Λ] [Fintype J] where
  experiment : StateExperiment Ω N n T Λ J
  horizon : ℝ≥0
  reference : Ω → LearningReference experiment.data.toPhysicalNoiseData.data horizon
  control : LearningCorridorControl experiment.data.toPhysicalNoiseData reference

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J]

/-- 04.20, 05.26: the learning bundle on the mind's own noise is the general one at the
state-dependent case. -/
def StateLearning.toNoise (C : StateLearning Ω N n T Λ J) : NoiseLearning Ω N n T Λ J
    (ItoFiltration.boundedStateCase Ω (CoordinateIndex (Fin N) n T Λ) J) :=
  ⟨C.experiment.toNoise, C.horizon, C.reference, C.control⟩

/-- 04.20, 05.26: the learning run on the mind's own noise. -/
def StateLearning.run (C : StateLearning Ω N n T Λ J) : LearningRun Ω N n T Λ J
    (ItoFiltration.boundedStateCase Ω (CoordinateIndex (Fin N) n T Λ) J) :=
  C.toNoise.run

end
end MindFormal
