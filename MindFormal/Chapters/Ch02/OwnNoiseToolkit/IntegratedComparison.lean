import MindFormal.Run.ComparisonRace
import MindFormal.Chapters.Ch02.MatchedSaving.Race
import MindFormal.Chapters.Ch02.OwnNoiseToolkit.IntegratedClosure
set_option linter.style.header false

namespace MindFormal.MatchedSaving
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}

/-- M8's preparation-indexed fixed comparison. The bounds are inequalities
on arbitrary box states and coefficients in every native mode. The entering
state is retained, and no event, winner or trajectory enclosure is a field.
`IntegratedBox` supplies primitive strict-box and stopped integrated-energy
data; no pointwise loading bound is introduced. -/
structure IntegratedPreparationComparison (B : IntegratedBox E H) where
  load : Ω → Fin N → ℝ
  load_nonneg : ∀ ω i, 0 ≤ load ω i
  loadError : Ω → Fin N → ℝ
  loadError_nonneg : ∀ ω i, 0 ≤ loadError ω i
  (initialError targetError bx bv : ℝ)
  initial_nonneg : 0 ≤ initialError
  target_nonneg : 0 ≤ targetError
  bx_nonneg : 0 ≤ bx
  bv_nonneg : 0 ≤ bv
  initial : ∀ ω ∈ B.stream, ∀ i, |mindActivity (E.start.state ω).val i| ≤ initialError
  noise_x : ∀ i, B.allowance (.inr (.inl i)) ≤ bx
  noise_v : ∀ i b a, B.allowance (.inr (.inr (.inl (i,b,a)))) ≤ bv
  target_bill : ∀ ω i,
    (loadError ω i + ∑ j, loadError ω j) / E.mind.activity.σ ≤ targetError
  support_bound : ∀ ω ∈ B.stream, ∀ s,
    InIntegratedBox B.X B.Xr B.W B.V s →
    ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ B.inputs → (∀ i, q i ∈ ({0,1} : Set ℝ)) →
    ∀ i, |assembledInputs E.mind.drift u q s i - load ω i| ≤ loadError ω i
  value : Ω → Fin N → Fin n → T → ℝ
  valueInitialError : ℝ
  valueInitial_nonneg : 0 ≤ valueInitialError
  value_initial : ∀ ω ∈ B.stream, ∀ i b a,
    |mindValue (E.start.state ω).val i b a - value ω i b a| ≤ valueInitialError

namespace IntegratedPreparationComparison
variable {B : IntegratedBox E H} (C : IntegratedPreparationComparison B)

def target (ω : Ω) (i : Fin N) : ℝ :=
  normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load ω) i

def reference (ω : Ω) (i : Fin N) (t : ℝ) : ℝ :=
  referenceActivity E.mind.activity.ν (C.target ω i) 0 t

def Ex : ℝ := C.initialError + 4 * C.bx + C.targetError
def Ev : ℝ := C.valueInitialError + H * B.Kv + C.bv

theorem Ex_nonneg : 0 ≤ C.Ex := by
  unfold Ex
  positivity [C.initial_nonneg, C.bx_nonneg, C.target_nonneg]

theorem Ev_nonneg : 0 ≤ C.Ev := by
  unfold Ev
  positivity [C.valueInitial_nonneg, B.Kv_nonneg, C.bv_nonneg]

/-- Every transformed content contributes to the target allowance. The
existing Lipschitz theorem is sharper than M8's stated numerator. -/
theorem target_bound {ω : Ω} (hstream : ω ∈ B.stream)
    {s : MindState (Fin N) n T Λ}
    (hbox : InIntegratedBox B.X B.Xr B.W B.V s)
    {u q : Fin N → ℝ} (hu : 0 ≤ u) (hinput : u ∈ B.inputs)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) (i : Fin N) :
    |normalizedTarget E.mind.activity.σ E.mind.activity.g
      (assembledInputs E.mind.drift u q s) i - C.target ω i| ≤ C.targetError := by
  have he := normalizedTarget_lipschitz (g := E.mind.activity.g) E.mind.activity.σ_pos
    (assembledInputs E.mind.drift u q s) (C.load ω)
    (fun _ ↦ E.mind.transform.nonneg _) (C.load_nonneg ω) i
  calc
    _ ≤ (1 / E.mind.activity.σ) * ∑ j,
        |assembledInputs E.mind.drift u q s j - C.load ω j| := he
    _ ≤ (1 / E.mind.activity.σ) * ∑ j, C.loadError ω j :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
        C.support_bound ω hstream s hbox u q hu hinput hq j)
        (one_div_nonneg.mpr E.mind.activity.σ_pos.le)
    _ ≤ (C.loadError ω i + ∑ j, C.loadError ω j) / E.mind.activity.σ := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith [C.loadError_nonneg ω i])
        E.mind.activity.σ_pos.le
    _ ≤ C.targetError := C.target_bill ω i

/-- Reflected I is compared with its zero-start held-load calculation;
the actual starting activity remains in the entering error. -/
theorem activity_error {ω : Ω} (hgood : E.own.data.toPhysicalNoiseData.Good ω)
    (hstream : ω ∈ B.stream)
    (hbox : ∀ t ∈ Icc (0 : ℝ) H,
      InIntegratedBox B.X B.Xr B.W B.V ((E.supportHistory ω).state t))
    (hnoise : ∀ t ∈ Icc (0 : ℝ) H, ∀ c,
      |(E.supportHistory ω).driver t.toNNReal c| ≤ B.allowance c)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (i : Fin N) :
    |(E.supportHistory ω).x t i - C.reference ω i t| ≤ C.Ex := by
  let G := E.supportHistory ω
  have hx := G.activity_near_targetConv i (t1 := (H : ℝ))
    (fun s hs ↦ (hnoise s hs _).trans (C.noise_x i)) t ht
  have hc := piecewiseComparison_error (x0 := mindActivity (G.state 0) i)
    (xb0 := 0) (d0 := C.initialError) (f := G.target i) E.mind.activity.ν_pos ht
    (fun k : ℕ ↦ (k : ℝ) * H) 1 (by
      intro a b hab
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) H.coe_nonneg)
    (by simp) (by simp) (fun _ ↦ C.target ω i) (fun _ ↦ C.targetError)
    (G.target_integrable i H.coe_nonneg) (by
      rw [physicalGlobal_state_zero G, sub_zero]
      exact C.initial ω hstream i) (by
      intro k hk s hs
      have hk0 : k = 0 := by omega
      subst k
      have hsH : s ∈ Icc (0 : ℝ) H := by
        have h0 : 0 < s := by simpa using hs.1
        have hH : s < H := by simpa using hs.2
        exact ⟨h0.le, hH.le⟩
      exact C.target_bound hstream (hbox s hsH) (G.input_nonneg s)
        (B.input_mem hgood hstream hsH) (G.pulse_mem s) i)
  have he0 : Real.exp (-E.mind.activity.ν * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [E.mind.activity.ν_pos, ht.1])
  have hsimp : piecewiseComparison E.mind.activity.ν 0
      (fun k : ℕ ↦ (k : ℝ) * H) (fun _ ↦ C.target ω i) 1 t = C.reference ω i t := by
    simp [piecewiseComparison, comparisonWeight, reference, referenceActivity,
      min_eq_left ht.2, min_eq_right ht.1]
    ring
  rw [hsimp] at hc
  simp only [Finset.sum_range_one, Nat.zero_add, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, comparisonWeight, min_eq_left ht.2, min_eq_right ht.1,
    sub_self, mul_zero, Real.exp_zero, sub_zero] at hc
  have hc' : |G.targetConv i t - C.reference ω i t| ≤ C.initialError + C.targetError := by
    change |expConv E.mind.activity.ν (mindActivity (G.state 0) i) (G.target i) t -
      C.reference ω i t| ≤ _
    have hp0 := mul_nonneg (sub_nonneg.mpr he0) C.initial_nonneg
    have hp1 := mul_nonneg (Real.exp_pos (-E.mind.activity.ν * t)).le C.target_nonneg
    exact hc.trans (by nlinarith [hp0, hp1])
  exact (abs_sub_le _ (G.targetConv i t) _).trans
    ((add_le_add hx hc').trans (by unfold Ex; linarith [C.bx_nonneg]))

/-- The complete III bank is integrated coordinate by coordinate; no value
writer or surprise term is removed from `IntegratedBox.value_cap`. -/
theorem value_error {ω : Ω} (hgood : E.own.data.toPhysicalNoiseData.Good ω)
    (hstream : ω ∈ B.stream)
    (hbox : ∀ t ∈ Icc (0 : ℝ) H,
      InIntegratedBox B.X B.Xr B.W B.V ((E.supportHistory ω).state t))
    (hnoise : ∀ t ∈ Icc (0 : ℝ) H, ∀ c,
      |(E.supportHistory ω).driver t.toNNReal c| ≤ B.allowance c)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (i : Fin N) (b : Fin n) (a : T) :
    |(E.supportHistory ω).v t i b a - C.value ω i b a| ≤ C.Ev := by
  let G := E.supportHistory ω
  have hr := G.coord_bound (.inr (.inr (.inl (i,b,a)))) rfl ht.1 (K := B.Kv)
    (fun s hs ↦ B.value_cap (G.realPath s)
      (hbox s ⟨hs.1.le,hs.2.le.trans ht.2⟩) _ _ (G.input_nonneg s)
      (B.input_mem hgood hstream ⟨hs.1.le,hs.2.le.trans ht.2⟩) (G.pulse_mem s) i b a)
  rw [physicalGlobal_state_zero G] at hr
  have hr' : |G.v t i b a - mindValue (E.start.state ω).val i b a| ≤
      B.Kv * t + B.allowance (.inr (.inr (.inl (i,b,a)))) :=
    hr.trans (add_le_add le_rfl (hnoise t ht _))
  calc
    _ ≤ |(E.supportHistory ω).v t i b a - mindValue (E.start.state ω).val i b a| +
        |mindValue (E.start.state ω).val i b a - C.value ω i b a| := abs_sub_le _ _ _
    _ ≤ B.Kv * t + B.allowance (.inr (.inr (.inl (i,b,a)))) + C.valueInitialError :=
      add_le_add hr' (C.value_initial ω hstream i b a)
    _ ≤ C.Ev := by
      unfold Ev
      nlinarith [C.noise_v i b a, mul_le_mul_of_nonneg_left ht.2 B.Kv_nonneg]

/-- The same derived measurable own-noise/first-exit event carries both
errors, for arbitrary preparation dependence and without independence. -/
theorem event (hH : H ≤ E.horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) H,
        (∀ i, |(E.supportHistory ω).x t i - C.reference ω i t| ≤ C.Ex) ∧
        (∀ i b a, |(E.supportHistory ω).v t i b a - C.value ω i b a| ≤ C.Ev) := by
  obtain ⟨good, hm, hs, hp, hg⟩ := B.event hH
  refine ⟨good, hm, hs, hp, fun ω hω t ht ↦ ?_⟩
  have hgood := (hg ω hω).1
  have hb := fun t ht ↦ ((hg ω hω).2.2 t ht).1
  have hn := fun t ht c ↦ (((hg ω hω).2.2 t ht).2 c).le
  exact ⟨fun i ↦ C.activity_error hgood (hs hω) hb hn ht i,
    fun i b a ↦ C.value_error hgood (hs hω) hb hn ht i b a⟩

end IntegratedPreparationComparison
end
end MindFormal.MatchedSaving
