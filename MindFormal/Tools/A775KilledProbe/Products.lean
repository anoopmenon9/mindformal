import MindFormal.Tools.A764RetentionMonotone.Orbit
import MindFormal.Tools.A759CompleteRestart.Chain

set_option linter.style.header false

/-! Chronological products of transition kernels, on laws and on bounded reads.

`pushUpTo K b ν` is `ν K₀ ⋯ K_{b-1}`: the first `b` factors applied in chronological order to an
entering law. `actUpTo K m H` is `K₀ ⋯ K_{m-1} H`: the same factors applied to a bounded read, the
earliest outermost. The two agree, `∫ K₀ ⋯ K_{m-1} H dν = ∫ H d(ν K₀ ⋯ K_{m-1})`
(`integral_actUpTo`). Replacing the factors one at a time telescopes the change of a read into one
term per factor, `ν K'₀ ⋯ K'_{b-1} (K'_b - K_b) K_{b+1} ⋯ K_{m-1} H` (`telescope`). A kernel to a
record and a state splits along an event of the record into its killed part (paths outside the
event) and its hit part (`kill`, `hitPart`). An edge law gives every bounded read of the retained
and the later variable on every event of the information (`edgeLaw_setIntegral`). -/

namespace MindFormal.A775KilledProbe
noncomputable section
open Set MeasureTheory ProbabilityTheory A764RetentionMonotone A759CompleteRestart

variable {S : Type*} [MeasurableSpace S]

/-- `ν K₀ ⋯ K_{b-1}`: the first `b` factors applied chronologically to an entering law. -/
def pushUpTo (K : ℕ → Kernel S S) : ℕ → Measure S → Measure S
  | 0, ν => ν
  | b + 1, ν => K b ∘ₘ pushUpTo K b ν

/-- `K₀ ⋯ K_{m-1} H`: the first `m` factors applied to a read, the earliest outermost. -/
def actUpTo (K : ℕ → Kernel S S) : ℕ → (S → ℝ) → S → ℝ
  | 0, H => H
  | m + 1, H => actUpTo K m (act (K m) H)

@[simp] theorem pushUpTo_zero (K : ℕ → Kernel S S) (ν : Measure S) : pushUpTo K 0 ν = ν := rfl

theorem pushUpTo_succ (K : ℕ → Kernel S S) (b : ℕ) (ν : Measure S) :
    pushUpTo K (b + 1) ν = K b ∘ₘ pushUpTo K b ν := rfl

@[simp] theorem actUpTo_zero (K : ℕ → Kernel S S) (H : S → ℝ) : actUpTo K 0 H = H := rfl

theorem actUpTo_succ (K : ℕ → Kernel S S) (m : ℕ) (H : S → ℝ) :
    actUpTo K (m + 1) H = actUpTo K m (act (K m) H) := rfl

instance pushUpTo_probability (K : ℕ → Kernel S S) [∀ b, IsMarkovKernel (K b)] (ν : Measure S)
    [IsProbabilityMeasure ν] (b : ℕ) : IsProbabilityMeasure (pushUpTo K b ν) := by
  induction b with
  | zero => exact ‹_›
  | succ b ih => rw [pushUpTo_succ]; infer_instance

theorem boundedRead_actUpTo {K : ℕ → Kernel S S} [∀ b, IsMarkovKernel (K b)] {H : S → ℝ}
    (hH : BoundedRead H) (m : ℕ) : BoundedRead (actUpTo K m H) := by
  induction m generalizing H with
  | zero => exact hH
  | succ m ih => exact ih hH.act

/-- The earliest factor is the outermost: `K₀ ⋯ K_m H = K₀ (K₁ ⋯ K_m H)`. -/
theorem actUpTo_head (K : ℕ → Kernel S S) (m : ℕ) (H : S → ℝ) :
    actUpTo K (m + 1) H = act (K 0) (actUpTo (fun k ↦ K (k + 1)) m H) := by
  induction m generalizing H with
  | zero => rfl
  | succ m ih => rw [actUpTo_succ, ih, actUpTo_succ]

/-- A product applied to a bounded read and integrated against an entering law is the read
integrated against the law carried by the same product. -/
theorem integral_actUpTo (K : ℕ → Kernel S S) [∀ b, IsMarkovKernel (K b)] (ν : Measure S)
    [IsProbabilityMeasure ν] {H : S → ℝ} (hH : BoundedRead H) (m : ℕ) :
    ∫ x, actUpTo K m H x ∂ν = ∫ x, H x ∂(pushUpTo K m ν) := by
  induction m generalizing H with
  | zero => rfl
  | succ m ih => rw [actUpTo_succ, ih hH.act, pushUpTo_succ, integral_comp_eq hH]

/-- **Telescoping.** Replacing the factors `K` by `K'` changes the integrated read by one term per
factor: the entering law carried by the first `b` replaced factors, against the change of factor
`b`, applied to the unreplaced later factors and the read. -/
theorem telescope (K K' : ℕ → Kernel S S) [∀ b, IsMarkovKernel (K b)]
    [∀ b, IsMarkovKernel (K' b)] (ν : Measure S) [IsProbabilityMeasure ν] {H : S → ℝ}
    (hH : BoundedRead H) (m : ℕ) :
    ∫ x, actUpTo K' m H x ∂ν - ∫ x, actUpTo K m H x ∂ν =
      ∑ b ∈ Finset.range m,
        ∫ x, (act (K' b) (actUpTo (fun k ↦ K (b + 1 + k)) (m - (b + 1)) H) x -
          act (K b) (actUpTo (fun k ↦ K (b + 1 + k)) (m - (b + 1)) H) x) ∂(pushUpTo K' b ν) := by
  set D : ℕ → ℝ := fun b ↦
    ∫ x, actUpTo (fun k ↦ K (b + k)) (m - b) H x ∂(pushUpTo K' b ν) with hD
  have h0 : D 0 = ∫ x, actUpTo K m H x ∂ν := by
    simp only [hD, zero_add, Nat.sub_zero, pushUpTo_zero]
  have hm : D m = ∫ x, actUpTo K' m H x ∂ν := by
    simp only [hD, Nat.sub_self, actUpTo_zero]
    exact (integral_actUpTo K' ν hH m).symm
  rw [← h0, ← hm, ← Finset.sum_range_sub]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hbm : b < m := Finset.mem_range.mp hb
  have hG : BoundedRead (actUpTo (fun k ↦ K (b + 1 + k)) (m - (b + 1)) H) :=
    boundedRead_actUpTo hH _
  have hsplit : m - b = (m - (b + 1)) + 1 := by omega
  have hD1 : D (b + 1) =
      ∫ x, act (K' b) (actUpTo (fun k ↦ K (b + 1 + k)) (m - (b + 1)) H) x ∂(pushUpTo K' b ν) := by
    simp only [hD, pushUpTo_succ]
    exact integral_comp_eq hG
  have hDb : D b =
      ∫ x, act (K b) (actUpTo (fun k ↦ K (b + 1 + k)) (m - (b + 1)) H) x ∂(pushUpTo K' b ν) := by
    simp only [hD, hsplit, actUpTo_head]
    simp only [add_zero, add_assoc, add_comm 1]
  rw [hD1, hDb, integral_sub (hG.act.integrable _) (hG.act.integrable _)]

/-- The killed part of a kernel to a record and a state: the state law on the records outside
the event. -/
def kill {T : Type*} [MeasurableSpace T] (κ : Kernel S (T × S)) {E : Set T}
    (hE : MeasurableSet E) : Kernel S S :=
  (κ.restrict (hE.compl.prod MeasurableSet.univ)).map Prod.snd

/-- The hit part of a kernel to a record and a state: the state law on the records in the
event. -/
def hitPart {T : Type*} [MeasurableSpace T] (κ : Kernel S (T × S)) {E : Set T}
    (hE : MeasurableSet E) : Kernel S S :=
  (κ.restrict (hE.prod MeasurableSet.univ)).map Prod.snd

variable {T : Type*} [MeasurableSpace T]

theorem kill_apply (κ : Kernel S (T × S)) {E : Set T} (hE : MeasurableSet E) (x : S)
    {A : Set S} (hA : MeasurableSet A) : kill κ hE x A = κ x (Eᶜ ×ˢ A) := by
  rw [kill, Kernel.map_apply' _ measurable_snd _ hA, Kernel.restrict_apply' _ _ _
    (measurable_snd hA)]
  congr 1
  ext p
  simp [and_comm]

theorem hitPart_apply (κ : Kernel S (T × S)) {E : Set T} (hE : MeasurableSet E) (x : S)
    {A : Set S} (hA : MeasurableSet A) : hitPart κ hE x A = κ x (E ×ˢ A) := by
  rw [hitPart, Kernel.map_apply' _ measurable_snd _ hA, Kernel.restrict_apply' _ _ _
    (measurable_snd hA)]
  congr 1
  ext p
  simp [and_comm]

instance kill_finite (κ : Kernel S (T × S)) [IsMarkovKernel κ] {E : Set T}
    (hE : MeasurableSet E) : IsFiniteKernel (kill κ hE) := by
  unfold kill; infer_instance

instance hitPart_finite (κ : Kernel S (T × S)) [IsMarkovKernel κ] {E : Set T}
    (hE : MeasurableSet E) : IsFiniteKernel (hitPart κ hE) := by
  unfold hitPart; infer_instance

/-- The bracket `1 - Q 1` of a killed part is the event's chance under the kernel. -/
theorem one_sub_kill (κ : Kernel S (T × S)) [IsMarkovKernel κ] {E : Set T}
    (hE : MeasurableSet E) (x : S) :
    1 - (kill κ hE x).real univ = (κ x).real (E ×ˢ univ) := by
  have hc : Eᶜ ×ˢ (univ : Set S) = (E ×ˢ univ)ᶜ := by ext p; simp
  rw [Measure.real, kill_apply κ hE x MeasurableSet.univ, hc, ← Measure.real,
    probReal_compl_eq_one_sub (hE.prod MeasurableSet.univ)]
  ring

/-- The killed part and the hit part make up the state marginal. -/
theorem kill_add_hitPart (κ : Kernel S (T × S)) {E : Set T} (hE : MeasurableSet E) (x : S)
    {A : Set S} (hA : MeasurableSet A) :
    kill κ hE x A + hitPart κ hE x A = stateKernel κ x A := by
  rw [kill_apply κ hE x hA, hitPart_apply κ hE x hA, stateKernel,
    Kernel.map_apply' _ measurable_snd _ hA, add_comm, ← measure_union]
  · congr 1
    ext p
    simp only [mem_union, mem_prod, mem_compl_iff, mem_preimage]
    tauto
  · exact Set.disjoint_left.mpr fun p h1 h2 ↦ h2.1 h1.1
  · exact hE.compl.prod hA

/-- A read integrated against the hit part is the read of the state on the event's records,
integrated against the whole kernel. -/
theorem integral_hitPart (κ : Kernel S (T × S)) [IsMarkovKernel κ] {E : Set T}
    (hE : MeasurableSet E) (x : S) {f : S → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂(hitPart κ hE x) = ∫ p, E.indicator 1 p.1 * f p.2 ∂(κ x) := by
  rw [hitPart, Kernel.map_apply _ measurable_snd, Kernel.restrict_apply,
    integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
    ← integral_indicator (hE.prod MeasurableSet.univ)]
  congr 1
  funext p
  by_cases hp : p.1 ∈ E
  · simp [Set.indicator, hp]
  · simp [Set.indicator, hp]

/-- A bounded read stays bounded under a kernel of mass at most one. -/
theorem boundedRead_act_sub (κ : Kernel S S) [IsFiniteKernel κ] (hκ : ∀ x, κ x univ ≤ 1)
    {f : S → ℝ} (hf : BoundedRead f) : BoundedRead (act κ f) := by
  obtain ⟨C₀, hC₀⟩ := hf.2
  set C := max C₀ 0 with hCdef
  have hC : ∀ y, |f y| ≤ C := fun y ↦ (hC₀ y).trans (le_max_left _ _)
  have hC0 : 0 ≤ C := le_max_right _ _
  refine ⟨(hf.1.stronglyMeasurable.integral_kernel (κ := κ)).measurable, C, fun x ↦ ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := κ x) (f := f) (C := C)
    (.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hC y)
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  have hm : (κ x).real univ ≤ 1 := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hκ x)
  calc C * (κ x).real univ ≤ C * 1 := mul_le_mul_of_nonneg_left hm hC0
    _ = C := mul_one C

theorem hitPart_le_one (κ : Kernel S (T × S)) [IsMarkovKernel κ] {E : Set T}
    (hE : MeasurableSet E) (x : S) : hitPart κ hE x univ ≤ 1 := by
  rw [hitPart_apply κ hE x MeasurableSet.univ]
  exact prob_le_one

/-- An edge law gives every bounded read of the retained and the later variable on every event
of the information: the read integrated over the event is the kernel's average of the read at
the retained variable, integrated over the same event. -/
theorem edgeLaw_setIntegral {Ω : Type*} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → S} {Y : Ω → T} {κ : Kernel S T}
    [IsMarkovKernel κ] (h : EdgeLaw G μ X Y κ) (hX : Measurable X) (hY : Measurable Y)
    {F : Set Ω} (hF : MeasurableSet[G] F) {g : S × T → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ p, |g p| ≤ C) :
    ∫ ω in F, g (X ω, Y ω) ∂μ = ∫ ω in F, (∫ y, g (X ω, y) ∂(κ (X ω))) ∂μ := by
  have hXY : Measurable fun ω ↦ (X ω, Y ω) := hX.prodMk hY
  have hint : Integrable g (((μ.restrict F).map X) ⊗ₘ κ) :=
    Integrable.of_bound hg.aestronglyMeasurable C (.of_forall fun p ↦ by
      simpa only [Real.norm_eq_abs] using hC p)
  rw [← integral_map hXY.aemeasurable hg.aestronglyMeasurable, h F hF,
    Measure.integral_compProd hint, integral_map hX.aemeasurable
      (hg.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable]

end
end MindFormal.A775KilledProbe
