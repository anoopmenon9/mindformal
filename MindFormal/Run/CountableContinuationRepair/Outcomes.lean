import MindFormal.Run.CountableContinuationRepair.Margins
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableContinuationRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {C : CorridorControl E a H} {ω : Ω}

namespace CorridorControl

theorem Tube.sign (h : C.Tube ω) (t : ℝ≥0) (ht : t ≤ H)
    (c : Coord (N := N) (n := n) (V := V) (Λ := Λ) a) :
    (C.error < C.reference.path ω t c → 0 < E.observed.path a t ω c) ∧
    (C.reference.path ω t c < -C.error → E.observed.path a t ω c < 0) := by
  have hh := abs_le.mp (h.coordinate t ht c)
  constructor <;> intro hc <;> linarith [hh.1, hh.2]

theorem Tube.contrast (h : C.Tube ω) (t : ℝ≥0) (ht : t ≤ H)
    (c d : Coord (N := N) (n := n) (V := V) (Λ := Λ) a) :
    |(E.observed.path a t ω c - E.observed.path a t ω d) -
      (C.reference.path ω t c - C.reference.path ω t d)| ≤ 2 * C.error ∧
    (2 * C.error < C.reference.path ω t c - C.reference.path ω t d →
      E.observed.path a t ω d < E.observed.path a t ω c) := by
  have hc := abs_le.mp (h.coordinate t ht c)
  have hd := abs_le.mp (h.coordinate t ht d)
  constructor
  · rw [abs_le]
    constructor <;> linarith [hc.1, hc.2, hd.1, hd.2]
  · intro hh
    linarith [hc.1, hd.2]

theorem Tube.linear (h : C.Tube ω) (t : ℝ≥0) (ht : t ≤ H)
    (weights : Coord (N := N) (n := n) (V := V) (Λ := Λ) a → ℝ) :
    |∑ c, weights c * E.observed.path a t ω c -
      ∑ c, weights c * C.reference.path ω t c| ≤ (∑ c, |weights c|) * C.error := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro c _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h.coordinate t ht c) (abs_nonneg _)

theorem Tube.drift_sign (h : C.Tube ω) (hω : ω ∈ C.enclosure) (t : HorizonTime H)
    (c : Coord (N := N) (n := n) (V := V) (Λ := Λ) a) :
    (C.L * C.error + C.forcing ω t < C.reference.writer ω t c →
      0 < nativeWriter E a ω t c) ∧
    (C.reference.writer ω t c < -(C.L * C.error + C.forcing ω t) →
      nativeWriter E a ω t c < 0) := by
  have hb := (norm_le_pi_norm (nativeWriter E a ω t - C.reference.writer ω t) c).trans
    (h.writer hω t)
  change |nativeWriter E a ω t c - C.reference.writer ω t c| ≤ _ at hb
  have hh := abs_le.mp hb
  constructor <;> intro hc <;> linarith [hh.1, hh.2]

end CorridorControl

/-- Both worlds pay their original finite-event bills. No independence
between procedures, rows or the two complete histories is used. -/
theorem paired_error {E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    {D : CorridorControl E' a H} (h : C.Tube ω) (h' : D.Tube ω)
    (t : ℝ≥0) (ht : t ≤ H) (c : Coord (N := N) (n := n) (V := V) (Λ := Λ) a) :
    |(E.observed.path a t ω c - E'.observed.path a t ω c) -
      (C.reference.path ω t c - D.reference.path ω t c)| ≤ C.error + D.error := by
  have hc := abs_le.mp (h.coordinate t ht c)
  have hd := abs_le.mp (h'.coordinate t ht c)
  rw [abs_le]
  constructor <;> linarith [hc.1, hc.2, hd.1, hd.2]

/-- The finite-case native certificate, for complete experiments on a
common original ground. Finite Case does not restrict the source set J. -/
theorem finite_native_certificate [Countable J] {Case : Type*} [Fintype Case]
    (E : Case → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (member : Case → A) (H : ℝ≥0) (C : ∀ k, CorridorControl (E k) (member k) H) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ k, (C k).failure) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ k, ω ∈ (C k).enclosure ∧ (C k).Tube ω ∧
        ∀ α, (C k).Protected ω α := by
  choose event hm he hp ht using fun k ↦ (C k).certificate
  obtain ⟨good, hgm, _, hg, hmass⟩ := finite_certificate_event μ univ MeasurableSet.univ
    (ε := 0) (by simp) (fun k ↦ (event k)ᶜ) (fun k ↦ (C k).failure)
    (fun k ↦ by
      have hh := probReal_add_probReal_compl (μ := μ) (hm k)
      linarith [hp k]) (Q := fun _ ↦ True) (Filter.Eventually.of_forall fun _ ↦ trivial)
  refine ⟨good, hgm, by simpa only [zero_add] using hmass, ?_⟩
  intro ω hω k
  have hek : ω ∈ event k := by simpa only [Set.mem_compl_iff, not_not] using (hg ω hω).2 k
  exact ⟨he k hek, ht k ω hek, (ht k ω hek).protected⟩

end
end MindFormal.CountableContinuationRepair
