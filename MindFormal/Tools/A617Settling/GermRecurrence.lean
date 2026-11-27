import MindFormal.Tools.A617Settling.GermZeroOne
set_option linter.style.header false

/-! A uniformly positive one-time Brownian event recurs arbitrarily
near zero. Its germ is measured from each later tail of the observations,
so triviality of the source germ upgrades positive probability to one. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable

def tailEvent {Ω E : Type*} (X : ℕ → Ω → E) (C : Set E) : Set Ω :=
  ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), (X n) ⁻¹' C

theorem tailEvent_from {Ω E : Type*} (X : ℕ → Ω → E) (C : Set E) (k : ℕ) :
    tailEvent X C = ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : max N k ≤ n), (X n) ⁻¹' C := by
  ext ω
  simp only [tailEvent, mem_iInter, mem_iUnion, mem_preimage]
  constructor
  · intro h N
    exact h (max N k)
  · intro h N
    obtain ⟨n, hn, hx⟩ := h N
    exact ⟨n, (le_max_left N k).trans hn, hx⟩

theorem measurableSet_tailEvent {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (C : Set E) (k : ℕ)
    (hX : ∀ n, k ≤ n → Measurable (X n)) (hC : MeasurableSet C) :
    MeasurableSet (tailEvent X C) := by
  rw [tailEvent_from X C k]
  exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun hn ↦ hC.preimage (hX n ((le_max_right N k).trans hn))

theorem tailEvent_mass {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : ℕ → Ω → E) (C : Set E)
    (hX : ∀ n, Measurable (X n)) (hC : MeasurableSet C) (p : ℝ≥0∞)
    (hp : ∀ n, p ≤ μ ((X n) ⁻¹' C)) : p ≤ μ (tailEvent X C) := by
  let U := fun N : ℕ ↦ ⋃ n : ℕ, ⋃ (_ : N ≤ n), (X n) ⁻¹' C
  have hu : Antitone U := by
    intro N M hNM ω hω
    obtain ⟨n, hn⟩ := mem_iUnion.mp hω
    obtain ⟨hn, hx⟩ := mem_iUnion.mp hn
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hNM.trans hn, hx⟩⟩
  have hm N : MeasurableSet (U N) := MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun _ ↦ hC.preimage (hX n)
  change p ≤ μ (⋂ N, U N)
  rw [hu.measure_iInter (fun N ↦ (hm N).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  apply le_iInf
  intro N
  exact (hp N).trans (measure_mono (by
    intro ω hω
    exact mem_iUnion.mpr ⟨N, mem_iUnion.mpr ⟨le_rfl, hω⟩⟩))

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Finite J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

theorem source_transformed_near_zero_recurrence {V : Type*} [MeasurableSpace V]
    (hB : BrownianFiltration μ ℱ B)
    (r : ℕ → ℝ≥0) (hr : Tendsto r atTop (𝓝 0)) (hanti : Antitone r)
    (F : ℕ → (J → ℝ) → V) (hF : ∀ n, Measurable (F n))
    (C : Set V) (hC : MeasurableSet C)
    (p : ℝ≥0∞) (hp : 0 < p)
    (hmass : ∀ n, p ≤ μ {ω | F n (fun j ↦ B j (r n) ω) ∈ C}) :
    ∀ᵐ ω ∂μ, ω ∈ tailEvent (fun n ω ↦ F n (fun j ↦ B j (r n) ω)) C := by
  let X := fun n ω ↦ F n (fun j ↦ B j (r n) ω)
  let E := tailEvent X C
  have hXm n : Measurable (X n) :=
    (hF n).comp (Measurable.of_eval fun j ↦ hB.measurable j (r n))
  have hEm : MeasurableSet E := measurableSet_tailEvent X C 0 (fun n _ ↦ hXm n) hC
  let mE := MeasurableSpace.generateFrom ({E} : Set (Set Ω))
  let : MeasurableSpace Ω := mΩ
  have he : MeasurableSet[mE] E := MeasurableSpace.measurableSet_generateFrom (by simp)
  have hgen (m : MeasurableSpace Ω) (hm : MeasurableSet[m] E) : mE ≤ m := by
    apply MeasurableSpace.generateFrom_le
    intro S hS
    have hs : S = E := mem_singleton_iff.mp hS
    rwa [hs]
  have hsource : MeasurableSet[MeasurableSpace.comap
      (fun ω (p : J × ℝ≥0) ↦ B p.1 p.2 ω) inferInstance] E := by
    let : MeasurableSpace Ω := MeasurableSpace.comap
      (fun ω (p : J × ℝ≥0) ↦ B p.1 p.2 ω) inferInstance
    have hf : Measurable (fun ω (p : J × ℝ≥0) ↦ B p.1 p.2 ω) :=
      comap_measurable _
    apply measurableSet_tailEvent X C 0 (fun n _ ↦ ?_) hC
    exact (hF n).comp (Measurable.of_eval fun j ↦ (measurable_pi_apply (j,r n)).comp hf)
  have hpast (k : ℕ) : MeasurableSet[ℱ (r k)] E := by
    have hh n (hn : k ≤ n) j := hB.measurable_le j (hanti hn)
    let : MeasurableSpace Ω := ℱ (r k)
    have hx n (hn : k ≤ n) : Measurable[ℱ (r k)] (X n) :=
      (hF n).comp (Measurable.of_eval fun j ↦ hh n hn j)
    exact measurableSet_tailEvent X C k hx hC
  have h01 := source_germ_zero_one hB r hr (hgen mΩ hEm)
    (fun k ↦ hgen _ (hpast k)) (hgen _ hsource) he
  have hpos : p ≤ μ E := tailEvent_mass μ X C hXm hC p hmass
  have hE : μ E = 1 := h01.resolve_left (ne_of_gt (hp.trans_le hpos))
  exact (mem_ae_iff_prob_eq_one hEm).mpr hE

theorem source_near_zero_recurrence (hB : BrownianFiltration μ ℱ B)
    (r : ℕ → ℝ≥0) (hr : Tendsto r atTop (𝓝 0)) (hanti : Antitone r)
    (C : Set (J → ℝ)) (hC : MeasurableSet C)
    (p : ℝ≥0∞) (hp : 0 < p) (hmass : ∀ n, p ≤ μ {ω | (fun j ↦ B j (r n) ω) ∈ C}) :
    ∀ᵐ ω ∂μ, ω ∈ tailEvent (fun n ω j ↦ B j (r n) ω) C :=
  source_transformed_near_zero_recurrence hB r hr hanti (fun _ ↦ id)
    (fun _ ↦ measurable_id) C hC p hp hmass

end
end MindFormal.A617Settling
