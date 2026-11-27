import MindFormal.Run.A695LearningValue.Nominal
import MindFormal.Tools.ContinuousReadEvents

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair CountableScopeRepair
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

abbrev RecallCoordinate (C Λ : Type*) := (C × C) ⊕ C ⊕ (C × Λ)

def recallIndex {C V Λ : Type*} {n : ℕ} :
    RecallCoordinate C Λ → CoordinateIndex C n V Λ
  | .inl ij => .inl ij
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr il) => .inr (.inr (.inr il))

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- All fields are the printed finite coefficient, residual and clearance
conditions. In particular there is no successful native event field. -/
structure RecallNominal
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) (y : HorizonTime H → RecallCoordinate (Fin (N a)) (Λ a) → ℝ) where
  floor : A674GeneralNoise.FloorOnly E
  g : ℝ → RecallCoordinate (Fin (N a)) (Λ a) → ℝ
  integrable : IntervalIntegrable g volume 0 H
  b : RecallCoordinate (Fin (N a)) (Λ a) → ℝ
  G : RecallCoordinate (Fin (N a)) (Λ a) → ℝ
  positive : ∀ k, 0 < b k
  d0 : ℝ
  L : ℝ
  Jres : ℝ
  R : ℝ
  d0_nonneg : 0 ≤ d0
  L_nonneg : 0 ≤ L
  J_nonneg : 0 ≤ Jres
  physical : ∀ t i, 0 ≤ y t (.inr (.inl i))
  residual : ∀ t, ‖forcingInput H.coe_nonneg g integrable
    (y ⟨0, le_rfl, H.coe_nonneg⟩) 0 t - y t‖ ≤ Jres
  initial : ∀ ω, ‖(fun k ↦ E.observed.path a 0 ω (recallIndex k)) -
    y ⟨0, le_rfl, H.coe_nonneg⟩‖ ≤ d0
  local_drift : ∀ ω (t : HorizonTime H),
    ‖(fun k ↦ E.observed.path a (horizonNNReal t) ω (recallIndex k)) - y t‖ ≤ R →
      ‖(fun k ↦ nativeWriter E a ω t (recallIndex k)) - g t‖ ≤
        L * ‖(fun k ↦ E.observed.path a (horizonNNReal t) ω (recallIndex k)) - y t‖
  local_loading : ∀ ω (t : HorizonTime H),
    ‖(fun k ↦ E.observed.path a (horizonNNReal t) ω (recallIndex k)) - y t‖ ≤ R → ∀ k,
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a (horizonNNReal t) ω, E.observed.input (horizonNNReal t) ω a,
          E.observed.rawMode (horizonNNReal t) ω a) (recallIndex k) j‖ₑ ^ 2)
        ≤ ENNReal.ofReal (G k ^ 2)
  clearance : 2 * (d0 + ‖b‖ + Jres) * Real.exp (2 * L * H) < R

variable {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {y : HorizonTime H → RecallCoordinate (Fin (N a)) (Λ a) → ℝ}

def RecallNominal.error (C : RecallNominal (hB := hB) E a H y) : ℝ :=
  2 * (C.d0 + ‖C.b‖ + C.Jres) * Real.exp (2 * C.L * H)

def RecallNominal.failure (C : RecallNominal (hB := hB) E a H y) : ℝ :=
  min 1 (∑ k, rowPrice (C.b k) (C.G k ^ 2 * (H : ℝ)))

theorem RecallNominal.native (C : RecallNominal (hB := hB) E a H y) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - C.failure ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ t : HorizonTime H,
        ‖(fun k ↦ E.observed.path a (horizonNNReal t) ω (recallIndex k)) - y t‖ ≤ C.error := by
  obtain ⟨good, hm, _, hp, hg⟩ := nominal_event E C.floor a recallIndex H y C.g C.integrable
    C.b C.G C.positive C.d0_nonneg C.L_nonneg C.J_nonneg univ MeasurableSet.univ
    (ε := 0) (by simp) (by
      intro t k hk
      rcases k with ij | (i | il)
      · simp [recallIndex, mindFloor] at hk
      · exact C.physical t i
      · simp [recallIndex, mindFloor] at hk)
    C.residual (fun ω _ ↦ C.initial ω) (fun ω _ ↦ C.local_drift ω)
    (fun ω _ ↦ C.local_loading ω) C.clearance
  exact ⟨good, hm, by simpa [RecallNominal.failure] using hp, hg⟩

omit [Countable J] in
theorem RecallNominal.bill (C : RecallNominal (hB := hB) E a H y)
    (hH : 0 < H) :
    C.failure = min 1 (2 * ∑ k ∈ Finset.univ.filter (fun k ↦ C.G k ≠ 0),
      Real.exp (-C.b k ^ 2 / (2 * C.G k ^ 2 * (H : ℝ)))) := by
  unfold RecallNominal.failure
  congr 1
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hz : C.G k = 0
  · simp [hz, rowPrice]
  · have hp : C.G k ^ 2 * (H : ℝ) ≠ 0 := mul_ne_zero (pow_ne_zero _ hz) (by exact_mod_cast hH.ne')
    rw [rowPrice, ite_eq_right hp, ite_eq_left hz]
    rw [show 2 * (C.G k ^ 2 * (H : ℝ)) = 2 * C.G k ^ 2 * (H : ℝ) by ring]

def recallProbe
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (start finish : ℝ≥0) (θ : ℝ) : Set Ω :=
  {ω | ∃ t ∈ Icc start finish, θ ≤ mindActivity (E.observed.path a t ω) i}

omit [Countable J] in
theorem recallProbe_measurable
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (start finish : ℝ≥0) (θ : ℝ) :
    MeasurableSet (recallProbe E a i start finish θ) := by
  let c : Coord (N := N) (n := n) (V := V) (Λ := Λ) a := .inr (.inl i)
  exact measurableSet_interval_hit
    (X := fun t ω ↦ E.observed.path a t ω c)
    (fun t ↦ (continuous_apply c).comp_stronglyMeasurable (E.observed.adapted a t))
    (fun ω ↦ (continuous_apply c).comp (E.observed.continuous a ω)) start finish θ

/-- A bound for every activity through the finite history transfers the
evaluated reference maximum to the actual continuous probe hit. -/
theorem RecallNominal.probe_band (C : RecallNominal (hB := hB) E a H y)
    (i : Fin (N a)) (start : ℝ≥0) (_hstart : start ≤ H) {m θ δ ε : ℝ}
    (maximum : (∀ t : HorizonTime H, start ≤ horizonNNReal t → y t (.inr (.inl i)) ≤ m) ∧
      ∃ t : HorizonTime H, start ≤ horizonNNReal t ∧ y t (.inr (.inl i)) = m)
    (hδ : C.error ≤ δ) (hε : C.failure ≤ ε) :
    (if θ ≤ m - δ then (1 : ℝ) else 0) - ε ≤ μ.real (recallProbe E a i start H θ) ∧
    μ.real (recallProbe E a i start H θ) ≤ (if θ ≤ m + δ then (1 : ℝ) else 0) + ε := by
  obtain ⟨good, hm, hp, hg⟩ := C.native
  have herr (ω : Ω) (hω : ω ∈ good) (t : HorizonTime H) :
      |mindActivity (E.observed.path a (horizonNNReal t) ω) i - y t (.inr (.inl i))| ≤ δ :=
    ((norm_le_pi_norm
      ((fun k ↦ E.observed.path a (horizonNNReal t) ω (recallIndex k)) - y t)
      (.inr (.inl i))).trans (hg ω hω t)).trans hδ
  have hε0 : 0 ≤ ε := by
    have hh : 0 ≤ C.failure := by
      apply le_min zero_le_one
      apply Finset.sum_nonneg
      intro k _
      unfold rowPrice
      split_ifs <;> positivity
    exact hh.trans hε
  constructor
  · split_ifs with hθ
    · have hs : good ⊆ recallProbe E a i start H θ := by
        intro ω hω
        obtain ⟨t, ht, he⟩ := maximum.2
        refine ⟨horizonNNReal t, ⟨ht, by exact_mod_cast t.property.2⟩, ?_⟩
        have hh := (abs_le.mp (herr ω hω t)).1
        rw [he] at hh
        linarith
      exact (by linarith : 1 - ε ≤ μ.real good).trans (measureReal_mono hs)
    · simpa only [zero_sub] using (neg_nonpos.mpr hε0).trans measureReal_nonneg
  · split_ifs with hθ
    · exact (measureReal_le_one (μ := μ)).trans (by linarith)
    · have hs : recallProbe E a i start H θ ⊆ goodᶜ := by
        rintro ω ⟨t, ht, hθt⟩ hω
        let s : HorizonTime H := ⟨t, t.coe_nonneg, by exact_mod_cast ht.2⟩
        have hb := (abs_le.mp (herr ω hω s)).2
        have hm' := maximum.1 s ht.1
        change θ ≤ mindActivity (E.observed.path a (horizonNNReal s) ω) i at hθt
        linarith
      have hcomp := probReal_add_probReal_compl (μ := μ) hm
      exact (measureReal_mono hs).trans (by linarith)

omit [Countable J] in
/-- Zero duration uses only the supplied initial error, with no noise bill. -/
theorem zero_probe_band
    (F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) {m δ θ : ℝ}
    (initial : ∀ ω, |mindActivity (F.observed.path a 0 ω) i - m| ≤ δ) :
    (if θ ≤ m - δ then (1 : ℝ) else 0) ≤ μ.real (recallProbe F a i 0 0 θ) ∧
    μ.real (recallProbe F a i 0 0 θ) ≤ (if θ ≤ m + δ then (1 : ℝ) else 0) := by
  have he : recallProbe F a i 0 0 θ = {ω | θ ≤ mindActivity (F.observed.path a 0 ω) i} := by
    ext ω
    simp [recallProbe]
  rw [he]
  constructor
  · split_ifs with hθ
    · have hh : {ω | θ ≤ mindActivity (F.observed.path a 0 ω) i} = univ := by
        ext ω
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        linarith [(abs_le.mp (initial ω)).1]
      simp [hh]
    · exact measureReal_nonneg
  · split_ifs with hθ
    · exact measureReal_le_one
    · have hh : {ω | θ ≤ mindActivity (F.observed.path a 0 ω) i} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        linarith [(abs_le.mp (initial ω)).2]
      simp [hh]

end
end MindFormal.A695LearningValue
