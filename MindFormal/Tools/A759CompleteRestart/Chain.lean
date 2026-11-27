import MindFormal.Tools.A759CompleteRestart.Edge

set_option linter.style.header false

/-! Encounter chains with one complete kernel.

A `Chain` is a sequence of entering states and records whose every edge has
the same kernel `K` as its conditional law given the whole information at
that encounter. From it follow the pairwise joint laws, the entering-law
recursion `law (Z (j+1)) = P ∘ law (Z j)`, its iterate from the first entering
law, and the law of every finite window of records beginning at any encounter
as the iterate of the same `K`. The window kernel keeps every record and the
final state; no product of records and no independence between encounters is
asserted. -/

namespace MindFormal.A759CompleteRestart
noncomputable section
open Set MeasureTheory ProbabilityTheory

variable {Ω S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- The outgoing-state marginal of a complete kernel. -/
abbrev stateKernel (K : Kernel S (T × S)) : Kernel S S := K.map Prod.snd

/-- The record marginal of a complete kernel. -/
abbrev marks (K : Kernel S (T × S)) : Kernel S T := K.map Prod.fst

instance stateKernel_markov (K : Kernel S (T × S)) [IsMarkovKernel K] :
    IsMarkovKernel (stateKernel K) :=
  Kernel.IsMarkovKernel.map _ measurable_snd

instance marks_markov (K : Kernel S (T × S)) [IsMarkovKernel K] : IsMarkovKernel (marks K) :=
  Kernel.IsMarkovKernel.map _ measurable_fst

/-- One encounter appended to a window. -/
def appendStep (m : ℕ) (p : (S × ((Fin m → T) × S)) × (T × S)) :
    S × ((Fin (m + 1) → T) × S) :=
  (p.1.1, (Fin.snoc p.1.2.1 p.2.1, p.2.2))

theorem appendStep_measurable (m : ℕ) : Measurable (appendStep (S := S) (T := T) m) := by
  unfold appendStep
  refine measurable_fst.fst.prodMk (Measurable.prodMk ?_ measurable_snd.snd)
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simpa only [Fin.snoc_last] using measurable_snd.fst
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply k).comp measurable_fst.snd.fst

/-- The kernel of a window of `m` encounters from an entering state: the
entering state, the `m` records in order, and the state after them. -/
def window (K : Kernel S (T × S)) : (m : ℕ) → Kernel S (S × ((Fin m → T) × S))
  | 0 => Kernel.deterministic (fun z ↦ (z, ((fun i : Fin 0 ↦ i.elim0), z)))
      (measurable_id.prodMk (measurable_const.prodMk measurable_id))
  | m + 1 => respond (K.comap (fun p : S × ((Fin m → T) × S) ↦ p.2.2) measurable_snd.snd)
      (appendStep m) ∘ₖ window K m

instance window_markov (K : Kernel S (T × S)) [IsMarkovKernel K] (m : ℕ) :
    IsMarkovKernel (window K m) := by
  induction m with
  | zero => unfold window; infer_instance
  | succ m ih =>
    unfold window
    have := respond_markov (K.comap (fun p : S × ((Fin m → T) × S) ↦ p.2.2)
      measurable_snd.snd) (appendStep_measurable m)
    infer_instance

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- An actual encounter sequence with one complete kernel: entering states
known at their encounter, records known at the next, nested information,
and the conditional law of each record and next state given everything at
its encounter equal to `K` read at the entering state. -/
structure Chain (μ : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω) (Z : ℕ → Ω → S)
    (R : ℕ → Ω → T) (K : Kernel S (T × S)) : Prop where
  le : ∀ j, 𝒢 j ≤ mΩ
  mono : Monotone 𝒢
  state : ∀ j, Measurable[𝒢 j] (Z j)
  record : ∀ j, Measurable[𝒢 (j + 1)] (R j)
  edge : ∀ j, EdgeLaw (𝒢 j) μ (Z j) (fun ω ↦ (R j ω, Z (j + 1) ω)) K

namespace Chain
variable {𝒢 : ℕ → MeasurableSpace Ω} {Z : ℕ → Ω → S} {R : ℕ → Ω → T}
  {K : Kernel S (T × S)}

theorem state_measurable (c : Chain μ 𝒢 Z R K) (j : ℕ) : Measurable (Z j) :=
  (c.state j).mono (c.le j) le_rfl

theorem record_measurable (c : Chain μ 𝒢 Z R K) (j : ℕ) : Measurable (R j) :=
  (c.record j).mono (c.le (j + 1)) le_rfl

/-- The pairwise joint law at every encounter. -/
theorem joint (c : Chain μ 𝒢 Z R K) (j : ℕ) :
    μ.map (fun ω ↦ (Z j ω, (R j ω, Z (j + 1) ω))) = (μ.map (Z j)) ⊗ₘ K :=
  (c.edge j).joint

/-- The entering law moves by the state marginal of the same kernel. -/
theorem step [IsFiniteMeasure μ] [IsMarkovKernel K] (c : Chain μ 𝒢 Z R K) (j : ℕ) :
    μ.map (Z (j + 1)) = stateKernel K ∘ₘ μ.map (Z j) := by
  have hz := c.state_measurable
  have hr := c.record_measurable
  have hm : Measurable (fun ω ↦ (Z j ω, (R j ω, Z (j + 1) ω))) :=
    (hz j).prodMk ((hr j).prodMk (hz (j + 1)))
  rw [stateKernel, ← Measure.map_comp _ _ measurable_snd, ← Measure.snd_compProd,
    ← c.joint j, Measure.snd, Measure.map_map measurable_snd hm,
    Measure.map_map measurable_snd (measurable_snd.comp hm)]
  rfl

/-- Iterating the state marginal from the first entering law. -/
theorem iterate [IsFiniteMeasure μ] [IsMarkovKernel K] (c : Chain μ 𝒢 Z R K) (j : ℕ) :
    μ.map (Z j) = (fun ν ↦ stateKernel K ∘ₘ ν)^[j] (μ.map (Z 0)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [c.step j, ih, Function.iterate_succ_apply']

/-- The actual window of `m` encounters beginning at encounter `j`. -/
def windowAt (Z : ℕ → Ω → S) (R : ℕ → Ω → T) (j m : ℕ) (ω : Ω) :
    S × ((Fin m → T) × S) :=
  (Z j ω, ((fun i : Fin m ↦ R (j + i) ω), Z (j + m) ω))

theorem windowAt_measurable (c : Chain μ 𝒢 Z R K) (j m : ℕ) :
    Measurable[𝒢 (j + m)] (windowAt Z R j m) := by
  have h1 : Measurable[𝒢 (j + m)] (Z j) :=
    (c.state j).mono (c.mono (Nat.le_add_right j m)) le_rfl
  have h2 : ∀ i : Fin m, Measurable[𝒢 (j + m)] (R (j + i)) := fun i ↦
    (c.record (j + i)).mono (c.mono (by omega)) le_rfl
  have h3 := c.state (j + m)
  let _ : MeasurableSpace Ω := 𝒢 (j + m)
  exact h1.prodMk ((Measurable.of_eval h2).prodMk h3)

/-- Every finite window beginning at any encounter has the law of the
`m`-fold iterate of the same complete kernel from that encounter's actual
entering law. The proof uses the conditional law at each encounter given
the whole earlier window, not only the pairwise laws. -/
theorem window_law [IsFiniteMeasure μ] [IsMarkovKernel K] (c : Chain μ 𝒢 Z R K)
    (j m : ℕ) : μ.map (windowAt Z R j m) = window K m ∘ₘ μ.map (Z j) := by
  induction m with
  | zero =>
    rw [window, Measure.deterministic_comp_eq_map, Measure.map_map
      (show Measurable (fun z : S ↦ (z, ((fun i : Fin 0 ↦ i.elim0), z))) from
        measurable_id.prodMk (measurable_const.prodMk measurable_id)) (c.state_measurable j)]
    congr 1
    funext ω
    exact Prod.ext rfl (Prod.ext (funext fun i ↦ i.elim0) rfl)
  | succ m ih =>
    have hw := c.windowAt_measurable j m
    have hwm : Measurable (windowAt Z R j m) := hw.mono (c.le _) le_rfl
    have hY : Measurable (fun ω ↦ (R (j + m) ω, Z (j + m + 1) ω)) :=
      (c.record_measurable _).prodMk (c.state_measurable _)
    have hk := (c.edge (j + m)).known (c.le _) (f := fun p : S × ((Fin m → T) × S) ↦ p.2.2)
      measurable_snd.snd rfl hY hw
    have := respond_markov (K.comap (fun p : S × ((Fin m → T) × S) ↦ p.2.2)
      measurable_snd.snd) (appendStep_measurable m)
    rw [window, ← Measure.comp_assoc, ← ih, respond,
      ← Measure.map_comp _ _ (appendStep_measurable m),
      ← Measure.compProd_eq_comp_prod, ← hk, Measure.map_map (appendStep_measurable m)
        (hwm.prodMk hY)]
    congr 1
    funext ω
    simp only [windowAt, appendStep, Function.comp_apply]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp only [Fin.snoc_last, Fin.val_last]
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc]

end Chain
end
end MindFormal.A759CompleteRestart
