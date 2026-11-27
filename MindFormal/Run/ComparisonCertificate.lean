import MindFormal.Run.OwnBox
import MindFormal.Equations.ComparisonLoad
import MindFormal.Tools.PiecewiseComparison
set_option linter.style.header false

/-! A comparison is computed from primitive cell loads; the actual run and its
native events are outputs. The complete pool and one common noise bill are kept. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}

/-- J13's independently specified loads and coefficient certificate. The start
is an enclosure of primitive initial states. Cell input sets contain the world's
input for every chronological history, and support bounds range over the entire
box and every native focus mode. No error bound on an unknown run is a field. -/
structure LoadComparison (B : OwnBox E H) where
  cells : ℕ
  cut : ℕ → ℝ
  ordered : Monotone cut
  first : cut 0 = 0
  last : cut cells = H
  (load error : ℕ → Fin N → ℝ)
  load_nonneg : ∀ k i, 0 ≤ load k i
  (start startError : Fin N → ℝ)
  initial : ∀ s0 ∈ B.starts, ∀ i, |mindActivity s0.val i - start i| ≤ startError i
  cellInputs : ℕ → Set (Fin N → ℝ)
  world_mem : ∀ ω ∈ B.stream, ∀ h, ChronologicalHistory h →
    ∀ k < cells, ∀ t ∈ Ioo (cut k) (cut (k + 1)),
      strictPastInput E.world.world t h ω ∈ cellInputs k
  support_bound : ∀ k < cells, ∀ s0 ∈ B.starts, ∀ s,
    InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s → ∀ u q : Fin N → ℝ,
    0 ≤ u → u ∈ B.inputs → u ∈ cellInputs k → (∀ i, q i ∈ ({0,1} : Set ℝ)) →
    ∀ i, |assembledInputs E.mind.drift u q s i - load k i| ≤ error k i

namespace LoadComparison
variable {B : OwnBox E H} (C : LoadComparison B)

/-- The comparison activity, evaluated without solving or observing the run. -/
def reference (i : Fin N) (t : ℝ) : ℝ :=
  piecewiseComparison E.mind.activity.ν (C.start i) C.cut
    (fun k ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load k) i) C.cells t

/-- The full activity bill: discounted initial uncertainty, complete-pool cell
errors and the reflected own innovation. The proved `2b` bound is sharper than
J13's `4b` and requires no extra hypothesis. -/
def activityError (i : Fin N) (t : ℝ) : ℝ :=
  Real.exp (-E.mind.activity.ν * t) * C.startError i +
    (∑ k ∈ Finset.range C.cells, comparisonWeight E.mind.activity.ν t (C.cut k) (C.cut (k + 1)) *
      comparisonTargetError E.mind.activity.σ (C.load k) (C.error k) i) +
    2 * B.allowance (.inr (.inl i))

/-- UO1.13 with a refined support allowance on the same comparison. This
changes neither its loads nor its reference. At `d = C.error` it is the
original activity bill, definitionally. -/
def refinedError (d : ℕ → Fin N → ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  Real.exp (-E.mind.activity.ν * t) * C.startError i +
    (∑ k ∈ Finset.range C.cells, comparisonWeight E.mind.activity.ν t (C.cut k) (C.cut (k + 1)) *
      comparisonTargetError E.mind.activity.σ (C.load k) (d k) i) +
    2 * B.allowance (.inr (.inl i))

/-- A cell's input envelope evaluated on the actual strict past. Its
primitive certificate includes every chronological history, not a selected
calendar of acts. This lemma is shared by the original and refined bounds. -/
theorem input_cell_mem {ω : Ω} (hω : E.own.data.toPhysicalNoiseData.Good ω)
    (hstream : ω ∈ B.stream) {k : ℕ} (hk : k < C.cells) {s : ℝ}
    (hs : s ∈ Ioo (C.cut k) (C.cut (k + 1))) :
    (E.supportHistory ω).input s ∈ C.cellInputs k := by
  let G := E.supportHistory ω
  have hsH : s ∈ Icc (0 : ℝ) H :=
    ⟨(C.first ▸ C.ordered (Nat.zero_le k)).trans hs.1.le,
      hs.2.le.trans (C.last ▸ C.ordered (Nat.succ_le_of_lt hk))⟩
  have he := constructed_input_formula E.own.data.toPhysicalNoiseData s.toNNReal ω
  rw [ite_eq_left hω] at he
  change G.input s.toNNReal = strictPastInput E.world.world s.toNNReal
    ((G.toFinite s.toNNReal).coupledHistory false).val ω at he
  have hu := C.world_mem ω hstream _
    ((G.toFinite s.toNNReal).coupledHistory false).property k hk s.toNNReal
    (by simpa only [Real.coe_toNNReal s hsH.1] using hs)
  rw [← he] at hu
  simpa only [Real.coe_toNNReal s hsH.1] using hu

/-- The primitive all-mode cell bounds evaluated on the original run.
The box event supplies the state condition; the actual chronological history
supplies the cell input. This shared step serves symmetric and monotone bounds. -/
theorem support_cell_bound {ω : Ω} (hω : E.own.data.toPhysicalNoiseData.Good ω)
    (hstream : ω ∈ B.stream)
    (hbox : ∀ t ∈ Icc (0 : ℝ) H,
      InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv ((E.supportHistory ω).state t))
    {k : ℕ} (hk : k < C.cells) {s : ℝ} (hs : s ∈ Ioo (C.cut k) (C.cut (k + 1)))
    (i : Fin N) : |(E.supportHistory ω).J s i - C.load k i| ≤ C.error k i := by
  let G := E.supportHistory ω
  have hsH : s ∈ Icc (0 : ℝ) H :=
    ⟨(C.first ▸ C.ordered (Nat.zero_le k)).trans hs.1.le,
      hs.2.le.trans (C.last ▸ C.ordered (Nat.succ_le_of_lt hk))⟩
  exact C.support_bound k hk _ (B.start_mem ω hstream) _ (hbox s hsH) _ _
    (G.input_nonneg s) (B.input_mem hω hstream hsH)
    (C.input_cell_mem hω hstream hk hs) (G.pulse_mem s) i

/-- The deterministic integration step for the existing comparison with
any cell support allowance. Its path conditions are discharged from coefficient
data by `event` and `refinement_event`, never supplied to those final events. -/
theorem path_error_of_support (d : ℕ → Fin N → ℝ) {ω : Ω}
    (hstream : ω ∈ B.stream)
    (hsupport : ∀ k < C.cells, ∀ s ∈ Ioo (C.cut k) (C.cut (k + 1)), ∀ i,
      |(E.supportHistory ω).J s i - C.load k i| ≤ d k i)
    (hnoise : ∀ t ∈ Icc (0 : ℝ) H, ∀ c,
      |(E.supportHistory ω).driver t.toNNReal c| ≤ B.allowance c)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (i : Fin N) :
    |(E.supportHistory ω).x t i - C.reference i t| ≤ C.refinedError d i t := by
  let G := E.supportHistory ω
  have hstart : G.state 0 = (E.start.state ω).val := physicalGlobal_state_zero G
  have hcell : ∀ k < C.cells, ∀ s ∈ Ioo (C.cut k) (C.cut (k + 1)),
      |G.target i s - normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load k) i| ≤
        comparisonTargetError E.mind.activity.σ (C.load k) (d k) i := by
    intro k hk s hs
    exact comparison_target_bound E.mind.activity.σ_pos _ (C.load k) (d k)
      (fun _ ↦ G.data.transform.nonneg _) (C.load_nonneg k)
      (hsupport k hk s hs) i
  have hconv := piecewiseComparison_error E.mind.activity.ν_pos ht C.cut C.cells
    C.ordered C.first C.last
    (fun k ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load k) i)
    (fun k ↦ comparisonTargetError E.mind.activity.σ (C.load k) (d k) i)
    (G.target_integrable i H.coe_nonneg)
    (show |mindActivity (G.state 0) i - C.start i| ≤ C.startError i by
      rw [hstart]; exact C.initial _ (B.start_mem ω hstream) i) hcell
  have hx := G.activity_near_targetConv i (fun s hs ↦ hnoise s hs (.inr (.inl i))) t ht
  calc
    |G.x t i - C.reference i t| ≤ |G.x t i - G.targetConv i t| +
        |G.targetConv i t - C.reference i t| := abs_sub_le _ _ _
    _ ≤ 2 * B.allowance (.inr (.inl i)) +
        (Real.exp (-E.mind.activity.ν * t) * C.startError i +
        ∑ k ∈ Finset.range C.cells, comparisonWeight E.mind.activity.ν t (C.cut k) (C.cut (k + 1)) *
          comparisonTargetError E.mind.activity.σ (C.load k) (d k) i) := add_le_add hx hconv
    _ = C.refinedError d i t := by unfold refinedError; ring

/-- The coefficient bounds imply the explicit activity comparison on a draw
whose box and innovation bounds hold. This is the deterministic step used by
`event`; its two path conditions are discharged there from primitive data. -/
theorem path_error {ω : Ω} (hω : E.own.data.toPhysicalNoiseData.Good ω)
    (hstream : ω ∈ B.stream)
    (hbox : ∀ t ∈ Icc (0 : ℝ) H,
      InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv ((E.supportHistory ω).state t))
    (hnoise : ∀ t ∈ Icc (0 : ℝ) H, ∀ c,
      |(E.supportHistory ω).driver t.toNNReal c| ≤ B.allowance c)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (i : Fin N) :
    |(E.supportHistory ω).x t i - C.reference i t| ≤ C.activityError i t :=
  C.path_error_of_support C.error hstream
    (fun _ hk _ hs ↦ C.support_cell_bound hω hstream hbox hk hs) hnoise ht i

/-- J12–J13: from a primitive all-mode coefficient certificate, one measurable
event of the stated mass carries every activity to the computed finite comparison
at every time. This is the shared native transfer used by the chapters. -/
theorem event (hH : H ≤ E.horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
        |(E.supportHistory ω).x t i - C.reference i t| ≤ C.activityError i t := by
  obtain ⟨good, hgm, hsub, hmass, hgood⟩ := B.event hH
  refine ⟨good, hgm, hsub, hmass, fun ω hω t ht i ↦ ?_⟩
  exact C.path_error (hgood ω hω).1 (hsub hω)
    (fun s hs ↦ ((hgood ω hω).2 s hs).1)
    (fun s hs c ↦ (((hgood ω hω).2 s hs).2 c).le) ht i

omit C in
/-- RM1.4's link and value ranges, integrated from the primitive whole-box
drift caps. The same box and raw innovation event supplies every time; no
range of the unknown trajectory is a certificate field. -/
theorem writer_ranges {ω : Ω} (hω : E.own.data.toPhysicalNoiseData.Good ω)
    (hstream : ω ∈ B.stream)
    (hbox : ∀ t ∈ Icc (0 : ℝ) H,
      InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv ((E.supportHistory ω).state t))
    (hnoise : ∀ t ∈ Icc (0 : ℝ) H, ∀ c,
      |(E.supportHistory ω).driver t.toNNReal c| ≤ B.allowance c)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    (∀ i j, |mindRelation ((E.supportHistory ω).state t) i j -
      mindRelation (E.start.state ω).val i j| ≤ B.KW * t + B.allowance (.inl (i, j))) ∧
    (∀ i b a, |mindValue ((E.supportHistory ω).state t) i b a -
      mindValue (E.start.state ω).val i b a| ≤ B.Kv * t +
        B.allowance (.inr (.inr (.inl (i, b, a))))) := by
  let G := E.supportHistory ω
  have hs0 := B.start_mem ω hstream
  have hW : ∀ i j, |mindRelation (G.state t) i j - mindRelation (G.state 0) i j| ≤
      B.KW * t + |G.driver t.toNNReal (.inl (i, j))| := by
    intro i j
    exact G.coord_bound (.inl (i, j)) rfl ht.1 (fun s hs ↦
      B.relation_cap _ hs0 _ (hbox s ⟨hs.1.le,hs.2.le.trans ht.2⟩) _ _
        (G.input_nonneg s) (B.input_mem hω hstream ⟨hs.1.le,hs.2.le.trans ht.2⟩)
        (G.pulse_mem s) i j)
  have hv : ∀ i b a, |mindValue (G.state t) i b a - mindValue (G.state 0) i b a| ≤
      B.Kv * t + |G.driver t.toNNReal (.inr (.inr (.inl (i, b, a))))| := by
    intro i b a
    exact G.coord_bound (.inr (.inr (.inl (i, b, a)))) rfl ht.1 (fun s hs ↦
      B.value_cap _ hs0 _ (hbox s ⟨hs.1.le,hs.2.le.trans ht.2⟩) _ _
        (G.input_nonneg s) (B.input_mem hω hstream ⟨hs.1.le,hs.2.le.trans ht.2⟩)
        (G.pulse_mem s) i b a)
  rw [physicalGlobal_state_zero G] at hW hv
  exact ⟨fun i j ↦ (hW i j).trans (add_le_add le_rfl (hnoise t ht _)),
    fun i b a ↦ (hv i b a).trans (add_le_add le_rfl (hnoise t ht _))⟩

/-- UO1.13/RM1.4: finite refinement of this comparison on its original
own-noise event. `d` and `range` are primitive cell data. `initial` identifies
the unrefined allowance. `encloses` is an inequality over arbitrary box states:
the preceding computed activity enclosure and the integrated writer ranges
imply membership of the proposed next cell range. `support` is checked over
that intersection for every focus mode and input in the all-history envelope.
Induction derives every range and refined activity bound on one event. No
state-range, support-on-run or certificate conclusion is an input premise. -/
theorem refinement_event (passes : ℕ) (d : ℕ → ℕ → Fin N → ℝ)
    (range : ℕ → ℕ → PhysicalState N n T Λ → Set (MindState (Fin N) n T Λ))
    (initial : d 0 = C.error)
    (encloses : ∀ p < passes, ∀ k < C.cells, ∀ t ∈ Ioo (C.cut k) (C.cut (k + 1)),
      ∀ s0 ∈ B.starts, ∀ s, InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s →
      (∀ i j, |mindRelation s i j - mindRelation s0.val i j| ≤
        B.KW * t + B.allowance (.inl (i, j))) →
      (∀ i b a, |mindValue s i b a - mindValue s0.val i b a| ≤
        B.Kv * t + B.allowance (.inr (.inr (.inl (i, b, a))))) →
      (∀ i, |mindActivity s i - C.reference i t| ≤ C.refinedError (d p) i t) →
      s ∈ range p k s0)
    (support : ∀ p < passes, ∀ k < C.cells, ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s → s ∈ range p k s0 →
      ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ B.inputs → u ∈ C.cellInputs k →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) →
      ∀ i, |assembledInputs E.mind.drift u q s i - C.load k i| ≤ d (p + 1) k i)
    (hH : H ≤ E.horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t ∈ Icc (0 : ℝ) H,
          InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv ((E.supportHistory ω).state t)) ∧
        (∀ p ≤ passes, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
          |(E.supportHistory ω).x t i - C.reference i t| ≤ C.refinedError (d p) i t) ∧
        (∀ p < passes, ∀ k < C.cells, ∀ t ∈ Ioo (C.cut k) (C.cut (k + 1)),
          (E.supportHistory ω).state t ∈ range p k (E.start.state ω)) := by
  obtain ⟨good,hm,hs,hp,hg⟩ := B.event hH
  refine ⟨good,hm,hs,hp,fun ω hmem ↦ ?_⟩
  let G := E.supportHistory ω
  have hω := (hg ω hmem).1
  have hstream := hs hmem
  have hb := fun t ht ↦ ((hg ω hmem).2 t ht).1
  have hn := fun t ht c ↦ (((hg ω hmem).2 t ht).2 c).le
  have htH {k : ℕ} (hk : k < C.cells) {t : ℝ}
      (ht : t ∈ Ioo (C.cut k) (C.cut (k + 1))) : t ∈ Icc (0 : ℝ) H :=
    ⟨(C.first ▸ C.ordered (Nat.zero_le k)).trans ht.1.le,
      ht.2.le.trans (C.last ▸ C.ordered (Nat.succ_le_of_lt hk))⟩
  have hrange (p : ℕ) (hp : p < passes)
      (he : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
        |G.x t i - C.reference i t| ≤ C.refinedError (d p) i t)
      {k : ℕ} (hk : k < C.cells) {t : ℝ} (ht : t ∈ Ioo (C.cut k) (C.cut (k + 1))) :
      G.state t ∈ range p k (E.start.state ω) := by
    have hw := writer_ranges hω hstream hb hn (htH hk ht)
    exact encloses p hp k hk t ht _ (B.start_mem ω hstream) _
      (hb t (htH hk ht)) hw.1 hw.2 (he t (htH hk ht))
  have he : ∀ p, p ≤ passes → ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |G.x t i - C.reference i t| ≤ C.refinedError (d p) i t := by
    intro p
    induction p with
    | zero =>
      intro _ t ht i
      rw [initial]
      exact C.path_error hω hstream hb hn ht i
    | succ p ih =>
      intro hp t ht i
      apply C.path_error_of_support (d (p + 1)) hstream _ hn ht i
      intro k hk s hsk j
      exact support p (Nat.lt_of_succ_le hp) k hk _ (B.start_mem ω hstream) _
        (hb s (htH hk hsk)) (hrange p (Nat.lt_of_succ_le hp) (ih (by omega)) hk hsk)
        _ _ (G.input_nonneg s) (B.input_mem hω hstream (htH hk hsk))
        (C.input_cell_mem hω hstream hk hsk) (G.pulse_mem s) j
  exact ⟨hω,hb,he,fun p hp _ hk _ ht ↦ hrange p hp (he p hp.le) hk ht⟩

end LoadComparison

/-- The same event controls a preparation-indexed family of computed
comparisons on one common box. Selection of a comparison does not require
independence from that event, since every coefficient certificate is uniform. -/
theorem comparison_family_event {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (B : OwnBox E H) (C : Ω → LoadComparison B) (hH : H ≤ E.horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1 - B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
        |(E.supportHistory ω).x t i - (C ω).reference i t| ≤ (C ω).activityError i t := by
  obtain ⟨good, hgm, hsub, hmass, hgood⟩ := B.event hH
  refine ⟨good, hgm, hsub, hmass, fun ω hω t ht i ↦ ?_⟩
  exact (C ω).path_error (hgood ω hω).1 (hsub hω)
    (fun s hs ↦ ((hgood ω hω).2 s hs).1)
    (fun s hs c ↦ (((hgood ω hω).2 s hs).2 c).le) ht i

end
end MindFormal
