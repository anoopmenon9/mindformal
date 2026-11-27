import MindFormal.Chapters.Ch11.A705SupportPrograms.PageErrors
import MindFormal.Chapters.Ch11.A705SupportPrograms.PageJoin
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 25.7's PG3.7 on the controller's own run: the one amplitude chosen before teaching and
execution reaches the tolerance, through clause 3's certificate with the exact interface and
through PG3.6's bill with a declared interface. -/
namespace MindFormal.A753ReadRepairs
noncomputable section
open Set MeasureTheory MindFormal.A705SupportPrograms MindFormal.A705SupportPrograms.Page
open scoped NNReal

/-- The PG3.1 controller's constant loadings, read off any run whose mind it is. -/
def pageNoise {Ω : Type*} [MeasurableSpace Ω] {ς : ℝ} (hς : 0 < ς)
    (E : StateExperiment Ω 3 2 Unit Unit (PageFamily.Coord 3))
    (hmind : E.mind = PageFamily.mind (PageBank.parameters ς hς)) : ConstantInstanceNoise E.mind :=
  ⟨PageFamily.matrix ς, fun z ↦ by rw [hmind]; rfl⟩

/-- 25.7, clause 6 (PG3.7): for any prescribed finite prefix (`n` gates) and tolerance
`0 < ε < 1`, one strictly positive amplitude chosen before teaching and execution,
`ς = min{𝔟/√(2·1.5·log(96/ε)), .001/√(2·.2·log(96 max{1,n}/ε))}` (`𝔟 = 10⁻⁹`), achieves the
tolerance when the declared interface bill is paid. The controller is 25.1's PG3.1 at this `ς`:
three contents, all sensed, primary and acting, moving surprise gain, two learned value elements
with rates 1 and 2, native IV focus and V acts, eighteen independent innovations of amplitude `ς`,
activity reflected at zero only, links and values unbounded. Conclusions: `ς > 0` and is that
formula; the preparation price `24e^{-𝔟²/(2ς²·1.5)} ≤ ε/4` and the `n` gate prices
`n·24e^{-.001²/(2ς²·.2)} ≤ ε/4`. Exact interface: for every lesson whose taught record has `n`
gates (taught address `k ≠ 0`, another address `k'`, any records, at least eight spare slots), every
completed ground and horizon `H ≥ 3/2` holding the gate calendar, clause 3's run at this one
amplitude has a certificate of failure at most `ε/2` on which V's first probe act is `k`, every
earlier act before blank age `.1`, `W_{kA} ≥ 21.82` at that act, and from that same state, nothing
reset, every later act `p+1+i` occurs at `τ₀ + (i+1)/5` and returns the reference bit `i` of the
chosen record. Declared interface: for every run of this controller on any world and ground with
horizon at least `1.5`, block starts `σ_j` (stopping times, each block of length `.2` inside the
horizon), a preparation certificate holding whenever none of the twelve activity/relation
innovations reaches `𝔟` from zero by `1.5`, an initialization certificate of failure at most
`ε_init`, block page certificates whose failure is at most `ε_page j` conditionally on the
preceding whole certificate (known at the block start), and the interface bill
`ε_init + Σ_{j<n} ε_page j ≤ ε/2`: every configuration event `K` the whole certificate implies has
`Pr(Kᶜ) ≤ 1 - (1-ε₀)∏_{j<n}(1-ε_j) ≤ min{1, p_prep + ε_init + nπ_gate + Σ ε_page j} ≤ ε`, with
`p_prep = min{1, 24e^{-𝔟²/(2ς²·1.5)}}`, `π_gate = min{1, 24e^{-.001²/(2ς²·.2)}}`,
`ε₀ = min{1, p_prep + ε_init}`, `ε_j = min{1, π_gate + ε_page j}`; no independence is used. Nothing
is tuned during the run. Supplied steps: none. -/
@[clause "25.7" 6]
theorem result_25_7_6_L753 {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∃ hς : 0 < pg37Amplitude n ε,
      pg37Amplitude n ε = min (bPrep / Real.sqrt (2 * (3 / 2) * Real.log (96 / ε)))
        ((1 / 1000) / Real.sqrt (2 * (1 / 5) * Real.log (96 * max 1 (n : ℝ) / ε))) ∧
      24 * Real.exp (-(bPrep ^ 2 / (2 * pg37Amplitude n ε ^ 2 * (3 / 2)))) ≤ ε / 4 ∧
      n * (24 * Real.exp (-((1 / 1000) ^ 2 / (2 * pg37Amplitude n ε ^ 2 * (1 / 5))))) ≤ ε / 4 ∧
      (∀ (L : Lesson) {k' : Fin 3}, L.taught ≠ 0 → k' ≠ 0 → L.taught ≠ k' →
        L.cap + 8 ≤ L.slots → (L.records L.taught).gates = n →
        ∀ (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0),
          (3 / 2 : ℝ≥0) ≤ H → tDead + n * (1 / 5) ≤ H →
          ∃ cert : Set Ω, G.μ.real certᶜ ≤ ε / 2 ∧
            ∀ ω ∈ cert, ∃ p τ0,
              (((((experiment L (pg37Amplitude n ε) hς G hG H).supportHistory ω).native H
                false).search p).event = some (τ0, L.taught)) ∧
              τ0 ∈ Icc tProbe tDead ∧
              (∀ j < p, ∃ τ i, ((((experiment L (pg37Amplitude n ε) hς G hG H).supportHistory
                ω).native H false).search j).event = some (τ, i) ∧ τ < tBlank + 1 / 10) ∧
              (2182 / 100 : ℝ) ≤ mindRelation
                (((experiment L (pg37Amplitude n ε) hς G hG H).supportHistory ω).state τ0) L.taught 0 ∧
              ∀ m ≤ n, ∃ c : ℕ → Fin 3,
                (∀ i < m, ((((experiment L (pg37Amplitude n ε) hς G hG H).supportHistory ω).native H
                  false).search (p + 1 + i)).event = some (τ0 + (i + 1 : ℝ) * (1 / 5), c i)) ∧
                (List.range m).map (fun i ↦ c i == 2) = refBits (L.records L.taught) m) ∧
      (∀ E : StateExperiment Ω 3 2 Unit Unit (PageFamily.Coord 3),
          E.mind = PageFamily.mind (PageBank.parameters (pg37Amplitude n ε) hς) →
          (3 / 2 : ℝ≥0) ≤ E.horizon →
        ∀ (σ : ℕ → Ω → ℝ≥0)
          (hσ : ∀ j, IsStoppingTime E.ground.filtration (fun ω ↦ (σ j ω : WithTop ℝ≥0))),
          (∀ j < n, ∀ᵐ ω ∂E.ground.μ, σ j ω + 1 / 5 ≤ E.horizon) →
        ∀ (Prep Init : Set Ω) (Page : ℕ → Set Ω),
          (E.ownExcursion rowCoord (fun _ ↦ bPrep) (fun _ ↦ 0) (3 / 2))ᶜ ⊆ Prep →
          MeasurableSet Prep → MeasurableSet Init → (∀ j, MeasurableSet (Page j)) →
        ∀ (εinit : ℝ) (εpage : ℕ → ℝ), 0 ≤ εinit → E.ground.μ.real Initᶜ ≤ εinit →
          (∀ j, 0 ≤ εpage j) →
          (∀ j < n, MeasurableSet[(hσ j).measurableSpace] (Prep ∩ Init ∩
            prefixEvent (fun i ↦ (E.ownExcursion rowCoord (fun _ ↦ 1 / 1000) (σ i) (1 / 5))ᶜ ∩
              Page i) j)) →
          (∀ j < n, E.ground.μ.real ((Prep ∩ Init ∩ prefixEvent (fun i ↦
              (E.ownExcursion rowCoord (fun _ ↦ 1 / 1000) (σ i) (1 / 5))ᶜ ∩ Page i) j) ∩
                (Page j)ᶜ) ≤
            εpage j * E.ground.μ.real (Prep ∩ Init ∩ prefixEvent (fun i ↦
              (E.ownExcursion rowCoord (fun _ ↦ 1 / 1000) (σ i) (1 / 5))ᶜ ∩ Page i) j)) →
          εinit + ∑ j ∈ Finset.range n, εpage j ≤ ε / 2 →
        let pprep := min 1 (24 * Real.exp (-(bPrep ^ 2 / (2 * pg37Amplitude n ε ^ 2 * (3 / 2)))))
        let πgate := min 1 (24 * Real.exp (-((1 / 1000) ^ 2 / (2 * pg37Amplitude n ε ^ 2 * (1 / 5)))))
        ∀ K : Set Ω, Prep ∩ Init ∩ prefixEvent (fun i ↦
            (E.ownExcursion rowCoord (fun _ ↦ 1 / 1000) (σ i) (1 / 5))ᶜ ∩ Page i) n ⊆ K →
          E.ground.μ.real Kᶜ ≤ 1 - (1 - min 1 (pprep + εinit)) *
            ∏ j ∈ Finset.range n, (1 - min 1 (πgate + εpage j)) ∧
          1 - (1 - min 1 (pprep + εinit)) * ∏ j ∈ Finset.range n, (1 - min 1 (πgate + εpage j)) ≤
            min 1 (pprep + εinit + n * πgate + ∑ j ∈ Finset.range n, εpage j) ∧
          min 1 (pprep + εinit + n * πgate + ∑ j ∈ Finset.range n, εpage j) ≤ ε) := by
  have hς := pg37Amplitude_pos n hε0 hε1
  obtain ⟨p1, p2⟩ := bill_le_of_amp n hε0 hε1 hς le_rfl
  refine ⟨hς, ?_, p1, p2, ?_, ?_⟩
  · unfold pg37Amplitude; norm_num
  · intro L k' hk hk' hkk hslots hn G hG H hH1 hH2
    obtain ⟨cert, hprice, hon⟩ := result_25_7_3_L706 L hk hk' hkk hslots _ hς G hG H hH1
      (by rw [hn]; exact hH2)
    refine ⟨cert, ?_, fun ω hω ↦ ?_⟩
    · have hb := joinBill_le n hε0 hε1 hς le_rfl
      unfold joinBill at hb
      simp only [hn] at hprice
      linarith
    · simpa only [hn] using hon ω hω
  · intro E hmind hHprep σ hσ hσH Prep Init Page hPrep hPrepm hInitm hPagem εinit εpage hεinit
      hInit hεpage hknown hpage hbill pprep πgate K hK
    have h5 := result_25_7_5_L706 E (pageNoise hς E hmind) rowCoord
      (fun d ↦ (loadNormSq_row (pg37Amplitude n ε) d).le) (show (0 : ℝ) < bPrep by
        unfold bPrep; positivity) (show (0 : ℝ) < 1 / 1000 by norm_num)
      (show (0 : ℝ≥0) < 3 / 2 by norm_num) (show (0 : ℝ≥0) < 1 / 5 by norm_num) hHprep n σ hσ
      hσH Prep Init Page hPrep hPrepm hInitm hPagem hεinit hInit εpage hεpage hknown hpage K hK
    have hc : (2 * (Fintype.card Row : ℝ)) = 24 := by rw [card_row]; norm_num
    have e1 : ((3 / 2 : ℝ≥0) : ℝ) = 3 / 2 := by norm_num
    have e2 : ((1 / 5 : ℝ≥0) : ℝ) = 1 / 5 := by norm_num
    simp only [hc, e1, e2] at h5
    obtain ⟨h5a, h5b⟩ := h5
    refine ⟨h5a, h5b, ?_⟩
    have hp : pprep ≤ ε / 4 := (min_le_right _ _).trans p1
    have hg : (n : ℝ) * πgate ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg n)).trans p2
    exact (min_le_right _ _).trans (by linarith)

end
end MindFormal.A753ReadRepairs
