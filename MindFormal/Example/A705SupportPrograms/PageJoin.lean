import MindFormal.Example.A705SupportPrograms.PageChance

set_option linter.style.header false
set_option linter.style.longLine false

/-! The PG3.1 join: one controller, one run. The lesson taught at address `k` is acquired by V's
own first probe act, the computation then proceeds from the learned state without a reset, and
each gate's native act returns the reference bit of the chosen record's interface, on one event
whose failure costs at most `24e^{-𝔟²/(3ς²)} + n·24e^{-10⁻⁶/(.4ς²)}`. -/
namespace MindFormal.A705SupportPrograms.Page
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] (L : Lesson) (ς : ℝ) (hς : 0 < ς)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)

local notation "E" => experiment L ς hς G hG H

/-- The join's certificate: the solver's full-measure set, the preparation certificate and the
first `n` gate block certificates. -/
def joinCert (n : ℕ) : Set Ω :=
  {ω | (E).own.data.toPhysicalNoiseData.Good ω} ∩ (prepBad L ς hς G hG H)ᶜ ∩
    ⋂ m ∈ Finset.range n, (gateBad L ς hς G hG H L.slots m)ᶜ

theorem joinCert_price (n : ℕ) (hH1 : (3 / 2 : ℝ≥0) ≤ H) (hH2 : tDead + n * (1 / 5) ≤ H) :
    G.μ.real (joinCert L ς hς G hG H n)ᶜ ≤
      24 * Real.exp (-(bPrep ^ 2 / (2 * ς ^ 2 * (3 / 2)))) +
        n * (24 * Real.exp (-((1 / 1000) ^ 2 / (2 * ς ^ 2 * (1 / 5))))) := by
  have : IsProbabilityMeasure G.μ := G.probability
  have hgood : G.μ.real {ω | (E).own.data.toPhysicalNoiseData.Good ω}ᶜ = 0 := by
    have h := physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData
    have h0 : G.μ {ω | (E).own.data.toPhysicalNoiseData.Good ω}ᶜ = 0 := by
      rw [Set.compl_ofPred]; exact ae_iff.mp h
    rw [measureReal_def, h0]; rfl
  have hsub : (joinCert L ς hς G hG H n)ᶜ ⊆
      ({ω | (E).own.data.toPhysicalNoiseData.Good ω}ᶜ ∪ prepBad L ς hς G hG H) ∪
        ⋃ m ∈ Finset.range n, gateBad L ς hς G hG H L.slots m := by
    intro ω hω
    by_contra hn
    apply hω
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, mem_iUnion, not_or, not_not,
      not_exists] at hn
    refine ⟨⟨hn.1.1, hn.1.2⟩, ?_⟩
    simp only [mem_iInter, mem_compl_iff]
    exact fun m hm ↦ hn.2 m hm
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  refine add_le_add ((measureReal_union_le _ _).trans ?_) ?_
  · rw [hgood, zero_add]; exact prep_price L ς hς G hG H hH1
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc ∑ m ∈ Finset.range n, G.μ.real (gateBad L ς hς G hG H L.slots m)
        ≤ ∑ _m ∈ Finset.range n, 24 * Real.exp (-((1 / 1000) ^ 2 / (2 * ς ^ 2 * (1 / 5)))) :=
          Finset.sum_le_sum fun m hm ↦ gate_price L ς hς G hG H L.slots m (by
            have : (m + 1 : ℝ) ≤ n := by exact_mod_cast Finset.mem_range.mp hm
            nlinarith)
      _ = _ := by simp

/-- The join on its certificate: the learned probe act, the learned relation, and every gate's
reference bit, with the computation continuing from the learned state. -/
theorem join_on_cert {k' : Fin 3} (hk : L.taught ≠ 0) (hk' : k' ≠ 0) (hkk : L.taught ≠ k')
    (hslots : L.cap + 8 ≤ L.slots)
    (hH2 : tDead + (L.records L.taught).gates * (1 / 5) ≤ H)
    {ω : Ω} (hω : ω ∈ joinCert L ς hς G hG H (L.records L.taught).gates) :
    ∃ p τ0, ((((E).supportHistory ω).native H false).search p).event = some (τ0, L.taught) ∧
      τ0 ∈ Icc tProbe tDead ∧
      (∀ j < p, ∃ τ i, ((((E).supportHistory ω).native H false).search j).event = some (τ, i) ∧
        τ < tBlank + 1 / 10) ∧
      (2182 / 100 : ℝ) ≤ mindRelation (((E).supportHistory ω).state τ0) L.taught 0 ∧
      ∀ m ≤ (L.records L.taught).gates, ∃ c : ℕ → Fin 3,
        (∀ i < m, ((((E).supportHistory ω).native H false).search (p + 1 + i)).event =
          some (τ0 + (i + 1 : ℝ) * (1 / 5), c i)) ∧
        (List.range m).map (fun i ↦ c i == 2) = refBits (L.records L.taught) m := by
  obtain ⟨⟨hgood, hprep⟩, hgates⟩ := hω
  simp only [mem_iInter, mem_compl_iff] at hgates
  have hn := smallNoise_of_good L ς hς G hG H hgood hprep
  have hB : tDead ≤ (H : ℝ) := by
    have := hH2; have : (0 : ℝ) ≤ (L.records L.taught).gates * (1 / 5) := by positivity
    linarith
  obtain ⟨p, τ0, he, hτ0, hearly, hx, hr, hW, hlearn⟩ :=
    lesson_acquires L ς hς G hG H ω hk hk' hkk hgood hn H hB
  -- the probe act's slot index is small
  have hp6 : p ≤ 6 := by
    by_contra hp
    push Not at hp
    obtain ⟨τ, i, hej, hτ⟩ := hearly 6 (by omega)
    have := event_time_ge (((E).supportHistory ω).native H false) 6 τ i hej
    have hθ : (((E).supportHistory ω)).pause false = 1 / 5 := rfl
    change (6 : ℕ) * (1 / 5 : ℝ) ≤ τ at this
    unfold tBlank dTeach at hτ
    norm_num at this hτ
    linarith
  have hcap := (L.cap_ge L.taught)
  have hpM : p < L.slots := by omega
  have hbefore : ∀ j < p, ∃ τ i, ((((E).supportHistory ω).native H false).search j).event =
      some (τ, i) ∧ τ < tProbe := by
    intro j hj
    obtain ⟨τ, i, hej, hτ⟩ := hearly j hj
    exact ⟨τ, i, hej, by rw [tProbe_eq]; linarith⟩
  have hclock := probeClock_eq L ς hς G hG H L.slots H hpM he hτ0 hbefore
  have hgn := gateNoise_of_good L ς hς G hG H L.slots (L.records L.taught).gates hgood
    (fun m hm ↦ hgates m (Finset.mem_range.mpr hm))
  rw [hclock] at hgn
  have hrun := gates_run L ς hς G hG H ω hgood H he hτ0 hbefore (by omega)
    (by linarith [hτ0.2]) (fun i ↦ (hx i).trans (by norm_num)) (fun i ↦ (hr i).trans (by norm_num))
    (fun i j ↦ (hW i j).trans (by unfold gateRelation; norm_num)) hgn
  refine ⟨p, τ0, he, hτ0, hearly, hlearn, fun m hm ↦ ?_⟩
  obtain ⟨c, hc, hbits, -⟩ := hrun m hm
  exact ⟨c, hc, hbits⟩

end
end MindFormal.A705SupportPrograms.Page
