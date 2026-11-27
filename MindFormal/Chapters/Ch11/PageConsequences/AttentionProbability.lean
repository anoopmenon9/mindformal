import MindFormal.Chapters.Ch11.PageConsequences.AttentionAssembly
import MindFormal.Example.PageReductions.QueryNoise
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory Filter PageReductions.Flat
open scoped NNReal BigOperators

/-- P3 on the original positive-noise run. Entry, rival and release holds
are the source's eligibility preparation. The current qualification, winner,
focus window, terminal blank, full cap and innovation event are derived. -/
theorem attention_probability {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters N) (hsat : P.saturated=false) (hres : P.residue=0)
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (hH : 0 < H) (W : ConstructedWorld (mind P) B)
    (k : ℕ) (word : Fin N) (a d U X K δ bx bw sx sw εprep : ℝ)
    (ha : 0 ≤ a) (hdur : 0 < d) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hδ : 0 ≤ δ) (hbx : 0 < bx) (hbw : 0 < bw)
    (hX : 1-P.activity.g+2*bx ≤ X)
    (hnx : ∀ i,P.noise (.inr (.inl i))=sx)
    (hnw : ∀ i j,P.noise (.inl (i,j))=sw)
    (prep : Set Ω) (hprep : MeasurableSet prep) (price : B.μ.real prepᶜ ≤ εprep)
    (input : ∀ ω ∈ prep, ∀ t ∈ Icc (0:ℝ) H, ∀ hist,
      ChronologicalHistory hist → ∀ i,W.world t (actionPast t hist) ω i ≤ U)
    (display : ∀ ω ∈ prep, ∀ t ∈ Ioo a (a+d), ∀ hist,
      ChronologicalHistory hist → W.world t (actionPast t hist) ω=
        fun i ↦ if i=word then U else 0)
    (blankInput : ∀ ω ∈ prep, ∀ t ∈ Ioo (a+d) H, ∀ hist,
      ChronologicalHistory hist → W.world t (actionPast t hist) ω=0)
    (close : P.gain*((1-P.β)*X*(U+P.focus+N*K*X)+P.β*X*(X+K))*H+bw < K)
    (hι : P.awareness ≤ P.attention) (hι0 : 0 < P.attention)
    (horizon : a+d ≤ H)
    (enter : ∀ ω ∈ prep,
      let G := (experimentWorld P B hB H W).supportHistory ω
      mindActivity (G.state a) word ≤ δ ∧
      (∀ m < k, ∀ s i,((G.native H true).search m).event=some (s,i) →
        s+G.pause true ≤ a) ∧
      (G.native H true).release k ≤ a ∧
      (∀ t ∈ Ico ((G.native H true).release k) a, ∀ i,
        mindActivity (G.state t) i < P.attention) ∧
      (∀ t ∈ Icc a (a+d), ∀ i,i ≠ word → mindActivity (G.state t) i < P.attention)) :
    let E := experimentWorld P B hB H W
    let target := max (U/(P.activity.σ+U)-P.activity.g) 0
    let ab := max (P.focus/(P.activity.σ+P.focus)-P.activity.g) 0
    let dT := (N+1)*N*K*X/P.activity.σ
    let ζ := δ+dT+8*bx
    let early := Real.log (target/(target-P.attention+ζ))/P.activity.ν
    let late := Real.log (target/(target-P.attention-ζ))/P.activity.ν
    ζ < min P.attention (target-P.attention) → late ≤ d → ab+ζ < P.attention →
    (∀ ω ∈ prep,d+max 0 (Real.log ((X-ab)/(P.attention-ζ-ab))/P.activity.ν) <
      (E.supportHistory ω).pause true) →
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ prep ∧
      1-εprep-min 1 (tubePrice N sx sw bx bw H) ≤ B.μ.real good ∧
      ∀ᵐ ω ∂B.μ, ω ∈ good →
        let G := E.supportHistory ω
        ∃ τ, τ ∈ Icc (a+early) (a+late) ∧
          ((G.native H true).search k).event=some (τ,word) ∧
          P.awareness ≤ mindActivity (G.state τ) word ∧
          (∀ t ∈ Ico a τ,G.pulse t=0) ∧
          (∀ t ∈ Ico τ (τ+G.pause true),t ≤ H →
            G.pulse t=fun i ↦ if i=word then 1 else 0) ∧
          ((G.native H true).search (k+1)).event=none ∧
          (∀ m,k < m → ((G.native H true).search m).event=none) ∧
          (∀ t ∈ Icc (τ+G.pause true) H,G.pulse t=0) ∧
          (k:ℝ)*G.pause true ≤ H := by
  classical
  intro E target ab dT ζ early late room duration blankroom refractory
  let := B.probability
  obtain ⟨A,hA,mass,path⟩ := tube_event P B hB H W hbx hbw hnx hnw H hH le_rfl
  have hp := probReal_add_probReal_compl (μ := B.μ) hprep
  have both := intersection_mass hprep hA (by linarith : 1-εprep ≤ B.μ.real prep) mass
  refine ⟨prep∩A,hprep.inter hA,inter_subset_left,both,?_⟩
  filter_upwards [path,physicalBrownian_good_ae E.own.data.toPhysicalNoiseData]
    with ω hpath hω hgood
  let G := E.supportHistory ω
  have hstart : G.state 0=0 := by rw [physicalGlobal_state_zero]; rfl
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hin (t) (ht : t ∈ Icc (0:ℝ) H) :
      G.input t=W.world t (actionPast t ((G.toFinite H).coupledHistory false).val) ω := by
    exact input_from_native_history P B hB H W ω hω H t ht
  obtain ⟨entry,expired,released,blank,rivals⟩ := enter ω hgood.1
  obtain ⟨τ,ht,hit,pre,next,terminal,post⟩ := native_attention P hsat hres G rfl rfl H k word
    a d U X 0 K δ bx bw ha hdur hU hK hδ hbx.le hbw.le
    (by simpa [hstart,mindActivity,max_eq_right (by linarith [P.activity.g_lt_one] :
        0 ≤ 1-P.activity.g)] using hX)
    (fun i ↦ by simpa [hstart,mindTrace] using hX0)
    (fun i j ↦ by simp [hstart,mindRelation])
    (by
      intro t ht i
      rw [hin t ht]
      exact input ω hgood.1 t ht _ ((G.toFinite H).coupledHistory false).property i)
    (by
      intro t ht
      rw [hin t ⟨ha.trans ht.1.le,ht.2.le.trans horizon⟩]
      exact display ω hgood.1 t ht _ ((G.toFinite H).coupledHistory false).property)
    (by
      intro t ht
      rw [hin t ⟨by linarith [ht.1],ht.2.le⟩]
      exact blankInput ω hgood.1 t ht _ ((G.toFinite H).coupledHistory false).property)
    (hpath hgood.2).1 (hpath hgood.2).2 (by simpa only [zero_add] using close)
    hι hι0 horizon entry expired released blank rivals room duration blankroom
    (refractory ω hgood.1)
  have cost := (native_attention_cost P G rfl H).2 k τ word hit
  exact ⟨τ,ht,hit,cost.1,pre,cost.2.2.2.1,next,terminal,post,cost.2.2.2.2⟩

end
end MindFormal.PageConsequences
