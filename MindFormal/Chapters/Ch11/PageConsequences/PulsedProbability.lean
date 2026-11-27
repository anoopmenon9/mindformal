import MindFormal.Chapters.Ch11.PageConsequences.PulsedQuery
import MindFormal.Example.PageReductions.QueryNoise
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory Filter Page PageReductions.Flat
open scoped NNReal BigOperators

/-- P3's complete actual pulsed calendar and its native read, on the
original positive-noise experiment. The calendar is a finite representation
of the actual effective input, not a prescribed IV winner. Its endpoints may
depend on the sample. The one original two-block bill covers training and
query together; the query's possible focus and continuing II are both paid.
Preparation supplies only the source's complete-segment data and numeric
comparison margins. No future discrepancy, cap or quiet outcome is assumed. -/
theorem pulsed_probability {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters N) (hsat : P.saturated=false) (hres : P.residue=0)
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H T h : ℝ≥0) (hh : 0 < h) (hH : T+h ≤ H)
    (W : ConstructedWorld (mind P) B)
    {C : Type*} [Fintype C]
    (cut : Ω → C → ℝ) (inputJump targetJump : Ω → C → Fin N → ℝ)
    (p : Fin N) (U X K bx bw M sx sw εprep : ℝ)
    (hU : 0 ≤ U) (hK : 0 ≤ K) (hbx : 0 < bx) (hbw : 0 < bw) (hM : 0 ≤ M)
    (hX : 1-P.activity.g+2*bx ≤ X)
    (hnx : ∀ i,P.noise (.inr (.inl i))=sx)
    (hnw : ∀ i j,P.noise (.inl (i,j))=sw)
    (prep : Set Ω) (hprep : MeasurableSet prep) (price : B.μ.real prepᶜ ≤ εprep)
    (hc : ∀ ω ∈ prep, ∀ k,0 ≤ cut ω k)
    (input : ∀ ω ∈ prep, ∀ t ∈ Icc (0:ℝ) (T+h), ∀ hist,
      ChronologicalHistory hist → ∀ i,W.world t (actionPast t hist) ω i ≤ U)
    (signal : ∀ ω ∈ prep, ∀ t ∈ Icc (0:ℝ) T, ∀ i,
      0 ≤ stepSignal (cut ω) (inputJump ω) t i ∧
        stepSignal (cut ω) (inputJump ω) t i ≤ U+P.focus)
    (model : ∀ ω ∈ prep, ∀ t ∈ Icc (0:ℝ) T, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal (cut ω) (inputJump ω) t) i=
        stepSignal (cut ω) (targetJump ω) t i)
    (calendar : ∀ ω ∈ prep, ∀ᵐ t ∂volume,t ∈ Icc (0:ℝ) T →
      (fun i ↦ ((experimentWorld P B hB H W).supportHistory ω).input t i+
        P.focus*((experimentWorld P B hB H W).supportHistory ω).pulse t i)=
          stepSignal (cut ω) (inputJump ω) t)
    (close : P.gain*((1-P.β)*X*(U+P.focus+N*K*X)+P.β*X*(X+K))*(T+h)+bw < K)
    (query : ∀ ω ∈ prep, ∀ t ∈ Ioc (T:ℝ) (T+h), ∀ hist,
      ChronologicalHistory hist → W.world t (actionPast t hist) ω=
        fun i ↦ if i=p then P.activity.σ else 0)
    (row : ∀ ω ∈ prep, ∀ i,∑ j,
      |firstOrderMatrix P (cut ω) (inputJump ω) (targetJump ω) i j T| ≤ M)
    (hL : PageReductions.Query.rate N P.activity.σ M < 1) :
    let E := experimentWorld P B hB H W
    let F := fun ω i j ↦ firstOrderMatrix P (cut ω) (inputJump ω) (targetJump ω) i j T
    let Δ := fun ω ↦ linkError P (U+P.focus) X K
      (jumpVariation (cut ω) (targetJump ω) T) bx bw T
    let DW := fun ω ↦ Δ ω+P.gain*h*PageReductions.Query.force P (P.activity.σ+P.focus) X K+2*bw
    let L := PageReductions.Query.rate N P.activity.σ M
    let EQ := fun ω ↦ X*Real.exp (-P.activity.ν*(1-L)*h)+
      ((N+1)*N*X*DW ω/P.activity.σ+N*P.focus/P.activity.σ+8*bx)/(1-L)
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ prep ∧
      1-εprep-min 1 (tubePrice N sx sw bx bw (T+h)) ≤ B.μ.real good ∧
      ∀ᵐ ω ∂B.μ, ω ∈ good →
        ∃ y,PageReductions.Query.field P.activity.σ P.activity.g (F ω) p y=y ∧
          (∀ i,|mindActivity ((E.supportHistory ω).state (T+h)) i-y i| ≤ EQ ω) ∧
          ∀ i,P.awareness+EQ ω < y i →
            P.awareness < mindActivity ((E.supportHistory ω).state (T+h)) i := by
  intro E F Δ DW L EQ
  let := B.probability
  obtain ⟨A,hA,mass,path⟩ := tube_event P B hB H W hbx hbw hnx hnw (T+h)
    (by positivity) hH
  have hp := probReal_add_probReal_compl (μ := B.μ) hprep
  have both := intersection_mass hprep hA (by linarith : 1-εprep ≤ B.μ.real prep) mass
  refine ⟨prep∩A,hprep.inter hA,inter_subset_left,both,?_⟩
  filter_upwards [path,physicalBrownian_good_ae E.own.data.toPhysicalNoiseData]
    with ω hpath hgood hω
  let G := E.supportHistory ω
  have start : G.state 0=0 := by rw [physicalGlobal_state_zero]; rfl
  have hin (t) (ht : t ∈ Icc (0:ℝ) (T+h)) :
      G.input t=W.world t (actionPast t ((G.toFinite (T+h)).coupledHistory false).val) ω := by
    exact input_from_native_history P B hB H W ω hgood (T+h) t
      (by simpa only [NNReal.coe_add] using ht)
  apply pulsed_query P hsat hres G rfl T h start (cut ω) (inputJump ω) (targetJump ω)
    (hc ω hω.1) p U X K bx bw M hU hK hbx.le hbw.le hM hX
    (by
      intro t ht i
      rw [hin t ht]
      exact input ω hω.1 t ht _ ((G.toFinite (T+h)).coupledHistory false).property i)
    (signal ω hω.1) (model ω hω.1) (calendar ω hω.1)
    (by simpa only [NNReal.coe_add] using (hpath hω.2).1)
    (by simpa only [NNReal.coe_add] using (hpath hω.2).2) close
    (by
      intro t ht
      rw [hin t ⟨by linarith [T.coe_nonneg,ht.1],ht.2⟩]
      exact query ω hω.1 t ht _ ((G.toFinite (T+h)).coupledHistory false).property)
    (row ω hω.1) hL

end
end MindFormal.PageConsequences
