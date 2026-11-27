import MindFormal.Chapters.Ch11.PageConsequences.CoholdQuery
import MindFormal.Example.PageReductions.QueryNoise
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory Filter PageReductions.Flat
open scoped NNReal BigOperators

/-- P1's holding comparison and subsequent T3 read share the original
experiment. Two original innovation windows are charged without independence.
Preparation contains only entering errors/caps and no entering focus. Every
future row discrepancy, quiet cap, fixed point and read error is derived. -/
theorem cohold_probability {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters N) (hsat : P.saturated=false) (hres : P.residue=0)
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (T q H h : ℝ≥0) (hH : 0 < H) (hh : 0 < h) (hT : q+H+h ≤ T)
    (W : ConstructedWorld (mind P) B) (u : Fin N → ℝ)
    (w0 : Fin N → Fin N → ℝ) (p : Fin N)
    {U X K0 K Kbar δ0 δx δr bx bw XQ KQ M bqx bqw sx sw εprep : ℝ}
    (hU : 0 ≤ U) (hu : ∀ i,0 ≤ u i ∧ u i ≤ U)
    (hK : 0 ≤ K) (hKb : 0 ≤ Kbar) (hδ0 : 0 ≤ δ0)
    (hδx : 0 ≤ δx) (hδr : 0 ≤ δr) (hbx : 0 < bx) (hbw : 0 < bw)
    (hX : 1-P.activity.g+2*bx ≤ X) (hbar : X < P.attention)
    (hnx : ∀ i,P.noise (.inr (.inl i))=sx)
    (hnw : ∀ i j,P.noise (.inl (i,j))=sw)
    (close : K0+P.gain*H*PageReductions.Query.force P U X K+bw < K)
    (prep : Set Ω) (hprep : MeasurableSet prep) (price : B.μ.real prepᶜ ≤ εprep)
    (input : ∀ ω ∈ prep, ∀ t ∈ Icc (q:ℝ) (q+H), ∀ hist,
      ChronologicalHistory hist → W.world t (actionPast t hist) ω=u)
    (query : ∀ ω ∈ prep, ∀ t ∈ Ioc ((q:ℝ)+H) (q+H+h), ∀ hist,
      ChronologicalHistory hist → W.world t (actionPast t hist) ω=
        fun i ↦ if i=p then P.activity.σ else 0) :
    let E := experimentWorld P B hB T W
    let a := normalizedTarget P.activity.σ P.activity.g u
    let dT := (N+1)*N*K*X/P.activity.σ
    let D := 2*δx/P.activity.ν+δr/P.rate+2*H*(dT+4*bx)
    let Δ := Real.exp (P.gain*loss P X*H)*
      (δ0+bw+P.gain*((1-P.β)*U+2*P.β*X+(2*(1-P.β)*N*X+P.β)*Kbar)*D)
    let Wbar := fun i ↦ coholdRow P.gain P.β (u i) (a i) a (w0 i) H
    0 < ∑ i,a i^2 →
    (∀ ω ∈ prep,
      let G := E.supportHistory ω
      (∀ i,mindActivity (G.state q) i+2*bx ≤ X) ∧
      (∀ i,mindTrace (G.state q) i () ≤ X) ∧
      (∀ i j,|mindRelation (G.state q) i j| ≤ K0) ∧ G.pulse q=0 ∧
      (∀ i,|mindActivity (G.state q) i-a i| ≤ δx) ∧
      (∀ i,|mindTrace (G.state q) i ()-a i| ≤ δr) ∧
      (∀ i,‖mindRelation (G.state q) i-w0 i‖ ≤ δ0)) →
    (∀ t ∈ Icc (0:ℝ) H, ∀ i j,|coholdRow P.gain P.β (u i) (a i) a (w0 i) t j| ≤ Kbar) →
    0 ≤ KQ → 0 ≤ M → 0 < bqx → 0 < bqw → X+2*bqx ≤ XQ → XQ < P.attention →
    (∀ i j,0 ≤ Wbar i j) → (∀ i,∑ j,|Wbar i j| ≤ M) →
    PageReductions.Query.rate N P.activity.σ M < 1 →
    Kbar+Δ+P.gain*h*PageReductions.Query.force P P.activity.σ XQ KQ+bqw < KQ →
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ prep ∧
      1-εprep-min 1 (tubePrice N sx sw bx bw H)-min 1 (tubePrice N sx sw bqx bqw h) ≤
        B.μ.real good ∧
      ∀ᵐ ω ∂B.μ, ω ∈ good →
        ∃ y,PageReductions.Query.field P.activity.σ P.activity.g Wbar p y=y ∧
          (∀ i,|mindActivity ((E.supportHistory ω).state (q+H+h)) i-y i| ≤
            PageReductions.Query.queryError P XQ KQ Δ M bqx bqw h) ∧
          ∀ i,P.awareness+PageReductions.Query.queryError P XQ KQ Δ M bqx bqw h < y i →
            P.awareness < mindActivity ((E.supportHistory ω).state (q+H+h)) i := by
  intro E a dT D Δ Wbar hA enter comp hKQ hM hbqx hbqw hXQ hbarQ hW hrow hL closeQ
  let := B.probability
  have hqH : q+H ≤ T := (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ h from zero_le)).trans hT
  obtain ⟨A,hAmeas,Amass,Apath⟩ := tube_event_from P B hB T W hbx hbw hnx hnw q H hH hqH
  obtain ⟨C,hC,Cmass,Cpath⟩ := tube_event_from P B hB T W hbqx hbqw hnx hnw (q+H) h hh hT
  have prepMass := probReal_add_probReal_compl (μ := B.μ) hprep
  have firstMass : 1-(εprep+min 1 (tubePrice N sx sw bx bw H)) ≤ B.μ.real (prep∩A) := by
    have hm := intersection_mass hprep hAmeas (by linarith : 1-εprep ≤ B.μ.real prep) Amass
    linarith only [hm]
  have mass := intersection_mass (hprep.inter hAmeas) hC firstMass Cmass
  refine ⟨(prep∩A)∩C,(hprep.inter hAmeas).inter hC,
    fun _ ht ↦ ht.1.1,by linarith only [mass],?_⟩
  filter_upwards [Apath,Cpath,physicalBrownian_good_ae E.own.data.toPhysicalNoiseData]
    with ω ha hc hgood hω
  let G := E.supportHistory ω
  obtain ⟨ex,er,ew,noenter,dx,dr,dw⟩ := enter ω hω.1.1
  have hin : ∀ t ∈ Icc (0:ℝ) H,G.input (q+t)=u := by
    intro t ht
    rw [input_from_native_history P B hB T W ω hgood (q+H+h) (q+t)
      ⟨by linarith [q.coe_nonneg,ht.1],by
        simpa only [NNReal.coe_add] using
          (show (q:ℝ)+t ≤ (q:ℝ)+H+h by linarith [ht.2,h.coe_nonneg])⟩]
    exact input ω hω.1.1 (q+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ _
      ((G.toFinite (q+H+h)).coupledHistory false).property
  have hquery : ∀ t ∈ Ioc ((q:ℝ)+H) (q+H+h),
      G.input t=fun i ↦ if i=p then P.activity.σ else 0 := by
    intro t ht
    rw [input_from_native_history P B hB T W ω hgood (q+H+h) t
      ⟨by linarith [q.coe_nonneg,H.coe_nonneg,ht.1],by simpa only [NNReal.coe_add] using ht.2⟩]
    exact query ω hω.1.1 t ht _ ((G.toFinite (q+H+h)).coupledHistory false).property
  obtain ⟨y,hy,herr⟩ := cohold_query P hsat hres G rfl rfl q H u w0 hU hu hK hKb hδ0 hδx hδr
    hbx.le hbw.le hX hbar ex er ew noenter hin (ha hω.1.2).1 (ha hω.1.2).2 close
    hA dx dr dw comp h p XQ KQ M bqx bqw hKQ hM hbqx.le hbqw.le hXQ hbarQ hW hrow hL hquery
    (by simpa only [NNReal.coe_add] using (hc hω.2).1)
    (by simpa only [NNReal.coe_add] using (hc hω.2).2) closeQ
  refine ⟨y,hy,herr,?_⟩
  intro i hi
  linarith [(abs_le.mp (herr i)).1]

end
end MindFormal.PageConsequences
