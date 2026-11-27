import MindFormal.Chapters.Ch19.ProbeLearning
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ProjectedProbe
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
open ProjectedHistory
variable {Ω D J : Type*} [MeasurableSpace Ω] [Fintype D] [Fintype J]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The own-noise probe certificate charges exactly the projected learning
loadings and one common enclosure failure. All remaining hypotheses are the
entry's probe holds on that enclosure. Every stored K is computed by PV20.1.3. -/
theorem probe_certificate (E : StateExperiment Ω N n T Λ J)
    (G G' : Ω → PhysicalGlobalData N n T Λ)
    (hd : ∀ ω, (G' ω).data = (G ω).data)
    (hdata : ∀ ω, (G ω).data = (E.supportHistory ω).data)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (b : OrthonormalBasis D ℝ Sᗮ)
    (R : Finset (Fin N)) (allowance σ : Fin N → D → ℝ)
    (ha : ∀ j d, 0 < allowance j d) (other : Fin N → ℝ)
    (a : ℝ≥0) (hlearn : a ≤ E.horizon) {H Z d₀ : ℝ} (hH : 0 ≤ H) (hd₀ : 0 ≤ d₀)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
    (he : 1 - ε ≤ E.ground.μ.real enclosure)
    (hl : ∀ ω ∈ enclosure, ∀ j d,
      E.LinearLoadingBound (rowFunctional j (b d).val) a (σ j d) ω)
    (z : Ω → HorizonTime H → EuclideanSpace ℝ (Fin N))
    (hz : ∀ ω ∈ enclosure, ∀ s, z ω s ∈ Sᗮ)
    (hZ : ∀ ω ∈ enclosure, ∀ s, ‖z ω s‖ ≤ Z)
    (inputs : Set ℝ) (Lψ : ℝ≥0) (hψ : LipschitzOnWith Lψ E.mind.transform.ψ inputs)
    (hI : ∀ ω ∈ enclosure, ∀ s : HorizonTime H, ∀ j,
      raw (G ω) ((a : ℝ)+s) j ∈ inputs ∧ raw (G' ω) ((a : ℝ)+s) j ∈ inputs)
    (hbill : ∀ ω ∈ enclosure, ∀ s : HorizonTime H, ∀ j,
      |raw (G ω) ((a : ℝ)+s) j-raw (G' ω) ((a : ℝ)+s) j-
        inner ℝ (WithLp.toLp 2 ((E.supportHistory ω).W a j)) (z ω s)-
        ∑ k : R, (E.supportHistory ω).W a j k*
          ((G ω).x ((a : ℝ)+s) k-(G' ω).x ((a : ℝ)+s) k)| ≤ other j)
    (hdriver : ∀ ω ∈ enclosure, ∀ s : HorizonTime H, ∀ i : R,
      (G ω).driver ((a : ℝ)+s).toNNReal (.inr (.inl i))-(G ω).driver a (.inr (.inl i)) =
        (G' ω).driver ((a : ℝ)+s).toNNReal (.inr (.inl i))-(G' ω).driver a (.inr (.inl i)))
    (hstart : ∀ ω ∈ enclosure, ‖fun i : R ↦ (G ω).x a i-(G' ω).x a i‖ ≤ d₀) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1-min 1 (ε+∑ jd : Fin N × D,
        ItoFiltration.projectedNoisePrice (allowance jd.1 jd.2) (σ jd.1 jd.2) a) ≤
          E.ground.μ.real good ∧ ∀ ω ∈ good,
      (∀ j t, t ∈ Icc 0 (a : ℝ) →
        ‖vectorNoise (E.supportHistory ω) j (fun d ↦ (b d).val) t‖ ≤
          Real.sqrt (∑ d, allowance j d ^ 2)) ∧ ∀ s : HorizonTime H,
      let L := feedback Lψ E.mind.activity.σ R ((E.supportHistory ω).W a)
      let K := storedBill E ω (fun d ↦ (b d).val)
        (fun j ↦ Real.sqrt (∑ d, allowance j d ^ 2)) a
      let Δ := offset Lψ E.mind.activity.σ Z K other
      let bound := d₀*Real.exp (E.mind.activity.ν*(L-1)*s)+Δ*probeFactor E.mind.activity.ν L s
      ‖fun i : R ↦ (G ω).x ((a : ℝ)+s) i-(G' ω).x ((a : ℝ)+s) i‖ ≤ bound ∧
      ∀ i : R, ∀ α μ, bound < 2*μ →
        ¬ (α+μ ≤ (G ω).x ((a : ℝ)+s) i ∧ (G' ω).x ((a : ℝ)+s) i ≤ α-μ) := by
  obtain ⟨good,hgm,hge,hprob,hgood⟩ := vector_allowance_event_own E
    (fun j : Fin N ↦ j) (fun _ d ↦ (b d).val) hlearn allowance σ ha enclosure hm he hl
  refine ⟨good,hgm,hge,hprob,?_⟩
  intro ω hω
  refine ⟨fun j t ht ↦ (hgood ω hω j t ht).1,fun s ↦ ?_⟩
  apply probe_from_learning E ω (G ω) (G' ω) (hd ω) (hdata ω) S b R _ other
    a.coe_nonneg hH hd₀ (fun j t ht ↦ (hgood ω hω j t ht).1)
    (z ω) (hz ω (hge hω)) (hZ ω (hge hω)) inputs Lψ hψ
    (hI ω (hge hω)) (hbill ω (hge hω)) _ (hstart ω (hge hω)) s
  intro t i
  simpa only [Real.toNNReal_coe] using hdriver ω (hge hω) t i

end
end MindFormal.ProjectedProbe
