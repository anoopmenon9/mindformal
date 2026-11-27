import MindFormal.Chapters.Ch19.ProbeCertificate
import MindFormal.Run.ReadinessAnswer
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory Readiness ProjectedHistory ProjectedProbe
open scoped BigOperators NNReal
variable {Ω D J : Type*} [MeasurableSpace Ω] [Fintype D] [Fintype J]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The read bill uses the actually retained projected rows, their entire
learning forcing and original innovation allowances, the full reference
receiver matrix, all other raw-input routes, and the entering discrepancy. -/
def completeProbeReadBound (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (b : OrthonormalBasis D ℝ Sᗮ)
    (R : Finset (Fin N)) (allowance : Fin N → D → ℝ) (other : Fin N → ℝ)
    (a : ℝ≥0) (Lψ : ℝ≥0) (Z d₀ s : ℝ) : ℝ :=
  let L := feedback Lψ E.mind.activity.σ R ((E.supportHistory ω).W a)
  let K := storedBill E ω (fun d ↦ (b d).val)
    (fun j ↦ Real.sqrt (∑ d,allowance j d^2)) a
  d₀*Real.exp (E.mind.activity.ν*(L-1)*s)+
    offset Lψ E.mind.activity.σ Z K other*probeFactor E.mind.activity.ν L s

/-- RD21.3's separate read test for retained storage. The two paths are
actual own-noise experiments. The full raw-input bill includes every
direct, value, trace, focus, changed relation, recurrent and returned-input
route in every pool row; matching is imposed on actual cumulative receiver
innovations. The projected learning excursions and their probability are
derived from their stopped loading bounds. All calibrated implication
carriers are charged. A native answer inside the inclusive read window is
then impossible on the joint certificate, yielding the union failure price.
No projected activity estimate or successful/unsuccessful answer is supplied
as a hypothesis. -/
@[clause "24.6" 5]
theorem result_24_6_5_L646 (E control : StateExperiment Ω N n T Λ J)
    (hd : control.mind=E.mind)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (b : OrthonormalBasis D ℝ Sᗮ)
    (R : Finset (Fin N)) (Q : Instrument N) (hQ : ∀ q ∈ Q,q.2.1 ∈ R)
    (allowance σ : Fin N → D → ℝ) (ha : ∀ j d,0<allowance j d)
    (other : Fin N → ℝ) (a H : ℝ≥0) (hlearn : a≤E.horizon) {Z d₀ : ℝ} (hd₀ : 0≤d₀)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
    (he : 1-ε≤E.ground.μ.real enclosure)
    (hl : ∀ ω ∈ enclosure,∀ j d,
      E.LinearLoadingBound (rowFunctional j (b d).val) a (σ j d) ω)
    (z : Ω → HorizonTime (H:ℝ) → EuclideanSpace ℝ (Fin N))
    (hz : ∀ ω ∈ enclosure,∀ s,z ω s ∈ Sᗮ)
    (hZ : ∀ ω ∈ enclosure,∀ s,‖z ω s‖≤Z)
    (inputs : Set ℝ) (Lψ : ℝ≥0) (hψ : LipschitzOnWith Lψ E.mind.transform.ψ inputs)
    (hI : ∀ ω ∈ enclosure,∀ s : HorizonTime (H:ℝ),∀ j,
      raw (E.supportHistory ω) ((a:ℝ)+s) j ∈ inputs ∧
      raw (control.supportHistory ω) ((a:ℝ)+s) j ∈ inputs)
    (hbill : ∀ ω ∈ enclosure,∀ s : HorizonTime (H:ℝ),∀ j,
      |raw (E.supportHistory ω) ((a:ℝ)+s) j-raw (control.supportHistory ω) ((a:ℝ)+s) j-
        inner ℝ (WithLp.toLp 2 ((E.supportHistory ω).W a j)) (z ω s)-
        ∑ k : R,(E.supportHistory ω).W a j k*
          ((E.supportHistory ω).x ((a:ℝ)+s) k-(control.supportHistory ω).x ((a:ℝ)+s) k)|≤other j)
    (hdriver : ∀ ω ∈ enclosure,∀ s : HorizonTime (H:ℝ),∀ i : R,
      (E.supportHistory ω).driver ((a:ℝ)+s).toNNReal (.inr (.inl i))-
          (E.supportHistory ω).driver a (.inr (.inl i)) =
        (control.supportHistory ω).driver ((a:ℝ)+s).toNNReal (.inr (.inl i))-
          (control.supportHistory ω).driver a (.inr (.inl i)))
    (hstart : ∀ ω ∈ enclosure,
      ‖fun i : R ↦ (E.supportHistory ω).x a i-(control.supportHistory ω).x a i‖≤d₀)
    (bar clearance : ℝ) (badControl : Set Ω) (εControl : ℝ)
    (hbad : E.ground.μ.real badControl≤εControl)
    (hquiet : ∀ ω,ω ∉ badControl → ∀ s : HorizonTime (H:ℝ),∀ q ∈ Q,
      (control.supportHistory ω).x ((a:ℝ)+s) q.2.1≤bar-clearance)
    (hmargin : ∀ ω ∈ enclosure,∀ s : HorizonTime (H:ℝ),
      completeProbeReadBound E ω S b R allowance other a Lψ Z d₀ s<2*clearance) :
    E.ground.μ.real (answeredFrom E Q bar clearance (fun _ ↦ a) (a+H))≤
      εControl+min 1 (ε+∑ jd : Fin N × D,
        ItoFiltration.projectedNoisePrice (allowance jd.1 jd.2) (σ jd.1 jd.2) a) := by
  have hdata (ω : Ω) : (control.supportHistory ω).data=(E.supportHistory ω).data := by
    change canonicalPresenceData control.mind.drift=canonicalPresenceData E.mind.drift
    rw [hd]
  obtain ⟨good,hgm,hge,hp,hgood⟩ := probe_certificate E E.supportHistory control.supportHistory
    hdata (fun _ ↦ rfl) S b R allowance σ ha other a hlearn H.coe_nonneg hd₀
    enclosure hm he hl z hz hZ inputs Lψ hψ hI hbill hdriver hstart
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  have hcomp : E.ground.μ.real goodᶜ ≤ min 1 (ε+∑ jd : Fin N × D,
      ItoFiltration.projectedNoisePrice (allowance jd.1 jd.2) (σ jd.1 jd.2) a) := by
    have hc := probReal_add_probReal_compl (μ:=E.ground.μ) hgm
    linarith
  apply (measureReal_mono (μ:=E.ground.μ) (s₂:=badControl ∪ goodᶜ) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add hbad hcomp))
  intro ω hanswer
  by_contra hn
  have hω : ω ∈ good := by
    by_contra hg
    exact hn (Or.inr hg)
  have hnot : ω ∉ badControl := fun hh ↦ hn (Or.inl hh)
  obtain ⟨t,hat,ht,q,hq,_,himp,_⟩ := (answeredFrom_iff E Q bar clearance (fun _ ↦ a) (a+H) ω).mp hanswer
  let s : HorizonTime (H:ℝ) := ⟨(t:ℝ)-a,⟨by exact sub_nonneg.mpr hat,by
    change (t:ℝ)-(a:ℝ)≤(H:ℝ)
    have ht' : (t:ℝ)≤(a:ℝ)+(H:ℝ) := ht
    linarith⟩⟩
  have htime : (a:ℝ)+(s:ℝ)=(t:ℝ) := by dsimp only [s];ring
  have hex := ((hgood ω hω).2 s).2 ⟨q.2.1,hQ q hq⟩ bar clearance
    (hmargin ω (hge hω) s)
  apply hex
  refine ⟨?_,hquiet ω hnot s q hq⟩
  simpa only [htime] using himp

/-- Retention alone is not a calibrated read. For every native instrument,
the complete projected storage and alternative-route bill gives the finite
response obstruction below. This is CA's separate read requirement: no
recognition result follows from the size of a stored contrast alone. -/
@[clause "24.17" 35]
theorem result_24_17_35_L646 (E control : StateExperiment Ω N n T Λ J)
    (hd : control.mind=E.mind)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (b : OrthonormalBasis D ℝ Sᗮ)
    (R : Finset (Fin N)) (Q : Instrument N) (hQ : ∀ q ∈ Q,q.2.1 ∈ R)
    (allowance σ : Fin N → D → ℝ) (ha : ∀ j d,0<allowance j d)
    (other : Fin N → ℝ) (a H : ℝ≥0) (hlearn : a≤E.horizon) {Z d₀ : ℝ} (hd₀ : 0≤d₀)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
    (he : 1-ε≤E.ground.μ.real enclosure)
    (hl : ∀ ω ∈ enclosure,∀ j d,
      E.LinearLoadingBound (rowFunctional j (b d).val) a (σ j d) ω)
    (z : Ω → HorizonTime (H:ℝ) → EuclideanSpace ℝ (Fin N))
    (hz : ∀ ω ∈ enclosure,∀ s,z ω s ∈ Sᗮ)
    (hZ : ∀ ω ∈ enclosure,∀ s,‖z ω s‖≤Z)
    (inputs : Set ℝ) (Lψ : ℝ≥0) (hψ : LipschitzOnWith Lψ E.mind.transform.ψ inputs)
    (hI : ∀ ω ∈ enclosure,∀ s : HorizonTime (H:ℝ),∀ j,
      raw (E.supportHistory ω) ((a:ℝ)+s) j ∈ inputs ∧
      raw (control.supportHistory ω) ((a:ℝ)+s) j ∈ inputs)
    (hbill : ∀ ω ∈ enclosure,∀ s : HorizonTime (H:ℝ),∀ j,
      |raw (E.supportHistory ω) ((a:ℝ)+s) j-raw (control.supportHistory ω) ((a:ℝ)+s) j-
        inner ℝ (WithLp.toLp 2 ((E.supportHistory ω).W a j)) (z ω s)-
        ∑ k : R,(E.supportHistory ω).W a j k*
          ((E.supportHistory ω).x ((a:ℝ)+s) k-(control.supportHistory ω).x ((a:ℝ)+s) k)|≤other j)
    (hdriver : ∀ ω ∈ enclosure,∀ s : HorizonTime (H:ℝ),∀ i : R,
      (E.supportHistory ω).driver ((a:ℝ)+s).toNNReal (.inr (.inl i))-
          (E.supportHistory ω).driver a (.inr (.inl i)) =
        (control.supportHistory ω).driver ((a:ℝ)+s).toNNReal (.inr (.inl i))-
          (control.supportHistory ω).driver a (.inr (.inl i)))
    (hstart : ∀ ω ∈ enclosure,
      ‖fun i : R ↦ (E.supportHistory ω).x a i-(control.supportHistory ω).x a i‖≤d₀)
    (bar clearance : ℝ) (badControl : Set Ω) (εControl : ℝ)
    (hbad : E.ground.μ.real badControl≤εControl)
    (hquiet : ∀ ω,ω ∉ badControl → ∀ s : HorizonTime (H:ℝ),∀ q ∈ Q,
      (control.supportHistory ω).x ((a:ℝ)+s) q.2.1≤bar-clearance)
    (hmargin : ∀ ω ∈ enclosure,∀ s : HorizonTime (H:ℝ),
      completeProbeReadBound E ω S b R allowance other a Lψ Z d₀ s<2*clearance) :
    E.ground.μ.real (answeredFrom E Q bar clearance (fun _ ↦ a) (a+H))≤
      εControl+min 1 (ε+∑ jd : Fin N × D,
        ItoFiltration.projectedNoisePrice (allowance jd.1 jd.2) (σ jd.1 jd.2) a) := by
  exact result_24_6_5_L646 E control hd S b R Q hQ allowance σ ha other a H hlearn hd₀
    enclosure hm he hl z hz hZ inputs Lψ hψ hI hbill hdriver hstart
    bar clearance badControl εControl hbad hquiet hmargin

end
end MindFormal.A641Practice
