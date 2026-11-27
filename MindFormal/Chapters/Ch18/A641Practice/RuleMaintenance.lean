import MindFormal.Chapters.Ch18.A641Practice.ProbeRead
import MindFormal.Run.A641Practice.MaintenanceDose

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory Readiness ProjectedHistory ProjectedProbe
open scoped BigOperators NNReal
variable {Ω D J : Type*} [MeasurableSpace Ω] [Fintype D] [Fintype J]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A represented rule has the same complete learned-use and maintenance
requirements as every other content: the full calibrated read obstruction
still applies, and common experience past the actual receiver-dose deadline
loses its needed signed contrast, regardless of its payment label. This
uses the actual full native coefficients and original contrast noise; the
separate paid-practice construction establishes compatibility with retention. -/
@[clause "24.17" 36]
theorem result_24_17_36_L646 (E control : StateExperiment Ω N n T Λ J)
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
      completeProbeReadBound E ω S b R allowance other a Lψ Z d₀ s<2*clearance)
    (ω : Ω) (i j k : Fin N) {t noise need : ℝ} (ht : 0≤t)
    (hcommon : ∀ s∈Icc 0 t,actualPresence (E.supportHistory ω) j s=actualPresence (E.supportHistory ω) k s)
    (hloss : ∀ s∈Icc 0 t,0≤contrastLoss (E.supportHistory ω) i s)
    (hnoise : ∀ s∈Icc 0 t,|contrastNoise (E.supportHistory ω) i j k s|≤noise)
    (hcontrast : 0<contrast (E.supportHistory ω) i j k 0) (hneed : 2*noise<need)
    (hdose : Real.log (contrast (E.supportHistory ω) i j k 0/(need-2*noise))<
      ∫ s in (0:ℝ)..t,contrastLoss (E.supportHistory ω) i s) :
    E.ground.μ.real (answeredFrom E Q bar clearance (fun _ ↦ a) (a+H))≤
      εControl+min 1 (ε+∑ jd : Fin N × D,
        ItoFiltration.projectedNoisePrice (allowance jd.1 jd.2) (σ jd.1 jd.2) a) ∧
      contrast (E.supportHistory ω) i j k t<need := by
  constructor
  · exact result_24_17_35_L646 E control hd S b R Q hQ allowance σ ha other a H hlearn hd₀
      enclosure hm he hl z hz hZ inputs Lψ hψ hI hbill hdriver hstart
      bar clearance badControl εControl hbad hquiet hmargin
  · exact common_contrast_deadline (E.supportHistory ω) i j k ht hcommon hloss hnoise hcontrast hneed hdose

end
end MindFormal.A641Practice
