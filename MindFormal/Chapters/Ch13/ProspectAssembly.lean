import MindFormal.Chapters.Ch13.ProspectCurves
import MindFormal.Chapters.Ch13.ProspectExposure
import MindFormal.Chapters.Ch13.ProspectRouting
import MindFormal.Chapters.Ch13.ProspectTransfer
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.Prospect
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- The finite prospect score is computed from the complete reference
outcome fields and the separately learned exposure states. -/
def encodedScore {N n K : ℕ} {T Λ J : Type*} [Fintype T]
    (I : EquationInstance N n T Λ J) (projection : T → Fin n → ℝ)
    (curve : Bool → ℝ → MindState (Fin N) n T Λ) (baseline : ℝ)
    (exposure : Bool → ℝ → MindState (Fin N) n T Λ) (code : Fin N)
    (prob : Fin N → Fin K → ℝ) (side : Fin K → Bool) (amount : Fin K → ℝ)
    (i : Fin N) : ℝ :=
  ∑ j, settledExposure I exposure code (prob i j)*
    (projectedForecast I projection (curve (side j) (amount j))-baseline)

/-- PT1.5, PT1.9, PT1.11 and PT1.13--15 assembled on one admitted mind.
All learned field, exposure, routing and local encodings are separate E
conditions. No stationary law or native event is assumed. -/
theorem assembled_prospect
    {Ω : Type*} [MeasurableSpace Ω] {N n K : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}
    (projection : T → Fin n → ℝ)
    (curve_u curve_q : Bool → ℝ → Fin N → ℝ) (curve_s : Bool → ℝ → MindState (Fin N) n T Λ)
    (curve_code : Bool → Fin N) (Pc Hc basec : ℝ) (Dc dc gc : Bool → ℝ)
    (hPc : 0 < Pc) (hDc : ∀ side, 0 < Dc side)
    (hAc : ∀ side, 0 < gc side * (dc side-E.mind.activity.g*Dc side))
    (hactivec : ∀ side, ∀ h ∈ Icc 0 Hc, 0 ≤ (dc side-E.mind.activity.g*Dc side)*h)
    (h_fieldsc : ∀ side, ∀ h ∈ Icc 0 Hc,
      (assembledInputs E.mind.drift (curve_u side h) (curve_q side h) (curve_s side h)) (curve_code side) =
        E.mind.activity.g*Pc+dc side*h ∧
      pool E.mind.activity.σ (assembledInputs E.mind.drift (curve_u side h) (curve_q side h) (curve_s side h)) = Pc+Dc side*h)
    (h_presencec : ∀ side, ∀ h ∈ Icc 0 Hc, E.mind.presence (mindTrace (curve_s side h) (curve_code side)) =
      normalizedTarget E.mind.activity.σ E.mind.activity.g
        (assembledInputs E.mind.drift (curve_u side h) (curve_q side h) (curve_s side h)) (curve_code side))
    (h_readsc : ∀ side, ∀ h ∈ Icc 0 Hc,
      (∑ a, ∑ b, projection a b * mindValue (curve_s side h) (curve_code side) b a) =
        (if side then 1 else -1)*gc side)
    (h_otherc : ∀ side, ∀ h ∈ Icc 0 Hc,
      (∑ j ∈ Finset.univ.erase (curve_code side), E.mind.presence (mindTrace (curve_s side h) j) *
        ∑ a, ∑ b, projection a b * mindValue (curve_s side h) j b a) = basec)
    (exposure_u exposure_q : Bool → ℝ → Fin N → ℝ) (exposure_s : Bool → ℝ → MindState (Fin N) n T Λ)
    (exposure_code : Fin N) (Ae de Je : ℝ) (hAe : 0 < Ae) (hJe : 0 < Je) (hJed : Je < de)
    (hfloore : E.mind.activity.g*(de+1)<Je)
    (hstronge : E.mind.activity.g/4<de*(Je-E.mind.activity.g*(de+1)))
    (h_loade : ∀ side p, p ∈ Icc 0 1 →
      assembledInputs E.mind.drift (exposure_u side p) (exposure_q side p) (exposure_s side p) exposure_code=Ae*Je ∧
      pool E.mind.activity.σ (assembledInputs E.mind.drift (exposure_u side p) (exposure_q side p) (exposure_s side p))=
        Ae*(de+(if side then p else 1-p)))
    (h_presencee : ∀ side p, p ∈ Icc 0 1 →
      E.mind.presence (mindTrace (exposure_s side p) exposure_code)=normalizedTarget E.mind.activity.σ E.mind.activity.g
        (assembledInputs E.mind.drift (exposure_u side p) (exposure_q side p) (exposure_s side p)) exposure_code)
    (side : Fin K → Bool) (amount : Fin K → ℝ)
    (h_amount : ∀ j, amount j ∈ Icc 0 Hc)
    (prob : Fin N → Fin K → ℝ) (h_prob : ∀ i j, prob i j ∈ Icc 0 1)
    (bank : Fin N → MindState (Fin N) n T Λ)
    (codes : Fin N → Finset (Fin N)) (standalone : Fin N → Fin K → Fin N → ℝ)
    (mass base : Fin N → ℝ) (h_mass : ∀ i, 0 < mass i)
    (h_standalone : ∀ i j, ∑ c ∈ codes i, standalone i j c*
      (∑ a, ∑ b, projection a b*mindValue (bank i) c b a) =
        projectedForecast E.mind projection (curve_s (side j) (amount j))-basec)
    (h_routing : ∀ i, routingResidual
      (fun c ↦ E.mind.presence (mindTrace (bank i) c))
      (fun c ↦ ∑ a, ∑ b, projection a b*mindValue (bank i) c b a)
      (codes i) (fun j ↦ settledExposure E.mind exposure_s exposure_code (prob i j))
      (standalone i) (mass i) (base i)=0)
    (B : OwnBox E H) (C : LoadComparison B) (R : OutputComparison C)
    (keep : Fin N → Bool)
    (hH : H ≤ E.horizon) (hcell : C.cells=1) (hstart : ∀ i, keep i=true → C.start i=0)
    (ex0 dT ev0 L bridge : ℝ) (hex : 0 ≤ ex0) (hdT : 0 ≤ dT)
    (hev : 0 ≤ ev0) (hL : 0 ≤ L) (hbridge : 0 ≤ bridge)
    (hbx : 0 ≤ B.ϖx) (hbv : 0 ≤ B.ϖv)
    (h_enter : ∀ i, keep i=true → C.startError i ≤ ex0)
    (h_errors : ∀ i, 0 ≤ C.error 0 i)
    (h_support : ∀ i, keep i=true → (C.error 0 i+∑ j,C.error 0 j)/E.mind.activity.σ ≤ dT)
    (h_value : ∀ i, keep i=true → ∀ b a, R.initialError i b a ≤ ev0)
    (h_activity_read : ∀ i, keep i=true → R.activityModulus i ≤ 1)
    (h_value_read : ∀ i, keep i=true → (∑ b, ∑ a, R.valueModulus i b a) ≤ L)
    (offset χ : ℝ)
    (h_local : ∀ i, keep i=true → ∀ t ∈ Icc (0:ℝ) H,
      |physicalReadReal E.mind.reads.output (C.reference i t) (R.value i)-
        (C.reference i t+offset+χ*((projectedForecast E.mind projection (bank i)-base i)/mass i))| ≤ bridge)
    (h_outside : ∀ s0 ∈ B.starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val →
      ∀ j, E.mind.reads.outputs j=true → keep j=false →
        E.mind.reads.scores false s j<E.mind.reads.actionBar)
    (w : Fin N) (hw : E.mind.reads.outputs w=true) (hkw : keep w=true)
    (h_margin : ∀ i, keep i=true → ex0+dT+4*B.ϖx+L*(ev0+B.Kv*H+B.ϖv)+bridge <
      E.mind.reads.actionBar-(offset+χ*(encodedScore E.mind projection curve_s basec exposure_s exposure_code prob side amount) i))
    (h_deadline : E.mind.reads.actionBar-(offset+χ*(encodedScore E.mind projection curve_s basec exposure_s exposure_code prob side amount) w)+
      (ex0+dT+4*B.ϖx+L*(ev0+B.Kv*H+B.ϖv)+bridge) ≤
      referenceActivity E.mind.activity.ν
        (normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) w) 0 H)
    (h_pairs : ∀ j, j ≠ w → E.mind.reads.outputs j=true → keep j=true →
      0 < normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) j →
      (E.mind.reads.actionBar-(offset+χ*(encodedScore E.mind projection curve_s basec exposure_s exposure_code prob side amount) w)+
        (ex0+dT+4*B.ϖx+L*(ev0+B.Kv*H+B.ϖv)+bridge))*
          normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) j <
      (E.mind.reads.actionBar-(offset+χ*(encodedScore E.mind projection curve_s basec exposure_s exposure_code prob side amount) j)-
        (ex0+dT+4*B.ϖx+L*(ev0+B.Kv*H+B.ϖv)+bridge))*
          normalizedTarget E.mind.activity.σ E.mind.activity.g (C.load 0) w) :
    (∀ side, ∀ h ∈ Icc 0 Hc,
      projectedForecast E.mind projection (curve_s side h)-basec =
        (if side then 1 else -1)*branch (gc side*(dc side-E.mind.activity.g*Dc side)) Pc (Dc side) h ∧
      HasDerivAt (branch (gc side*(dc side-E.mind.activity.g*Dc side)) Pc (Dc side))
        (branchSlope (gc side*(dc side-E.mind.activity.g*Dc side)) Pc (Dc side) h) h ∧
      HasDerivAt (branchSlope (gc side*(dc side-E.mind.activity.g*Dc side)) Pc (Dc side))
        (branchCurvature (gc side*(dc side-E.mind.activity.g*Dc side)) Pc (Dc side) h) h ∧
      0 < branchSlope (gc side*(dc side-E.mind.activity.g*Dc side)) Pc (Dc side) h ∧
      branchCurvature (gc side*(dc side-E.mind.activity.g*Dc side)) Pc (Dc side) h < 0) ∧
    ((∀ p ∈ Icc 0 1, settledExposure E.mind exposure_s exposure_code p=weight de Je E.mind.activity.g p) ∧
    StrictMonoOn (settledExposure E.mind exposure_s exposure_code) (Icc 0 1) ∧
    settledExposure E.mind exposure_s exposure_code 0=0 ∧ settledExposure E.mind exposure_s exposure_code 1=1 ∧
    (∀ p ∈ Icc 0 1, settledExposure E.mind exposure_s exposure_code (1-p)=1-settledExposure E.mind exposure_s exposure_code p) ∧
    (∀ p ∈ Ioo 0 (1/2), p<settledExposure E.mind exposure_s exposure_code p) ∧
    (∀ p ∈ Ioo (1/2) 1, settledExposure E.mind exposure_s exposure_code p<p)) ∧
    (∀ i, projectedForecast E.mind projection (bank i)=base i+mass i*(encodedScore E.mind projection curve_s basec exposure_s exposure_code prob side amount) i) ∧
    (∀ i, (encodedScore E.mind projection curve_s basec exposure_s exposure_code prob side amount) i = ∑ j, weight de Je E.mind.activity.g (prob i j)*
      ((if side j then 1 else -1)*branch (gc (side j)*(dc (side j)-E.mind.activity.g*Dc (side j)))
        Pc (Dc (side j)) (amount j))) ∧
    1-B.errorProbability ≤ E.ground.μ.real
      {ω | ∃ t ∈ Icc (0:ℝ) H, E.supportRecord H false 0 ω=(t,Sum.inl w)} := by
  have hc := two_sided_curve E.mind projection curve_u curve_q curve_s curve_code
    Pc Hc basec Dc dc gc hPc hDc hAc hactivec h_fieldsc h_presencec h_readsc h_otherc
  have he := settled_weights E.mind exposure_u exposure_q exposure_s exposure_code
    Ae de Je hAe hJe hJed hfloore hstronge h_loade h_presencee
  have hr (i : Fin N) : projectedForecast E.mind projection (bank i)=base i+mass i*(encodedScore E.mind projection curve_s basec exposure_s exposure_code prob side amount) i :=
    (full_routing_iff E.mind (bank i) projection (codes i)
      (fun j ↦ settledExposure E.mind exposure_s exposure_code (prob i j))
      (fun j ↦ projectedForecast E.mind projection (curve_s (side j) (amount j))-basec)
      (standalone i) (mass i) (base i) (h_standalone i)).mpr (h_routing i)
  have hs (i : Fin N) : (encodedScore E.mind projection curve_s basec exposure_s exposure_code prob side amount) i = ∑ j, weight de Je E.mind.activity.g (prob i j)*
      ((if side j then 1 else -1)*branch (gc (side j)*(dc (side j)-E.mind.activity.g*Dc (side j)))
        Pc (Dc (side j)) (amount j)) := by
    unfold encodedScore
    apply Finset.sum_congr rfl
    intro j _
    rw [he.1 (prob i j) (h_prob i j), (hc (side j) (amount j) (h_amount j)).1]
  refine ⟨hc,he,hr,hs,?_⟩
  apply moving_prospect_transfer B C R keep hH hcell hstart ex0 dT ev0 L bridge
    hex hdT hev hL hbridge hbx hbv h_enter h_errors h_support h_value
    h_activity_read h_value_read (encodedScore E.mind projection curve_s basec exposure_s exposure_code prob side amount) offset χ ?_ h_outside w hw hkw
    h_margin h_deadline h_pairs
  intro i hki t ht
  have hl := h_local i hki t ht
  rw [hr i] at hl
  simpa only [add_sub_cancel_left, mul_div_cancel_left₀ _ (h_mass i).ne'] using hl

end
end MindFormal.Prospect
