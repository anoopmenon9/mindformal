import MindFormal.Chapters.Ch08.A695LearningValue.BankContrast
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- P: H7a-b on the complete endogenous native continuation. H: the
identity response on this element, zero III innovation on the reference,
positive rate/horizon, the printed nonzero limiting pattern and its three
L1 errors. C: exact H7a bound, all coefficient/forcing/transient integrability,
the calibrated vector limit and selection iff, the full continuing-learning
rate (including resonant forcing), and every retained perpendicular contrast.
Presences, their D4 derivatives, deliveries and the bank are projections of
the constructed native path, never supplied schedules or success premises.
These are reference limits; no infinite-time noisy transfer is asserted. -/
@[clause "13.14" 11]
theorem result_13_14_11_L698 (G : PhysicalGlobalData N n T Λ) (b : Fin n) (a : T)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt G.data.presence
      (presenceDifferential G.data r) {r | 0 ≤ r} r)
    (hresponse : ∀ z, G.data.response z b = z b)
    (hzero : ∀ t i, G.driver t (.inr (.inr (.inl (i, b, a)))) = 0)
    (he : 0 < G.data.η b) (ht : 0 < G.data.τ a)
    (F : EuclideanSpace ℝ (Fin N)) (hF : F ≠ 0) (Kinf : ℝ)
    (hlim : Tendsto (nativePresence G) atTop (𝓝 F))
    (hCF : IntegrableOn (fun t ↦ ‖nativePresence G t - F‖) (Ici 0))
    (hDi : IntegrableOn (fun t ↦ ‖nativePresenceRate G t‖) (Ici 0))
    (hKi : IntegrableOn (fun t ↦ |nativeDelivery G b t - Kinf|) (Ici 0)) :
    (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (nativePresence G)
      (nativePresenceRate G t) (Ici 0) t) ∧
    BankSettlement (G.data.η b) (G.data.τ a) Kinf
      (nativeBank G b a) (nativePresence G) (nativePresenceRate G) F (nativeDelivery G b) ∧
    ExponentialBankRate (G.data.η b) (G.data.τ a) Kinf
      (nativeBank G b a) (nativePresence G) (nativePresenceRate G) F (nativeDelivery G b) ∧
    BankContrastSelection (G.data.η b) (G.data.τ a) Kinf
      (nativeBank G b a) (nativePresence G) (nativePresenceRate G) F (nativeDelivery G b) := by
  have hCD := native_presence_continuous G
  have hv : ∀ H : ℝ, 0 ≤ H → AbsolutelyContinuousOnInterval (nativeBank G b a) 0 H :=
    fun _ hH ↦ native_bank_ac G b a hzero hH
  have hd := native_bank_derivative G b a hzero hresponse
  have S := bank_settlement_from_source he ht (nativeBank G b a) (nativePresence G)
    (nativePresenceRate G) F hF (nativeDelivery G b) (native_bank_continuous G b a)
    hCD.1 hCD.2 (native_delivery_measurable G b) hlim hCF hDi hKi hv hd
  refine ⟨fun t ht0 ↦ native_presence_derivative G hc t ht0, S, ?_,
    bank_contrast_selection he _ _ _ F _ S hv hd⟩
  exact fun _ _ hc0 hbudget ↦ selected_bank_exponential_rate _ _ _ F _ S hc0 hbudget

end
end MindFormal.A695LearningValue
