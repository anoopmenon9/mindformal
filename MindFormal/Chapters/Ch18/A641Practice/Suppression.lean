import MindFormal.Run.A641Practice.MaintenanceDose
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Receiver suppression reduces the actual exposure loss at matched
positive gain. In common experience this raises the retained initial
component. Sender suppression at the same actual loss lowers the signed
practice center when its complete receiver factor is nonnegative. These
opposite finite directions retain both full writers and the original
contrast-noise allowances; a strict center gap pays both noise bills.
The matched comparisons are the stated conditional routes of CA9. -/
@[clause "24.17" 33]
theorem result_24_17_33_L646 (receiverLow receiverHigh senderLow senderHigh :
    PhysicalGlobalData N n T Λ) (i j k : Fin N) {t bR bS : ℝ} (ht : 0≤t)
    (hβ : receiverLow.data.β=receiverHigh.data.β) (hβ0 : 0≤receiverHigh.data.β)
    (hgain : ∀ s∈Icc 0 t,actualGain receiverLow s=actualGain receiverHigh s)
    (hgain0 : ∀ s∈Icc 0 t,0≤actualGain receiverHigh s)
    (hreceiver : ∀ s∈Icc 0 t,receiverLow.x s i≤receiverHigh.x s i)
    (hstartR : contrast receiverLow i j k 0=contrast receiverHigh i j k 0)
    (hpositive : 0≤contrast receiverHigh i j k 0)
    (hcommonL : ∀ s∈Icc 0 t,actualPresence receiverLow j s=actualPresence receiverLow k s)
    (hcommonH : ∀ s∈Icc 0 t,actualPresence receiverHigh j s=actualPresence receiverHigh k s)
    (hstartS : contrast senderLow i j k 0=contrast senderHigh i j k 0)
    (hloss : contrastLoss senderLow i=contrastLoss senderHigh i)
    (hsgain : ∀ s∈Icc 0 t,actualGain senderLow s=actualGain senderHigh s)
    (hsreceiver : ∀ s∈Icc 0 t,
      (1-senderLow.data.β)*actualError senderLow i s+senderLow.data.β*senderLow.x s i=
        (1-senderHigh.data.β)*actualError senderHigh i s+senderHigh.data.β*senderHigh.x s i)
    (hspositive : ∀ s∈Icc 0 t,0≤actualGain senderHigh s*
      ((1-senderHigh.data.β)*actualError senderHigh i s+senderHigh.data.β*senderHigh.x s i))
    (hsender : ∀ s∈Icc 0 t,actualPresence senderLow j s-actualPresence senderLow k s≤
      actualPresence senderHigh j s-actualPresence senderHigh k s)
    (hloss0 : ∀ G∈({receiverLow,receiverHigh,senderLow,senderHigh}:Set _),
      ∀ s∈Icc 0 t,0≤contrastLoss G i s)
    (hnoiseR : ∀ G∈({receiverLow,receiverHigh}:Set _),∀ s∈Icc 0 t,|contrastNoise G i j k s|≤bR)
    (hnoiseS : ∀ G∈({senderLow,senderHigh}:Set _),∀ s∈Icc 0 t,|contrastNoise G i j k s|≤bS) :
    contrastCenter receiverHigh i j k t≤contrastCenter receiverLow i j k t ∧
    contrastCenter senderLow i j k t≤contrastCenter senderHigh i j k t ∧
    (4*bR < contrastCenter receiverLow i j k t-contrastCenter receiverHigh i j k t →
      contrast receiverHigh i j k t<contrast receiverLow i j k t) ∧
    (4*bS < contrastCenter senderHigh i j k t-contrastCenter senderLow i j k t →
      contrast senderLow i j k t<contrast senderHigh i j k t) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [common_contrast_center receiverHigh i j k ht hcommonH,
      common_contrast_center receiverLow i j k ht hcommonL,hstartR]
    exact mul_le_mul_of_nonneg_right
      (receiver_dose_order receiverLow receiverHigh i ht hβ hβ0 hgain hgain0 hreceiver) hpositive
  · exact sender_center_order senderLow senderHigh i j k ht hstartS hloss
      (fun s hs ↦ sender_forcing_order senderLow senderHigh i j k s
        (hsgain s hs) (hsreceiver s hs) (hspositive s hs) (hsender s hs))
  · intro hgap
    have hl := abs_le.mp (contrast_noise_test receiverLow i j k ht
      (hloss0 receiverLow (by simp)) (hnoiseR receiverLow (by simp)))
    have hh := abs_le.mp (contrast_noise_test receiverHigh i j k ht
      (hloss0 receiverHigh (by simp)) (hnoiseR receiverHigh (by simp)))
    linarith
  · intro hgap
    have hl := abs_le.mp (contrast_noise_test senderLow i j k ht
      (hloss0 senderLow (by simp)) (hnoiseS senderLow (by simp)))
    have hh := abs_le.mp (contrast_noise_test senderHigh i j k ht
      (hloss0 senderHigh (by simp)) (hnoiseS senderHigh (by simp)))
    linarith

end
end MindFormal.A641Practice
