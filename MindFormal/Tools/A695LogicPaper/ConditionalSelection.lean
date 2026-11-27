import MindFormal.Tools.A695LogicPaper.ConditionalPrivacy
import MindFormal.Tools.A695LogicPaper.SelectedPayment

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram
noncomputable section
open Set MeasureTheory
open scoped BigOperators
local instance : MeasurableSpace (Option ℕ) := ⊤
local instance : MeasurableSingletonClass (Option ℕ) := ⟨fun _ ↦ trivial⟩
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- Native sampler marginals and conditional privacy suffice on an
arbitrary original probability space. The opponent may correlate its columns
internally; only independence from the residual private choice is used. -/
theorem conditional_selected_payment (info : MeasurableSpace Ω) (hinfo : info≤(mΩ))
    {m n Q : ℕ} (g : MindFormal.Security.Grid m Q) (hQ : 1≤Q)
    (X : Ω → Option ℕ) (opponent : Ω → Fin (n+1))
    (hmX : @Measurable Ω (Option ℕ) mΩ ⊤ X)
    (hopp : @Measurable Ω (Fin (n+1)) mΩ inferInstance opponent)
    (hX : ∀ ω x,X ω=some x → x<Q)
    (pay : Fin (m+1) → Fin (n+1) → ℝ) (L U reject threshold : ℝ)
    (hp : ∀ i b,L≤pay i b ∧ pay i b≤U) (hr : 0≤reject ∧ reject≤1)
    (hsec : ∀ b,threshold≤∑ i,MindFormal.Security.gridMixture g i*pay i b)
    (huniform : ∀ (B : Set Ω),MeasurableSet[info] B →
      μ.real (B ∩ {ω | X ω=none})=reject*μ.real B ∧
      ∀ k,k<Q → μ.real (B ∩ {ω | X ω=some k})=((1-reject)/(Q : ℝ))*μ.real B)
    (hprivate : ∀ k,k<Q → ∀ b,
      μ[({ω | X ω=some k} ∩ {ω | opponent ω=b}).indicator (fun _ ↦ (1 : ℝ))|info]=ᵐ[μ]
      (fun ω ↦ μ[({ω | X ω=some k}).indicator (fun _ ↦ (1 : ℝ))|info] ω*
        μ[({ω | opponent ω=b}).indicator (fun _ ↦ (1 : ℝ))|info] ω)) :
    (fun _ ↦ threshold-(U-L)*reject)≤ᵐ[μ] μ[sampledPayment g.val X opponent pay L|info] := by
  have hi := @sampledPayment_integrable Ω mΩ m n μ _ g.val X opponent hmX hopp pay L U hp
  apply @conditional_payment_of_integrals Ω mΩ μ _ info hinfo _ hi
  intro B hB
  apply @selected_payment_integral Ω mΩ m n Q μ _ g hQ X opponent hmX hopp hX
    pay L U reject threshold hp hr hsec B (hinfo _ hB) ?_ (huniform B hB).1
  intro b k hk
  have hs : @MeasurableSet Ω mΩ {ω | X ω=some k} :=
    (measurableSet_singleton (some k)).preimage hmX
  have ht : @MeasurableSet Ω mΩ {ω | opponent ω=b} :=
    (measurableSet_singleton b).preimage hopp
  have h := @conditional_private_atom Ω mΩ μ _ info hinfo
    {ω | X ω=some k} {ω | opponent ω=b} hs ht ((1-reject)/(Q : ℝ))
    (fun C hC ↦ (huniform C hC).2 k hk) (hprivate k hk b) B hB
  convert h using 1
  congr 1
  ext ω
  simp only [mem_inter_iff,mem_ofPred_eq]
  tauto

end
end MindFormal.A695LogicPaper.SecurityProgram
