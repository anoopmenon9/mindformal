import MindFormal.Tools.A695LogicPaper.FinitePayment
import MindFormal.Tools.A695LogicPaper.SamplerSelectionLaw

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.SecurityProgram
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
local instance : MeasurableSpace (Option ℕ) := ⊤
local instance : MeasurableSingletonClass (Option ℕ) := ⟨fun _ ↦ trivial⟩
local instance (k : ℕ) : MeasurableSpace (Option (Fin (k+1))) := ⊤
local instance (k : ℕ) : MeasurableSingletonClass (Option (Fin (k+1))) := ⟨fun _ ↦ trivial⟩
variable {Ω : Type*} [MeasurableSpace Ω] {m n Q : ℕ}

def sampledOutcome (c : Fin (m+1) → ℕ) (X : Ω → Option ℕ)
    (opponent : Ω → Fin (n+1)) (ω : Ω) : Option (Fin (m+1)) × Fin (n+1) :=
  ((X ω).map (selectCount c),opponent ω)

omit [MeasurableSpace Ω] in
theorem sampledOutcome_some (c : Fin (m+1) → ℕ) (X : Ω → Option ℕ)
    (opponent : Ω → Fin (n+1)) (ω : Ω) (i : Fin (m+1)) (b : Fin (n+1)) :
    sampledOutcome c X opponent ω=(some i,b) ↔
      ω∈selectedSuccess c X i ∧ opponent ω=b := by
  cases he : X ω <;> simp [sampledOutcome,selectedSuccess,he]

theorem sampledOutcome_measurable (c : Fin (m+1) → ℕ) (X : Ω → Option ℕ)
    (opponent : Ω → Fin (n+1)) (hX : Measurable X) (ho : Measurable opponent) :
    Measurable (sampledOutcome c X opponent) :=
  ((measurable_of_countable (fun z : Option ℕ ↦ z.map (selectCount c))).comp hX).prodMk ho

def sampledPayment (c : Fin (m+1) → ℕ) (X : Ω → Option ℕ)
    (opponent : Ω → Fin (n+1)) (pay : Fin (m+1) → Fin (n+1) → ℝ) (L : ℝ) (ω : Ω) : ℝ :=
  (sampledOutcome c X opponent ω).1.elim L
    (fun i ↦ pay i (sampledOutcome c X opponent ω).2)

theorem sampledPayment_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (c : Fin (m+1) → ℕ) (X : Ω → Option ℕ) (opponent : Ω → Fin (n+1))
    (hX : Measurable X) (ho : Measurable opponent)
    (pay : Fin (m+1) → Fin (n+1) → ℝ) (L U : ℝ)
    (hp : ∀ i b,L≤pay i b ∧ pay i b≤U) :
    Integrable (sampledPayment c X opponent pay L) μ := by
  let score : Option (Fin (m+1)) × Fin (n+1) → ℝ := fun z ↦ z.1.elim L (fun i ↦ pay i z.2)
  have hm := (measurable_of_finite score).comp (sampledOutcome_measurable c X opponent hX ho)
  refine ⟨hm.aestronglyMeasurable,HasFiniteIntegral.of_bounded (C := |L|+|U|) ?_⟩
  apply Filter.Eventually.of_forall
  intro ω
  change ‖score (sampledOutcome c X opponent ω)‖≤_
  generalize sampledOutcome c X opponent ω=z
  rcases z with ⟨opt,b⟩
  cases opt with
  | none => simp [score,Real.norm_eq_abs]
  | some i =>
    simp only [score,Option.elim_some,Real.norm_eq_abs]
    rw [abs_le]
    have hL := neg_abs_le L
    have hU := le_abs_self U
    have hla := abs_nonneg L
    have hua := abs_nonneg U
    have hpi := hp i b
    constructor <;> linarith

/-- The residual draw/column independence is exactly the conditional
privacy premise. All sampler marginals are derived separately from the native
private innovations; this step only binds those marginals to the joint choice. -/
theorem selected_payment_integral (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : MindFormal.Security.Grid m Q) (hQ : 1≤Q)
    (X : Ω → Option ℕ) (opponent : Ω → Fin (n+1))
    (hmX : Measurable X) (hopp : Measurable opponent)
    (hX : ∀ ω x,X ω=some x → x<Q)
    (pay : Fin (m+1) → Fin (n+1) → ℝ) (L U reject threshold : ℝ)
    (hp : ∀ i b,L≤pay i b ∧ pay i b≤U) (hr : 0≤reject ∧ reject≤1)
    (hsec : ∀ b,threshold≤∑ i,MindFormal.Security.gridMixture g i*pay i b)
    {B : Set Ω} (hB : MeasurableSet B)
    (hjoint : ∀ b k,k<Q → μ.real ((B ∩ {ω | opponent ω=b}) ∩ {ω | X ω=some k})=
      ((1-reject)/(Q : ℝ))*μ.real (B ∩ {ω | opponent ω=b}))
    (hnone : μ.real (B ∩ {ω | X ω=none})=reject*μ.real B) :
    (threshold-(U-L)*reject)*μ.real B≤∫ ω in B,sampledPayment g.val X opponent pay L ω ∂μ := by
  have hout := sampledOutcome_measurable g.val X opponent hmX hopp
  have hm : ∀ z,MeasurableSet {ω | sampledOutcome g.val X opponent ω=z} :=
    fun z ↦ (measurableSet_singleton z).preimage hout
  have hi := sampledPayment_integrable μ g.val X opponent hmX hopp pay L U hp
  apply finite_private_payment μ (MindFormal.Security.gridMixture g)
    (MindFormal.Security.grid_probability g hQ) pay L U reject threshold hp hr hsec
    (sampledOutcome g.val X opponent) hm (sampledPayment g.val X opponent pay L) hi
    (fun _ ↦ rfl) hB
  · intro i b
    have hb : MeasurableSet {ω | opponent ω=b} := (measurableSet_singleton b).preimage hopp
    have h := selected_success_probability μ g.val g.property X hX
      (fun k ↦ (measurableSet_singleton (some k.val)).preimage hmX)
      (B ∩ {ω | opponent ω=b}) (hB.inter hb) ((1-reject)/(Q : ℝ))
      (fun k ↦ hjoint b k.val k.isLt) i
    have he : B ∩ {ω | sampledOutcome g.val X opponent ω=(some i,b)}=
        (B ∩ {ω | opponent ω=b}) ∩ selectedSuccess g.val X i := by
      ext ω
      simp only [mem_inter_iff,mem_ofPred_eq,sampledOutcome_some]
      tauto
    rw [he,h]
    simp only [MindFormal.Security.gridMixture,sampledOutcome]
    ring
  · simpa only [sampledOutcome,Option.map_eq_none_iff] using hnone

end
end MindFormal.A695LogicPaper.SecurityProgram
