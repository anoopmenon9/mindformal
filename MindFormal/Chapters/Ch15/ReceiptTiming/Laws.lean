import MindFormal.Run.ReceiptTiming.MatchedRead

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory Filter Topology
open scoped BigOperators NNReal

variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype T] [Fintype Λ]
variable {d : MindDriftData C n T Λ} {H : ℝ≥0}

/-- Full W2.2, including both inverse laws in F, finite variation and
identification on the same original aggregate innovation by left sums. -/
structure ActualTransport (A : IIIHistory d H) (kind : Fin n) (horizon : T)
    (F : FundamentalPair H (actualContentMatrix d A.state kind horizon)) : Prop where
  identity : contentValues A.state kind horizon H=matrixApply (F.U H)
    (contentValues A.state kind horizon 0+
      (fun i ↦ ∫ t in (0:ℝ)..H,
        matrixApply (F.V t) (actualContentForcing d A.input A.state kind t) i)+
      (fun i ↦ ∑ j,transportedInnovation (fun t ↦ F.V t i j)
        (fun t ↦ contentValues A.innovation kind horizon t j) H))
  variationU : ∀ i j,BoundedVariationOn (fun t ↦ F.U t i j) (Icc 0 (H:ℝ))
  variationV : ∀ i j,BoundedVariationOn (fun t ↦ F.V t i j) (Icc 0 (H:ℝ))
  original : ∀ i j,Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
    F.V (MathFin.QuadraticVariationL2.unifPart H n k) i j*
      (contentValues A.innovation kind horizon
          (MathFin.QuadraticVariationL2.unifPart H n (k+1)) j-
        contentValues A.innovation kind horizon
          (MathFin.QuadraticVariationL2.unifPart H n k) j)) atTop
    (𝓝 (transportedInnovation (fun t ↦ F.V t i j)
      (fun t ↦ contentValues A.innovation kind horizon t j) H))

/-- Universal actual-continuation law. The state and aggregate driver are
consumed, not constructed. No finite original-source restriction occurs. -/
structure ActualComparison (d : MindDriftData C n T Λ) (H : ℝ≥0) : Prop where
  comparison : ∀ A B : IIIHistory d H,
    ∀ ell : ValueIndex (C:=C) (T:=T) (n:=n) → ℝ,TwoHistoryIdentity A B ell
  transport : ∀ (_hd : PhysicalCoefficientRegularity d) (_hid : ∀ r,d.response r=r)
    (A : IIIHistory d H) (kind : Fin n) (horizon : T)
    (_hf : ∀ i,IntervalIntegrable
      (fun t ↦ actualContentForcing d A.input A.state kind t i) volume 0 H),
    ∃ F : FundamentalPair H (actualContentMatrix d A.state kind horizon),
      ActualTransport A kind horizon F ∧ ∀ ell,ReadRepresentation A kind horizon F ell
  adapted : ∀ (Ω : Type*) [MeasurableSpace Ω]
    (_hd : PhysicalCoefficientRegularity d) (ℱ : ℝ → MeasurableSpace Ω) (_hℱ : Monotone ℱ)
    (s : Ω → ℝ → MindState C n T Λ) (_hc : ∀ ω,Continuous (s ω))
    (_ha : ∀ t,0 ≤ t → @Measurable Ω _ (ℱ t) inferInstance (fun ω ↦ s ω t))
    (_hphys : ∀ ω t,PhysicalMindState (s ω t)) (kind : Fin n) (horizon : T)
    (F : ∀ ω,FundamentalPair H (actualContentMatrix d (s ω) kind horizon)),
    ∀ t ∈ Icc 0 (H:ℝ),
      @Measurable Ω (C → C → ℝ) (ℱ t) inferInstance (fun ω ↦ (F ω).U t) ∧
      @Measurable Ω (C → C → ℝ) (ℱ t) inferInstance (fun ω ↦ (F ω).V t)

theorem actual_comparison (d : MindDriftData C n T Λ) (H : ℝ≥0) :
    ActualComparison d H := by
  refine ⟨fun A B ell ↦ A.compare B ell,?_,?_⟩
  · intro hd hid A kind horizon hf
    obtain ⟨F,he,hv,ho⟩ := actual_content_transport d hd hid A.input A.focus
      A.state A.innovation A.continuous_state A.continuous_innovation A.physical
      H kind horizon hf (fun t ht i ↦ A.equation t ht (i,kind,horizon))
    refine ⟨F,⟨he,?_,hv,ho⟩,fun ell ↦ A.read_representation hd hid kind horizon hf F ell⟩
    intro i j
    simpa only [uIcc_of_le H.coe_nonneg] using F.finiteVariation.1 i j
  · intro Ω inst hd ℱ hℱ s hc ha hphys kind horizon F
    exact actual_fundamental_adapted d hd ℱ hℱ s hc ha hphys kind horizon F

/-- The exact scalar timing law, its strict size, countertransfer, complete
two-arm error payment and the divided/undivided one-content operators. -/
structure TimingLaw (H : ℝ≥0) : Prop where
  criterion : ∀ w : ℝ → ℝ,AbsolutelyContinuousOnInterval w 0 H →
    (AllTimingTransfers H w ↔ MonotoneOn w (Icc 0 (H:ℝ)))
  size : ∀ w Δ : ℝ → ℝ,AbsolutelyContinuousOnInterval w 0 H →
    IntervalIntegrable Δ volume 0 H → cumulative Δ H=0 →
    (∫ t in (0:ℝ)..H,w t*Δ t)=-∫ t in (0:ℝ)..H,deriv w t*cumulative Δ t
  strict : ∀ w Δ : ℝ → ℝ,AbsolutelyContinuousOnInterval w 0 H →
    IntervalIntegrable Δ volume 0 H → cumulative Δ H=0 →
    (∀ᵐ t,t ∈ Icc 0 (H:ℝ) → 0 ≤ deriv w t) →
    (∀ t ∈ Icc 0 (H:ℝ),cumulative Δ t ≤ 0) →
    0 < (volume.restrict (Ioc 0 (H:ℝ)))
      (Function.support (fun t ↦ -(deriv w t*cumulative Δ t))) →
    0 < ∫ t in (0:ℝ)..H,w t*Δ t
  counter : ∀ w : ℝ → ℝ,AbsolutelyContinuousOnInterval w 0 H →
    ¬MonotoneOn w (Icc 0 (H:ℝ)) →
    ∃ p q δ : ℝ,0 ≤ p ∧ 0 < δ ∧ p+δ ≤ q ∧ q+δ ≤ H ∧
      (∫ t in (0:ℝ)..H,w t*(packet q (q+δ) t-packet p (p+δ) t)) < 0 ∧
      cumulative (fun t ↦ packet q (q+δ) t-packet p (p+δ) t) H=0 ∧
      (∀ t ∈ Icc 0 (H:ℝ),
        cumulative (fun s ↦ packet q (q+δ) s-packet p (p+δ) s) t ≤ 0) ∧
      ∀ t,0 < 2+packet p (p+δ) t ∧ 0 < 2+packet q (q+δ) t ∧
        (2+packet q (q+δ) t)-(2+packet p (p+δ) t)=
          packet q (q+δ) t-packet p (p+δ) t
  remainder : ∀ Fearly Flate Rearly Rlate eearly elate : ℝ,
    |Fearly-Rearly| ≤ eearly → |Flate-Rlate| ≤ elate →
    |(Flate-Fearly)-(Rlate-Rearly)| ≤ eearly+elate ∧
      (eearly+elate < Rlate-Rearly → Fearly < Flate) ∧
      (Rlate-Rearly < -(eearly+elate) → Flate < Fearly)
  scalarOperator : ∀ (η τ t : ℝ) (C C' : ℝ → ℝ),
    Continuous C → Continuous C' → (∀ s,HasDerivAt C (C' s) s) →
    η*C t*Real.exp (∫ s in t..H,η*C s*(C' s-C s/τ))=scalarWeight η τ H C t
  undivided : ∀ (η τ t c' : ℝ) (C : ℝ → ℝ),Continuous C → HasDerivAt C c' t →
    HasDerivAt (scalarWeight η τ H C)
      (η*Real.exp (η/2*(C H^2-C t^2)-η/τ*(∫ s in t..H,C s^2))*
        (c'-η*C t^2*c'+η/τ*C t^3)) t
  divided : ∀ (η τ t c' : ℝ) (C : ℝ → ℝ),0 < η → 0 < C t →
    Continuous C → HasDerivAt C c' t →
    deriv (scalarWeight η τ H C) t/scalarWeight η τ H C t=
      c'/C t-η*C t*c'+η/τ*C t^2

theorem timing_law (H : ℝ≥0) : TimingLaw H := by
  refine ⟨fun w hw ↦ timing_iff H.coe_nonneg w hw,
    fun w Δ hw hΔ ht ↦ timing_parts w Δ hw hΔ ht,
    fun w Δ hw hΔ ht hd hJ ho ↦ timing_strict H.coe_nonneg w Δ hw hΔ ht hd hJ ho,
    ?_,?_,?_,?_,?_⟩
  · intro w hw hn
    obtain ⟨p,q,δ,hp,hδ,hpq,hqH,hn⟩ := exists_countertransfer w
      (by simpa only [uIcc_of_le H.coe_nonneg] using hw.continuousOn) hn
    have hpq' : p ≤ q := by linarith
    exact ⟨p,q,δ,hp,hδ,hpq,hqH,hn,packet_transfer_total hp hδ.le hpq' hqH,
      fun t ht ↦ packet_transfer_cumulative hp hpq' ht.1,packet_positive_baseline p q δ⟩
  · intro Fe Fl Re Rl ee el he hl
    exact ⟨two_arm_error he hl,native_positive he hl,native_negative he hl⟩
  · intro η τ t C C' hc hc' hd
    exact scalarWeight_eq_transport η τ H t C C' hc hc' hd
  · intro η τ t c' C hc hd
    exact scalarWeight_derivative η τ H C t c' hc hd
  · intro η τ t c' C hη hC hc hd
    exact scalarWeight_log_derivative η τ H C t c' hη hC hc hd

/-- The scalar timing representation is derived from actual III paths and
the separate signed full-content kernels, under the stated matching only. -/
def MatchedReadLaw (d : MindDriftData C n T Λ) (H : ℝ≥0) : Prop :=
  ∀ (A B : IIIHistory d H) (_hd : PhysicalCoefficientRegularity d)
    (_hid : ∀ r,d.response r=r)
    (_hfA : ∀ kind i,IntervalIntegrable
      (fun t ↦ actualContentForcing d A.input A.state kind t i) volume 0 H)
    (_hfB : ∀ kind i,IntervalIntegrable
      (fun t ↦ actualContentForcing d B.input B.state kind t i) volume 0 H)
    (FA : ReadMatrices A) (FB : ReadMatrices B)
    (ell : ReadSlot (n:=n) (T:=T) → C → ℝ) (reward : ReadSlot (n:=n) (T:=T))
    (w : ℝ → ℝ) (_hw : AbsolutelyContinuousOnInterval w 0 H)
    (_hKA : IntervalIntegrable (fun t ↦ d.reward (A.input t) reward.1) volume 0 H)
    (_hKB : IntervalIntegrable (fun t ↦ d.reward (B.input t) reward.1) volume 0 H)
    (_hm : MatchedReads A B FA FB ell reward w),
    let Δ := fun t ↦ d.reward (B.input t) reward.1-d.reward (A.input t) reward.1
    B.fullRead ell-A.fullRead ell=(∫ t in (0:ℝ)..H,w t*Δ t) ∧
      (cumulative Δ H=0 → B.fullRead ell-A.fullRead ell=
        -∫ t in (0:ℝ)..H,deriv w t*cumulative Δ t)

theorem matched_read_law (d : MindDriftData C n T Λ) (H : ℝ≥0) :
    MatchedReadLaw d H := by
  intro A B hd hid hfA hfB FA FB ell reward w hw hKA hKB hm
  have he := matched_read_difference A B hd hid hfA hfB FA FB ell reward w hw hKA hKB hm
  refine ⟨he,?_⟩
  intro ht
  rw [he]
  exact timing_parts w _ hw (hKB.sub hKA) ht

end
end MindFormal.ReceiptTiming
