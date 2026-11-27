import MindFormal.Chapters.Ch04.ActualEnvelopes
import MindFormal.Run.LocalTraceNoise
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
attribute [local instance] Classical.propDecidable
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

omit [Fintype T] in
/-- III's full coefficient in the entry's one-content, identity-presence,
identity-response class. Both relation writers are untouched. -/
theorem single_trace_value_drift [Subsingleton (Fin N)]
    (d : MindDriftData (Fin N) n T Λ) (i : Fin N) (l : Λ) (b : Fin n) (a : T)
    (hpres : ∀ r, 0 ≤ r → d.presence r=r l)
    (hderiv : ∀ r, 0 ≤ r → ∀ k, d.presenceDerivative r k=if k=l then 1 else 0)
    (hresponse : ∀ δ, d.response δ=δ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) (hdelivery : d.reward u b=0) :
    assembledDrift d u q s (.inr (.inr (.inl (i,b,a))))=
      d.η b*mindTrace s i l*(d.rate l*(mindActivity s i-mindTrace s i l)-mindTrace s i l/d.τ a)*
        mindValue s i b a := by
  have hrate : assembledPresenceRate d s i=d.rate l*(mindActivity s i-mindTrace s i l) := by
    unfold assembledPresenceRate
    rw [Finset.sum_eq_single l]
    · simp only [hderiv _ (hs.2 i),ite_true,one_mul]
    · intro k _ hk
      simp only [hderiv _ (hs.2 i),ite_eq_right hk,zero_mul]
    · simp
  have hsum : (∑ j, (assembledPresenceRate d s j-d.presence (mindTrace s j)/d.τ a)*mindValue s j b a)=
      (assembledPresenceRate d s i-d.presence (mindTrace s i)/d.τ a)*mindValue s i b a := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      exact (hj (Subsingleton.elim j i)).elim
    · simp
  simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,hresponse,assembledResidual,hdelivery,zero_add,
    hsum,hpres _ (hs.2 i),hrate]
  ring

/-- R2--R3 on any physical global path in that class. Its innovation is
the pathwise integration-by-parts read; the probabilistic theorem below
identifies and bounds this read using the actual weighted own row. -/
theorem PhysicalGlobalData.single_trace_discount [Subsingleton (Fin N)]
    (G : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ) (b : Fin n) (a : T)
    (hpres : ∀ r, 0 ≤ r → G.data.presence r=r l)
    (hderiv : ∀ r, 0 ≤ r → ∀ k, G.data.presenceDerivative r k=if k=l then 1 else 0)
    (hresponse : ∀ δ, G.data.response δ=δ)
    (hη : 0 < G.data.η b) (hτ : 0 < G.data.τ a) {t pp bN : ℝ} (ht : 0 ≤ t)
    (hdelivery : ∀ s ∈ Icc 0 t, G.data.reward (G.input s) b=0)
    (hcap : ∀ s ∈ Icc 0 t, mindTrace (G.state s) i l ≤ pp)
    (hnoise : ∀ s ∈ Icc 0 t,
      |valueInnovation (G.data.η b) (fun u ↦ mindTrace (G.state u) i l)
        (fun u ↦ G.data.rate l*(mindActivity (G.state u) i-mindTrace (G.state u) i l))
        (fun u ↦ G.driver u.toNNReal (.inr (.inr (.inl (i,b,a))))) s| ≤ bN) :
    |mindValue (G.state t) i b a| ≤
      Real.exp (G.data.η b*(pp^2-mindTrace (G.state 0) i l^2)/2)*|mindValue (G.state 0) i b a| *
        Real.exp (-(G.data.η b/G.data.τ a)*∫ s in (0 : ℝ)..t, mindTrace (G.state s) i l^2)+
      2*Real.exp (G.data.η b*pp^2/2)*bN := by
  apply value_discount_bound hη hτ ht
    (fun s ↦ mindTrace (G.state s) i l)
    (fun s ↦ G.data.rate l*(mindActivity (G.state s) i-mindTrace (G.state s) i l))
    (fun s ↦ mindValue (G.state s) i b a)
    (fun s ↦ G.driver s.toNNReal (.inr (.inr (.inl (i,b,a)))))
    (by unfold mindTrace; fun_prop) (by unfold mindActivity mindTrace; fun_prop)
    (fun s hs ↦ (physicalGlobal_trace_derivative G s hs.le i l).hasDerivAt (Ici_mem_nhds hs))
    (by unfold mindValue; fun_prop) (by fun_prop)
  · intro s hs
    have he := physicalGlobal_coordinate_equation G s hs.1 (.inr (.inr (.inl (i,b,a))))
    simp only [add_zero] at he
    change mindValue (G.state s) i b a= _ at he
    rw [he]
    congr 2
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs.1] at hu
    exact single_trace_value_drift G.data i l b a hpres hderiv hresponse _ _ _
      (G.realPath u).property (hdelivery u ⟨hu.1,hu.2.trans hs.2⟩)
  · exact fun s _ ↦ (G.realPath s).property.2 i l
  · exact hcap
  · exact hnoise

end
end MindFormal
