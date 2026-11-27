import MindFormal.Chapters.Ch13.DescribedContinuation
import MindFormal.Chapters.Ch13.DescribedFuture
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.DescribedChoice
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A duration form of the original physical continuation theorem. -/
theorem phase_error (G : PhysicalGlobalData N n T Λ) (p H : ℝ≥0)
    (R : FrozenReference G.data H)
    (d0 b L Δ room : ℝ) (hd0 : 0 ≤ d0) (hb : 0 ≤ b)
    (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (hstart : ‖G.state p-R.start.val‖ ≤ d0)
    (m : ℝ → ℝ) (hm : IntervalIntegrable m volume 0 H)
    (hbudget : ∀ s : HorizonTime H, (∫ u in (0 : ℝ)..(s : ℝ),m u) ≤ Δ)
    (hnoise : ∀ u : HorizonTime H,
      (∀ v, v ≤ u → ‖G.state ((p : ℝ)+v)-R.path v‖ ≤ room) →
      ∀ v, v ≤ u → ‖G.driver ((p : ℝ)+v).toNNReal-G.driver p‖ ≤ b)
    (hlocal : ∀ t : HorizonTime H,
      ‖G.state ((p : ℝ)+t)-R.path t‖ ≤ room →
      ‖assembledDrift G.data (G.input ((p : ℝ)+t)) (G.pulse ((p : ℝ)+t))
        (G.state ((p : ℝ)+t))-
        frozenForcing G.data H.coe_nonneg R.input R.mode R.path t‖ ≤
        L*‖G.state ((p : ℝ)+t)-R.path t‖+m t)
    (hroom : 2*(d0+b+Δ)*Real.exp (2*L*H) < room) :
    ∀ t : HorizonTime H,
      ‖G.state ((p : ℝ)+t)-R.path t‖ ≤ 2*(d0+b+Δ)*Real.exp (2*L*H) ∧
      ‖G.state ((p : ℝ)+t)-R.path t‖ < room := by
  let c : HorizonTime (p+H : ℝ≥0) :=
    ⟨p,p.coe_nonneg,by simp only [NNReal.coe_add]; linarith [H.coe_nonneg]⟩
  let K : ℝ≥0 := ⟨(p+H : ℝ≥0)-(c : ℝ),sub_nonneg.mpr c.property.2⟩
  let Claim : ℝ≥0 → Prop := fun D ↦
    ∀ (R : FrozenReference G.data D) (d0 b L Δ room : ℝ),
      0 ≤ d0 → 0 ≤ b → 0 ≤ L → 0 ≤ Δ →
      ‖G.state p-R.start.val‖ ≤ d0 →
      ∀ m : ℝ → ℝ, IntervalIntegrable m volume 0 D →
      (∀ s : HorizonTime D, (∫ u in (0 : ℝ)..(s : ℝ),m u) ≤ Δ) →
      (∀ u : HorizonTime D,
        (∀ v, v ≤ u → ‖G.state ((p : ℝ)+v)-R.path v‖ ≤ room) →
        ∀ v, v ≤ u → ‖G.driver ((p : ℝ)+v).toNNReal-G.driver p‖ ≤ b) →
      (∀ t : HorizonTime D,
        ‖G.state ((p : ℝ)+t)-R.path t‖ ≤ room →
        ‖assembledDrift G.data (G.input ((p : ℝ)+t)) (G.pulse ((p : ℝ)+t))
          (G.state ((p : ℝ)+t))-
          frozenForcing G.data D.coe_nonneg R.input R.mode R.path t‖ ≤
          L*‖G.state ((p : ℝ)+t)-R.path t‖+m t) →
      2*(d0+b+Δ)*Real.exp (2*L*D) < room →
      ∀ t : HorizonTime D,
        ‖G.state ((p : ℝ)+t)-R.path t‖ ≤ 2*(d0+b+Δ)*Real.exp (2*L*D) ∧
        ‖G.state ((p : ℝ)+t)-R.path t‖ < room
  have hh : Claim K := by
    convert continuation_error G (p+H) c using 1
    simp only [K,c,Real.toNNReal_coe]
    rfl
  have hK : K=H := by
    apply Subtype.ext
    change (p : ℝ)+(H : ℝ)-(p : ℝ)=(H : ℝ)
    ring
  have hh' : Claim H := hK ▸ hh
  exact hh' R d0 b L Δ room hd0 hb hL hΔ hstart m hm hbudget hnoise hlocal hroom

/-- The three innovation sorts. D4 is retained in the drift and has its
admitted exact zero innovation; it is not charged an exponential price. -/
abbrev innovationIndex (N n : ℕ) (T : Type*) :=
  (Fin N × Fin N) ⊕ Fin N ⊕ (Fin N × Fin n × T)

def innovationRow : innovationIndex N n T → CoordinateIndex (Fin N) n T Λ
  | .inl ij => .inl ij
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr iv) => .inr (.inr (.inl iv))

/-- The finite scalar bounds control the complete vector, with D4's
innovation zero proved by the original admitted run. -/
theorem full_driver_bound (G : PhysicalGlobalData N n T Λ) (p t : ℝ≥0)
    {b : ℝ} (hb : 0 ≤ b)
    (hrows : ∀ i : innovationIndex N n T,
      |G.driver t (innovationRow i)-G.driver p (innovationRow i)| ≤ b) :
    ‖G.driver t-G.driver p‖ ≤ b := by
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro c
  rcases c with ij | (i | (iv | il))
  · exact hrows (.inl ij)
  · exact hrows (.inr (.inl i))
  · exact hrows (.inr (.inr iv))
  · change |mindTrace (G.driver t) il.1 il.2-mindTrace (G.driver p) il.1 il.2| ≤ b
    rw [G.driver_trace,G.driver_trace,sub_self,abs_zero]
    exact hb

end
end MindFormal.DescribedChoice
