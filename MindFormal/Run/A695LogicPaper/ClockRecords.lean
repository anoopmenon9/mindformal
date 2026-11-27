import MindFormal.Run.A695LogicPaper.ClockObserved
import MindFormal.Run.A695LogicPaper.ClockHistory

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.ClockTransport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

private def horizon {N : ℕ} {g f : ℝ → Fin N → ℝ} {H H' ρ : ℝ}
    (S : NativeSchedule g f H ρ) (h : H = H') : NativeSchedule g f H' ρ := h ▸ S

private theorem horizon_history {N : ℕ} {g f : ℝ → Fin N → ℝ} {H H' ρ : ℝ}
    (S : NativeSchedule g f H ρ) (h : H = H') :
    nativeActionHistory (horizon S h)=nativeActionHistory S := by cases h; rfl

private theorem schedule_history {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}
    (S : NativeSchedule g f H ρ) (γ : ℝ) (hγ : 0 < γ) :
    nativeActionHistory (schedule S γ hγ)=history γ (nativeActionHistory S) := by
  apply Subtype.ext
  funext k
  change (match (S.search k).event.map (fun p ↦ (p.1/γ,p.2)) with
    | none => emptyActionSlot (Fin N)
    | some p => (p.1,Sum.inl p.2))=_
  cases hk : (S.search k).event <;> simp [history,nativeActionHistory,hk,emptyActionSlot]

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- All actual slots of both carried native clocks have precisely their
times divided by the physical rate. Entering releases, ties and every
absence marker are retained. -/
theorem records (r : ObservedContinuation μ ℱ A N n V Λ J)
    (γ : ℝ≥0) (hγ : 0 < γ) (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool) :
    ((observed r γ hγ).records H ω a c).val=
      history γ (r.records (γ*H) ω a c).val := by
  have hγr : 0 < (γ:ℝ) := hγ
  let S := carriedPathSchedule (r.member a).reads (r.member a).pause
    (r.pause_positive a) (r.release a ω) (γ*H).property
    (processPath (r.continuous a) (γ*H) ω) c
  let S' := carriedPathSchedule ((observed r γ hγ).member a).reads
    ((observed r γ hγ).member a).pause ((observed r γ hγ).pause_positive a)
    ((observed r γ hγ).release a ω) H.property
    (processPath ((observed r γ hγ).continuous a) H ω) c
  have hH : ((γ*H:ℝ≥0):ℝ)/(γ:ℝ)=(H:ℝ) := by
    simp only [NNReal.coe_mul,mul_div_cancel_left₀ _ hγr.ne']
  let D := horizon (schedule S γ hγr) hH
  have hev : nativeActionHistory S'=nativeActionHistory D := by
    apply native_history_order_eq D S'
    · intro t ht i
      have hgt : (γ:ℝ)*t ∈ Icc 0 ((γ*H:ℝ≥0):ℝ) :=
        ⟨mul_nonneg γ.2 ht.1,mul_le_mul_of_nonneg_left ht.2 γ.2⟩
      have he (K : ℝ≥0) (z : C(HorizonTime (K:ℝ), MindState (Fin (N a)) (n a) (V a) (Λ a)))
          (v : ℝ) (hv : v ∈ Icc 0 (K:ℝ)) :
          (retractPath z).IccExtend K.property v=retractPath z ⟨v,hv⟩ :=
        Set.IccExtend_val K.property (retractPath z) ⟨v,hv⟩
      change 0 ≤ min ((_ : Fin (N a) → ℝ) i) ((γ:ℝ)*t-r.release a ω c) ↔
        0 ≤ min ((_ : Fin (N a) → ℝ) i) (t-((r.release a ω c/γ:ℝ≥0):ℝ))
      erw [he (γ*H) _ ((γ:ℝ)*t) hgt,he H _ t ht]
      have htt : Real.toNNReal ((γ:ℝ)*t)=γ*t.toNNReal := by
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ hgt.1,NNReal.coe_mul,Real.coe_toNNReal _ ht.1]
      change 0 ≤ min ((r.member a).reads.guards c
        (physicalRetract (r.path a (((γ:ℝ)*t).toNNReal) ω)) i) _ ↔
          0 ≤ min ((r.member a).reads.guards c
            (physicalRetract (r.path a (γ*t.toNNReal) ω)) i) _
      rw [htt]
      simp only [le_min_iff,sub_nonneg,NNReal.coe_div]
      rw [div_le_iff₀ hγr,mul_comm t (γ:ℝ)]
    · intro t ht i j
      have hgt : (γ:ℝ)*t ∈ Icc 0 ((γ*H:ℝ≥0):ℝ) :=
        ⟨mul_nonneg γ.2 ht.1,mul_le_mul_of_nonneg_left ht.2 γ.2⟩
      have he (K : ℝ≥0) (z : C(HorizonTime (K:ℝ), MindState (Fin (N a)) (n a) (V a) (Λ a)))
          (v : ℝ) (hv : v ∈ Icc 0 (K:ℝ)) :
          (retractPath z).IccExtend K.property v=retractPath z ⟨v,hv⟩ :=
        Set.IccExtend_val K.property (retractPath z) ⟨v,hv⟩
      change _ ≤ _ ↔ _ ≤ _
      erw [he (γ*H) _ ((γ:ℝ)*t) hgt,he H _ t ht]
      have htt : Real.toNNReal ((γ:ℝ)*t)=γ*t.toNNReal := by
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ hgt.1,NNReal.coe_mul,Real.coe_toNNReal _ ht.1]
      change (r.member a).reads.scores c (physicalRetract
        (r.path a (((γ:ℝ)*t).toNNReal) ω)) i ≤
          (r.member a).reads.scores c (physicalRetract
            (r.path a (((γ:ℝ)*t).toNNReal) ω)) j ↔ _
      rw [htt]
      rfl
  exact hev.trans ((horizon_history _ hH).trans (schedule_history S γ hγr))

end
end MindFormal.A695LogicPaper.ClockTransport
