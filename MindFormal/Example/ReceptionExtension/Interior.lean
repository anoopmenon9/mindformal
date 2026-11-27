import MindFormal.Example.ReceptionExtension.Bounds
import MindFormal.Tools.ForcedCorridor

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

/-- On a strictly interior prefix the actual regulator vanishes. This
uses the existing reflected response and its minimality, not a replacement
unreflected run. -/
theorem interior_free {H : ℝ} (D : PhysicalCouplingData H 2 2 Unit Unit)
    (hist : ClockHistories 2) (T : HorizonTime H)
    (positive : ∀ t, t≤T → ∀ i, 0 < mindActivity (D.response hist t) i) :
    ∀ t, t≤T → D.response hist t=D.freePath hist t := by
  intro t ht
  have hz (i) : D.regulator hist t i=0 := by
    have hp := physical_regulator_properties D hist i
    exact (hp.2.2.2 ⟨0,le_rfl,D.horizon_nonneg⟩ t t.property.1
      (fun s hs ↦ positive s (hs.2.trans ht) i)).symm.trans hp.1
  rw [←physical_response_reflected]
  funext c
  rcases c with ij | (i | (iba | il))
  · rfl
  · change D.freePath hist t (.inr (.inl i))+D.regulator hist t i=
      D.freePath hist t (.inr (.inl i))
    rw [hz,add_zero]
  · rfl
  · rfl

/-- The sharp ordinary Grönwall estimate on an interior prefix. Its
factor is one, as required by RV1.8; no reflected-map factor two is inserted. -/
theorem ordinary_prefix {H e L : ℝ} (hH : 0≤H) (he : 0≤e) (hL : 0≤L)
    (f g : ℝ → Coord → ℝ) (hf : IntervalIntegrable f volume 0 H)
    (hg : IntervalIntegrable g volume 0 H) (a : Coord → ℝ)
    (w x y : C(HorizonTime H, Coord → ℝ)) (T : HorizonTime H)
    (hx : ∀ t, t≤T → x t=forcingInput hH f hf a w t)
    (hy : ∀ t, y t=forcingInput hH g hg a 0 t)
    (hw : ∀ t, t≤T → ‖w t‖≤e)
    (hl : ∀ t, t≤T → ‖f t-g t‖≤L*‖x t-y t‖) :
    ∀ t, t≤T → ‖x t-y t‖≤e*Real.exp (L*(t:ℝ)) := by
  let d := fun s : ℝ ↦ ‖(x-y).IccExtend hH s‖
  have hd : Continuous d := (x-y).IccExtend hH |>.continuous.norm
  have hdval (t : HorizonTime H) : d t=‖x t-y t‖ := by
    dsimp [d]
    rw [Set.IccExtend_val]
    rfl
  have bound (t : HorizonTime H) (ht : t≤T) :
      d t≤e+L*(∫ s in (0:ℝ)..(t:ℝ),d s) := by
    have hf' := forcingInput_corridor (d0 := 0) (dw := e) (Δ := 0) hH f g hf hg a a w 0 hL
      (show ‖a-a‖≤(0:ℝ) by simp) t
      (fun s hs ↦ by simpa using hw s (hs.trans ht)) (fun _ ↦ 0)
      (continuous_const.intervalIntegrable _ _) (fun s ↦ by simp) d hd
      (fun _ _ ↦ norm_nonneg _) (by
        intro s hs
        simpa only [hdval,add_zero] using hl s (hs.trans ht)) t le_rfl
    rw [←hx t ht,←hy t] at hf'
    simpa only [hdval,zero_add,add_zero] using hf'
  have hgr := pathwise_integral_gronwall (H := (T:ℝ)) he hL d hd
    (fun _ _ ↦ norm_nonneg _) (fun t ht ↦
      bound ⟨t,ht.1,ht.2.trans T.property.2⟩ ht.2)
  intro t ht
  simpa only [hdval] using hgr t ⟨t.property.1,ht⟩

end
end MindFormal.ReceptionExtension
