import MindFormal.Example.ReceiptTiming.StoppedCoefficients
import MindFormal.Tools.ReceiptTiming.TubeAE
import MindFormal.Run.PhysicalGlobalEquations

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem factoredArguments_bound {R ε : ℝ} (K : Fin 2 → ℝ)
    (u q : Content → ℝ) (s : MindState Content 2 Unit Unit)
    (hε : |ε| ≤ R) (hK : ‖K‖ ≤ R) (hu : ‖u‖ ≤ R)
    (hq : ‖q‖ ≤ R) (hs : ‖s‖ ≤ R) : ‖(ε,K,u,q,s)‖ ≤ R := by
  simp only [Prod.norm_def,Real.norm_eq_abs]
  exact max_le hε (max_le hK (max_le hu (max_le hq hs)))

/-- The stopped-set constant is fixed from the reference and bounded
delivered quantities before epsilon. The conclusion applies to the complete
native response and its own focus history, with no successful tube premise. -/
theorem native_tube_constant {H δ M : ℝ} (hH : 0 ≤ H) (hδ : 0 < δ)
    (hM : 0 ≤ M) (y : C(HorizonTime H,MindState Content 2 Unit Unit))
    (K₀ : ℝ → Fin 2 → ℝ) (u₀ : ℝ → Content → ℝ)
    (hK₀ : ∀ t ∈ Icc 0 H,‖K₀ t‖ ≤ M)
    (hu₀ : ∀ t ∈ Icc 0 H,‖u₀ t‖ ≤ M) :
    ∃ L : ℝ≥0,∀ (ε γ b : ℝ),0 < ε → ε ≤ 1 → 0 ≤ γ → 0 ≤ b →
      ∀ (D : PhysicalCouplingData H 4 2 Unit Unit),D.data=(mind ε).drift →
      ∀ (K : ℝ → Fin 2 → ℝ) (u : ℝ → Content → ℝ),
      (∀ t ∈ Icc 0 H,‖K t‖ ≤ M) → (∀ t ∈ Icc 0 H,‖u t‖ ≤ M) →
      (∀ t ∈ Icc 0 H,D.world.input (D.coupledHistory false).val t=
        factoredInput ε (K t) (u t)) →
      (∀ᵐ t : ℝ,∀ _ht : t ∈ Icc 0 H,
        ‖K t-K₀ t‖+‖u t-u₀ t‖ ≤ γ+2*ε^2) →
      ∀ (r₀ : MindState Content 2 Unit Unit)
      (hg : IntervalIntegrable
        (fun t ↦ factoredDrift (0,K₀ t,u₀ t,0,y.IccExtend hH t)) volume 0 H),
      reflectedForcing hH mindFloor _ hg r₀ 0=y →
      ‖D.response D.coupledHistory ⟨0,le_rfl,hH⟩-y ⟨0,le_rfl,hH⟩‖ < δ →
      ‖D.driver‖ ≤ b →
      2*(‖D.start.val-r₀‖+H*(L*(ε+γ+2*ε^2))+b)*Real.exp (2*L*H) < δ →
      ∀ t,‖D.response D.coupledHistory t-y t‖ < δ := by
  let R := 1+M+‖y‖+δ
  obtain ⟨L,hL⟩ := stopped_coefficient_estimate R
  refine ⟨L,fun ε γ b hε hε1 hγ hb D hdata K u hK hu hinput hpert r₀ hg hy
    hstart hdriver hbudget ↦ ?_⟩
  let x := D.response D.coupledHistory
  let q := historyPulse (D.pause true) (D.coupledHistory true).val
  let f := fun t ↦ assembledDrift D.data
    (D.world.input (D.coupledHistory false).val t) (q t) (x.IccExtend hH t)
  let g := fun t ↦ factoredDrift (0,K₀ t,u₀ t,0,y.IccExtend hH t)
  have hf : IntervalIntegrable f volume 0 H :=
    (physical_response_spec D D.coupledHistory).2.2.choose
  have hx : reflectedForcing hH mindFloor f hf D.start.val D.driver=x :=
    (physical_response_spec D D.coupledHistory).2.2.choose_spec
  apply closed_joint_tube_ae hH mindFloor f g hf hg D.start.val r₀ D.driver 0 x y
    L.coe_nonneg (by positivity : 0 ≤ (L:ℝ)*(ε+γ+2*ε^2)) ?_ hx hy hstart ?_
  · filter_upwards [hpert] with s hs ht hxy
    let t : HorizonTime H := ⟨s,ht⟩
    have hxe : x.IccExtend hH s=x t := Set.IccExtend_val hH x t
    have hye : y.IccExtend hH s=y t := Set.IccExtend_val hH y t
    have hphys : PhysicalMindState (x t) := (physical_response_spec D D.coupledHistory).2.1 t
    have hq : ‖q s‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
      intro i
      have hbin := historyPulse_binary (D.pause true) (D.coupledHistory true).val s i
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hbin
      rcases hbin with h | h <;> simp [q,h]
    have hxb : ‖x t‖ ≤ δ+‖y‖ := by
      calc
        ‖x t‖ ≤ ‖x t-y t‖+‖y t‖ := by
          simpa only [sub_add_cancel] using norm_add_le (x t-y t) (y t)
        _ ≤ δ+‖y‖ := add_le_add hxy (y.norm_coe_le_norm t)
    have hz : ‖(ε,K s,u s,q s,x t)‖ ≤ R := by
      apply factoredArguments_bound
      · rw [abs_of_pos hε]; dsimp [R]; linarith [norm_nonneg y]
      · exact (hK s ht).trans (by dsimp [R]; linarith [norm_nonneg y])
      · exact (hu s ht).trans (by dsimp [R]; linarith [norm_nonneg y])
      · exact hq.trans (by dsimp [R]; linarith [norm_nonneg y])
      · exact hxb.trans (by dsimp [R]; linarith)
    have hz₀ : ‖((0:ℝ),K₀ s,u₀ s,q s,y t)‖ ≤ R := by
      apply factoredArguments_bound
      · dsimp [R]; simp only [abs_zero]; positivity
      · exact (hK₀ s ht).trans (by dsimp [R]; linarith [norm_nonneg y])
      · exact (hu₀ s ht).trans (by dsimp [R]; linarith [norm_nonneg y])
      · exact hq.trans (by dsimp [R]; linarith [norm_nonneg y])
      · exact (y.norm_coe_le_norm t).trans (by dsimp [R]; linarith)
    change ‖f s-g s‖ ≤ _
    dsimp only [f,g]
    rw [hxe,hye,hdata,hinput s ht,factored_actual hε _ _ _ _ hphys]
    apply (hL ε (K s) (K₀ s) (u s) (u₀ s) (q s) (x t) (y t) hz hz₀).trans
    rw [abs_of_pos hε]
    have hh := mul_le_mul_of_nonneg_left (hs ht) L.coe_nonneg
    nlinarith
  · simp only [sub_zero]
    calc
      _ ≤ 2*(‖D.start.val-r₀‖+H*(L*(ε+γ+2*ε^2))+b)*Real.exp (2*L*H) := by
        gcongr
      _ < δ := hbudget

end
end MindFormal.ReceiptTiming
