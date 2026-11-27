import MindFormal.Chapters.Ch06.ResponsiveConsequences.PulseCharge
import MindFormal.Chapters.Ch06.ResponsiveConsequences.PrefixAlgebra
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal ENNReal BigOperators

/-- SR13's focus charge uses completed selections only. The reference
history is the corresponding withheld-future prefix, including empty slots
after its cutoff. No assertion about a future winner is assumed. -/
theorem prefix_mode_charge {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (τ : Bool → ℕ → ℝ)
    (w : Bool → ℕ → Fin N) (Q : ClockHistories N)
    (labels : ∀ c k, k < P.count c → ((P.history c).val.val k).2=Sum.inl (w c k))
    (reference : ∀ c k, k < P.count c → (Q c).val.val k=(τ c k,Sum.inl (w c k)))
    (tail : ∀ c k, P.count c ≤ k → ((Q c).val.val k).2=Sum.inr ())
    (I : Set ℝ) :
    (∫⁻ t in I, ENNReal.ofReal
      ‖historyPulse (F.pause true) (P.history true).val t-
        historyPulse (F.pause true) (Q true).val t‖) ≤
      ENNReal.ofReal (2*prefixTimeError P τ) := by
  have htail (k : ℕ) (hk : P.count true ≤ k) :
      ((P.history true).val.val k).2=Sum.inr () := by
    rw [P.records_eq true]
    simp [nativePrefixHistory,historyTake,not_lt.mpr hk,emptyActionSlot]
  have h := history_pulse_integral_charge (P.history true).val (Q true).val
    (P.count true) (F.pause true)
    (fun k hk ↦ (labels true k hk).trans (by rw [reference true k hk]))
    (fun k hk ↦ ⟨htail k hk,tail true k hk⟩) I
  have sumle : (∑ k ∈ Finset.range (P.count true),
      |((P.history true).val.val k).1-τ true k|) ≤ prefixTimeError P τ := by
    exact Finset.single_le_sum (f := fun c : Bool ↦
      ∑ k ∈ Finset.range (P.count c), |((P.history c).val.val k).1-τ c k|) (fun c _ ↦
      Finset.sum_nonneg fun k _ ↦ abs_nonneg _) (Finset.mem_univ true)
  have heq : (∑ k ∈ Finset.range (P.count true),
      |((P.history true).val.val k).1-((Q true).val.val k).1|)=
      ∑ k ∈ Finset.range (P.count true), |((P.history true).val.val k).1-τ true k| := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [reference true k (Finset.mem_range.mp hk)]
  rw [heq] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- The source's causal returned-input law and the proved two-endpoint
focus charge imply an integrable full-forcing bill. This derives the
`Lu*dstream + (2*Fmode+Lu*Lret)*timeError` budget; it does not supply a
state error, event-time estimate or completed-run discrepancy. -/
theorem prefix_forcing_budget {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (H : ℝ≥0) (D : PhysicalCouplingData (H : ℝ) N n T Λ)
    (P : CoupledPrefix D.flow) (τ : Bool → ℕ → ℝ) (w : Bool → ℕ → Fin N)
    (Q : ClockHistories N) (R : LearningReference D.data H)
    (Lu Fmode dstream Lret : ℝ) (hLu : 0 ≤ Lu) (hmode : 0 ≤ Fmode)
    (hstream : 0 ≤ dstream) (hret : 0 ≤ Lret)
    (labels : ∀ c k, k < P.count c → ((P.history c).val.val k).2=Sum.inl (w c k))
    (reference : ∀ c k, k < P.count c → (Q c).val.val k=(τ c k,Sum.inl (w c k)))
    (tail : ∀ c k, P.count c ≤ k → ((Q c).val.val k).2=Sum.inr ())
    (mode : ∀ t, R.mode t=historyPulse (D.pause true) (Q true).val t)
    (returned : (∫⁻ t in Ioc (0 : ℝ) H, ENNReal.ofReal
      ‖D.world.input (P.history false).val t-R.input t‖) ≤
        ENNReal.ofReal (dstream+Lret*prefixTimeError P τ)) :
    let m := fun t ↦ Lu*‖D.world.input (P.history false).val t-R.input t‖+
      Fmode*‖historyPulse (D.pause true) (P.history true).val t-R.mode t‖
    IntervalIntegrable m volume 0 H ∧
      ∀ t : HorizonTime (H : ℝ), (∫ s in (0 : ℝ)..(t : ℝ), m s) ≤
        Lu*dstream+(2*Fmode+Lu*Lret)*prefixTimeError P τ := by
  intro m
  let u := fun t ↦ ‖D.world.input (P.history false).val t-R.input t‖
  let q := fun t ↦ ‖historyPulse (D.pause true) (P.history true).val t-R.mode t‖
  have hu : Measurable u :=
    ((D.world.measurable _ (P.history false).property).sub R.input_measurable).norm
  have hq : Measurable q :=
    ((historyPulse_measurable _ _).sub R.mode_measurable).norm
  have hm : Measurable m := (hu.const_mul Lu).add (hq.const_mul Fmode)
  have hn : ∀ t, 0 ≤ m t := fun t ↦
    add_nonneg (mul_nonneg hLu (norm_nonneg _)) (mul_nonneg hmode (norm_nonneg _))
  have hqbill : (∫⁻ t in Ioc (0 : ℝ) H, ENNReal.ofReal (q t)) ≤
      ENNReal.ofReal (2*prefixTimeError P τ) := by
    simp only [q,mode]
    exact prefix_mode_charge P τ w Q labels reference tail _
  have htime := prefix_error_nonneg P τ
  let A := Lu*dstream+(2*Fmode+Lu*Lret)*prefixTimeError P τ
  have hA : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg (mul_nonneg hLu hstream)
      (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hmode) (mul_nonneg hLu hret))
        (prefix_error_nonneg P τ))
  have hbound : (∫⁻ t in Ioc (0 : ℝ) H, ENNReal.ofReal (m t)) ≤ ENNReal.ofReal A := by
    simp only [m,ENNReal.ofReal_add (mul_nonneg hLu (norm_nonneg _))
      (mul_nonneg hmode (norm_nonneg _)),ENNReal.ofReal_mul hLu,ENNReal.ofReal_mul hmode]
    rw [lintegral_add_left ((hu.ennreal_ofReal.const_mul _)),
      lintegral_const_mul _ hu.ennreal_ofReal,lintegral_const_mul _ hq.ennreal_ofReal]
    calc
      _ ≤ ENNReal.ofReal Lu*ENNReal.ofReal (dstream+Lret*prefixTimeError P τ)+
          ENNReal.ofReal Fmode*ENNReal.ofReal (2*prefixTimeError P τ) :=
        add_le_add (by gcongr) (by gcongr)
      _ = ENNReal.ofReal A := by
        rw [← ENNReal.ofReal_mul hLu,← ENNReal.ofReal_mul hmode,
          ← ENNReal.ofReal_add (mul_nonneg hLu (by positivity))
            (mul_nonneg hmode (by positivity))]
        congr 1
        dsimp [A]
        ring
  have hi : IntegrableOn m (Ioc (0 : ℝ) H) volume :=
    (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (Eventually.of_forall hn)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound)
  have hinterval := (intervalIntegrable_iff_integrableOn_Ioc_of_le H.coe_nonneg).mpr hi
  have total : (∫ t in (0 : ℝ)..H, m t) ≤ A := by
    rw [intervalIntegral.integral_of_le H.coe_nonneg,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hi.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
      (ENNReal.toReal_ofReal hA)
  exact ⟨hinterval,fun t ↦ (intervalIntegral.integral_mono_interval le_rfl t.property.1
    t.property.2 (Eventually.of_forall hn) hinterval).trans total⟩

end
end MindFormal.ResponsiveConsequences
