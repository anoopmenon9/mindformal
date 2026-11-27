import MindFormal.Example.A630GameLearning.TraceBounds
import MindFormal.Tools.A630GameLearning.Values

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem bank_continuous (z : ℝ) (i : Fin 4) (b : Fin 2) :
    Continuous (fun t ↦ Comparison.bank z t i b) :=
  continuous_iff_continuousAt.mpr fun t ↦ (Comparison.bank_III z t i b).continuousAt

def bankWriter (z t : ℝ) (i : Fin 4) (b : Fin 2) : ℝ :=
  Comparison.rate b*Comparison.presence z i*
    (Comparison.delivered b-∑ j,Comparison.presence z j*Comparison.bank z t j b)

theorem bankWriter_continuous (z : ℝ) (i : Fin 4) (b : Fin 2) :
    Continuous (fun t ↦ bankWriter z t i b) := by
  exact (continuous_const.sub (continuous_finsetSum _ fun j _ ↦
    (bank_continuous z j b).const_mul _)).const_mul _

theorem bank_integral (z t : ℝ) (i : Fin 4) (b : Fin 2) :
    Comparison.bank z t i b-Comparison.entering i b =
      ∫ s in (0:ℝ)..t,bankWriter z s i b := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ Comparison.bank_III z s i b)
    ((bankWriter_continuous z i b).intervalIntegrable 0 t)
  simpa only [Comparison.bank_zero,bankWriter] using hh.symm

variable (G : SharpPath 4 2 Unit Unit) {epsilon z : ℝ}
    (he : epsilon ∈ Ioc (0:ℝ) (1/10000000))
    (hz : z ∈ Icc (-(1/10):ℝ) (1/10))
    (hd : G.data = nativeData epsilon) (hs : G.state 0 = start z)
    (hξ : ∀ t ∈ Icc (0:ℝ) 1, ∀ c, |G.driver t.toNNReal c| ≤ epsilon)
    (hu : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, G.input t i ≤ 13/40)
    (hheld : ∀ t ∈ Ioo (0:ℝ) 1, G.input t = heldInput z)

def valueDifference (z t : ℝ) : Fin 4×Fin 2→ℝ := fun ib ↦
  mindValue (G.state t) ib.1 ib.2 ()-Comparison.bank z t ib.1 ib.2

theorem valueDifference_continuous (z : ℝ) : Continuous (valueDifference G z) := by
  apply continuous_pi
  intro ib
  exact ((continuous_apply (Sum.inr (Sum.inr (Sum.inl (ib.1,ib.2,()))) : Coord)).comp
    G.state.continuous).sub (bank_continuous z ib.1 ib.2)

include he hz hd hs hξ hu hheld in
theorem value_enclosure {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i : Fin 4) (b : Fin 2) :
    |mindValue (G.state t) i b ()-Comparison.bank z t i b| ≤ 5000*epsilon := by
  have he0 := he.1.le
  let E : ℝ→ℝ := fun s ↦ ‖valueDifference G z s‖
  have hEc : Continuous E := (valueDifference_continuous G z).norm
  have hwriter (s : ℝ) (hs' : s ∈ Ioo (0:ℝ) 1) (i : Fin 4) (b : Fin 2) :
      |assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
          (.inr (.inr (.inl (i,b,()))))-bankWriter z s i b| ≤ E s+1800*epsilon := by
    rw [hd,native_value_row _ _ _ _ (G.physical s),hheld s hs']
    have hκ : nativeReward (heldInput z) b = Comparison.delivered b := by
      fin_cases b <;> norm_num [nativeReward,heldInput,Comparison.delivered]
    rw [hκ]
    have hη : Comparison.rate b ∈ Icc (0:ℝ) 2 := by
      unfold Comparison.rate; split_ifs <;> norm_num
    have hdeli : |Comparison.delivered b| ≤ 1 := by
      unfold Comparison.delivered; split_ifs <;> norm_num
    have hwrite := value_write_error hz ⟨he0,he.2⟩ hη hdeli (norm_nonneg _)
      (mindActivity (G.state s)) (fun j ↦ mindTrace (G.state s) j ())
      (fun j ↦ mindValue (G.state s) j b ()) (fun j ↦ Comparison.bank z s j b)
      (activity_enclosure G he hz hd hs hξ hu hheld ⟨hs'.1.le,hs'.2.le⟩)
      (trace_enclosure G he hz hd hs hξ hu hheld ⟨hs'.1.le,hs'.2.le⟩)
      (fun j ↦ by simpa only [valueDifference,Real.norm_eq_abs] using
        norm_le_pi_norm (valueDifference G z s) (j,b))
      (fun j ↦ by rw [abs_of_nonneg (comparison_bank_bound hz ⟨hs'.1.le,hs'.2.le⟩ j b).1]
                  exact (comparison_bank_bound hz ⟨hs'.1.le,hs'.2.le⟩ j b).2) i
    have hwb : valueWrite (Comparison.rate b) (Comparison.delivered b)
        (Comparison.presence z) (Comparison.presence z) (fun j ↦ Comparison.bank z s j b) i =
        bankWriter z s i b := by
      unfold valueWrite bankWriter
      congr 2
      rw [← Finset.sum_neg_distrib]
      congr 1
      funext j
      ring
    rw [hwb] at hwrite
    simpa only [valueWrite,E] using hwrite
  have hineq (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) :
      E s ≤ 1801*epsilon+1*∫ v in (0:ℝ)..s,E v := by
    have hEi := hEc.intervalIntegrable (μ:=volume) 0 s
    have hEi0 : 0 ≤ ∫ v in (0:ℝ)..s,E v :=
      intervalIntegral.integral_nonneg hs'.1 fun _ _ ↦ norm_nonneg _
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1801*epsilon+1*∫ v in (0:ℝ)..s,E v)).mpr
    rintro ⟨i,b⟩
    rw [Real.norm_eq_abs]
    let D : ℝ→ℝ := fun v ↦ assembledDrift G.data (G.input v) (G.pulse v) (G.state v)
      (.inr (.inr (.inl (i,b,()))))-bankWriter z v i b
    have hDi : IntervalIntegrable D volume 0 s :=
      (G.drift_integrable _ le_rfl hs'.1).sub ((bankWriter_continuous z i b).intervalIntegrable 0 s)
    have hinc := G.increment (.inr (.inr (.inl (i,b,())))) rfl le_rfl hs'.1
    rw [hs] at hinc
    simp only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] at hinc
    have heq : valueDifference G z s (i,b) = (∫ v in (0:ℝ)..s,D v)+
        G.driver s.toNNReal (.inr (.inr (.inl (i,b,())))) := by
      rw [intervalIntegral.integral_sub (G.drift_integrable _ le_rfl hs'.1)
        ((bankWriter_continuous z i b).intervalIntegrable 0 s),← bank_integral]
      change mindValue (G.state s) i b ()-Comparison.bank z s i b = _
      change mindValue (G.state s) i b ()-Comparison.entering i b = _ at hinc
      linarith
    have him := intervalIntegral.integral_mono_on_of_le_Ioo hs'.1 hDi.abs
      (hEi.add (intervalIntegrable_const)) (fun v hv ↦
        hwriter v ⟨hv.1,lt_of_lt_of_le hv.2 hs'.2⟩ i b)
    rw [intervalIntegral.integral_add hEi intervalIntegrable_const,
      intervalIntegral.integral_const] at him
    have hia := intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=D) hs'.1
    have hab := abs_add_le (∫ v in (0:ℝ)..s,D v)
      (G.driver s.toNNReal (.inr (.inr (.inl (i,b,())))))
    rw [heq]
    have hn := hξ s hs' (.inr (.inr (.inl (i,b,()))))
    simp only [sub_zero,smul_eq_mul] at him
    nlinarith [mul_le_mul_of_nonneg_left hs'.2 he0]
  have hg := pathwise_integral_gronwall (by positivity : 0 ≤ 1801*epsilon)
    (by norm_num : (0:ℝ) ≤ 1) E hEc (fun _ _ ↦ norm_nonneg _) hineq t ht
  have hexp : Real.exp t ≤ 11/4 := by
    have hh := Real.exp_bound (x:=(1:ℝ)) (n:=6) (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    exact (Real.exp_le_exp.mpr ht.2).trans (by linarith [(abs_le.mp hh).2])
  have hp : |mindValue (G.state t) i b ()-Comparison.bank z t i b| ≤ E t := by
    simpa only [valueDifference,Real.norm_eq_abs] using norm_le_pi_norm (valueDifference G z t) (i,b)
  simp only [one_mul] at hg
  nlinarith [mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 1801*epsilon)]

end
end MindFormal.A630GameLearning.Source
