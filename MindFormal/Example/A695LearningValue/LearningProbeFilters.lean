import MindFormal.Example.A695LearningValue.LearningProbeProgram
import MindFormal.Example.A695LearningValue.LearningLong

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried.Omission LearningKernels

/-- The zero-order target is absent during a cue-only probe. Both
entering filter values are carried through the preceding finite blank. -/
theorem probe_base_bounds (D : Display 2) {a d t : ℝ} (ha : 0 ≤ a)
    (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hblank : ∀ s ∈ Ioo a (a + d), D.input s = 0) :
    |baseX (probeDisplay D (a+d)) 0 (a+d+t)-(1-Real.exp (-t))/2| ≤ Real.exp (-d) ∧
    baseX (probeDisplay D (a+d)) 1 (a+d+t) ≤ Real.exp (-d) := by
  let Q := probeDisplay D (a+d)
  have hqblank : ∀ s ∈ Ioo a (a+d),Q.input s=0 := by
    intro s hs
    rw [probe_before D hs.2,hblank s hs]
  have hstart (i : Fin 2) : 0 ≤ baseX Q i (a+d) ∧
      baseX Q i (a+d) ≤ Real.exp (-d) := by
    rw [baseX_phase Q 0 hd hqblank,normalized_zero]
    simp only [flowX,sub_zero,zero_add]
    have hb := (base_bounds Q i ha).1
    exact ⟨mul_nonneg hb.1 (Real.exp_pos _).le,
      (mul_le_mul_of_nonneg_right hb.2 (Real.exp_pos _).le).trans_eq (one_mul _)⟩
  have hphase : ∀ s ∈ Ioo (a+d) (a+d+t),Q.input s=oneInput 0 :=
    fun _ hs ↦ probe_after D hs.1
  have he0 := baseX_phase Q (oneInput 0) ht hphase 0
  have he1 := baseX_phase Q (oneInput 0) ht hphase 1
  norm_num [normalized_single,oneInput] at he0 he1
  have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hz (i : Fin 2) : baseX Q i (a+d)*Real.exp (-t) ≤ Real.exp (-d) :=
    (mul_le_mul_of_nonneg_left hexp (hstart i).1).trans (by
      simpa only [mul_one] using (hstart i).2)
  constructor
  · change |baseX Q 0 (a+d+t)-_| ≤ _
    rw [he0]
    have he : flowX (1/2) (baseX Q 0 (a+d)) t-(1-Real.exp (-t))/2=
        baseX Q 0 (a+d)*Real.exp (-t) := by unfold flowX; ring
    rw [he,abs_of_nonneg (mul_nonneg (hstart 0).1 (Real.exp_pos _).le)]
    exact hz 0
  · change baseX Q 1 (a+d+t) ≤ _
    rw [he1]
    simpa only [flowX,sub_zero,zero_add] using hz 1

/-- The probe's own binding write is retained in the coefficient bill.
It is small because the zero-order receiver only has its carried tail. -/
theorem probe_coefficient_error (P : Parameters) (D : Display 2)
    {a d t : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hblank : ∀ s ∈ Ioo a (a + d), D.input s = 0) :
    |coefficient P (probeDisplay D (a+d)) 1 0 (a+d+t)-fullCoefficient P D 1 0 a| ≤
      (d+2)*Real.exp (-2*d)+t*Real.exp (-d) := by
  let Q := probeDisplay D (a+d)
  have hcut : ∀ s ∈ Ioo 0 (a+d),Q.input s=D.input s :=
    fun _ hs ↦ probe_before D hs.2
  have htail : |coefficient P Q 1 0 (a+d)-fullCoefficient P D 1 0 a| ≤
      (d+2)*Real.exp (-2*d) := by
    rw [coefficient_prefix P Q D (add_nonneg ha hd) hcut,
      ← fullCoefficient_blank P D ha hd hblank]
    simpa only [abs_sub_comm] using full_tail_bound P D ha hd hblank 1 0
  have hf := coefficient_integrable P Q 1 0 (by linarith : 0 ≤ a+d+t)
  have hi : IntervalIntegrable
      (fun s ↦ baseR Q 0 s*((1-P.β)*Q.input s 1+P.β*baseX Q 1 s)) volume (a+d) (a+d+t) :=
    hf.mono_set (by
      rw [uIcc_of_le (by linarith : 0 ≤ a+d+t),uIcc_of_le (by linarith : a+d ≤ a+d+t)]
      exact Icc_subset_Icc (add_nonneg ha hd) le_rfl)
  have hincr : |coefficient P Q 1 0 (a+d+t)-coefficient P Q 1 0 (a+d)| ≤
      t*Real.exp (-d) := by
    have he := constant_integral_error_Ioo (a := a+d) (b := a+d+t) (by linarith) hi
      (c := 0) (E := Real.exp (-d)) (fun s hs ↦ by
        have hread : Q.input s 1=0 := by rw [probe_after D hs.1]; norm_num [oneInput]
        rw [hread,mul_zero,zero_add,sub_zero]
        have hs0 : 0 ≤ s := by linarith [hs.1]
        have hb := (base_bounds Q 0 hs0).2
        have hx := (base_bounds Q 1 hs0).1
        have hh := (probe_base_bounds D ha hd (sub_nonneg.mpr hs.1.le) hblank).2
        have ht' : a+d+(s-(a+d))=s := by ring
        rw [ht'] at hh
        rw [abs_of_nonneg (mul_nonneg hb.1 (mul_nonneg P.β_pos.le hx.1))]
        have hm : baseR Q 0 s*P.β ≤ 1 := by nlinarith [hb.2,P.β_pos,P.β_lt_one]
        have hn := mul_le_mul_of_nonneg_right hm hx.1
        nlinarith)
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (coefficient_integrable P Q 1 0 (add_nonneg ha hd)) hi
    change coefficient P Q 1 0 (a+d)+_ = coefficient P Q 1 0 (a+d+t) at hs
    have hid : coefficient P Q 1 0 (a+d+t)-coefficient P Q 1 0 (a+d)=
        ∫ s in (a+d)..(a+d+t),baseR Q 0 s*((1-P.β)*Q.input s 1+P.β*baseX Q 1 s) := by
      linarith
    rw [hid]
    simpa only [sub_zero,mul_zero,show a+d+t-(a+d)=t by ring,mul_comm] using he
  exact (abs_sub_le _ (coefficient P Q 1 0 (a+d)) _).trans
    ((add_le_add hincr htail).trans (by linarith))

end
end MindFormal.A695LearningValue.LearningLeading
