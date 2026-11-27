import MindFormal.Example.A695LearningValue.LearningPhases
import MindFormal.Example.A695LearningValue.LearningBlank

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.LearningLeading
noncomputable section
open Set MeasureTheory A595Carried.Omission LearningKernels

def pairedDisplay (p gap : ℝ) : Display 2 where
  input := fun t _ ↦ if t ∈ Ioc 0 p ∪ Ioc (p+gap) (2*p+gap) then 1 else 0
  measurable := by
    apply Measurable.of_eval
    intro i
    exact measurable_const.piecewise (measurableSet_Ioc.union measurableSet_Ioc) measurable_const
  bounds := by
    intro t i
    split_ifs <;> norm_num

theorem paired_first (p gap : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 p) :
    (pairedDisplay p gap).input t=fun _ ↦ 1 := by
  ext i
  have hh : t ∈ Ioc 0 p ∪ Ioc (p+gap) (2*p+gap) := Or.inl ⟨ht.1,ht.2.le⟩
  change (if t ∈ Ioc 0 p ∪ Ioc (p+gap) (2*p+gap) then (1 : ℝ) else 0)=1
  rw [ite_eq_left hh]

theorem paired_gap {p gap t : ℝ} (ht : t ∈ Ioo p (p + gap)) :
    (pairedDisplay p gap).input t=0 := by
  ext i
  have hn : t ∉ Ioc 0 p ∪ Ioc (p+gap) (2*p+gap) := by
    rintro (h | h)
    · linarith [h.2,ht.1]
    · linarith [h.1,ht.2]
  change (if t ∈ Ioc 0 p ∪ Ioc (p+gap) (2*p+gap) then (1 : ℝ) else 0)=0
  rw [ite_eq_right hn]

theorem paired_second (p gap : ℝ) {t : ℝ} (ht : t ∈ Ioo (p + gap) (2 * p + gap)) :
    (pairedDisplay p gap).input t=fun _ ↦ 1 := by
  ext i
  have hh : t ∈ Ioc 0 p ∪ Ioc (p+gap) (2*p+gap) := Or.inr ⟨ht.1,ht.2.le⟩
  change (if t ∈ Ioc 0 p ∪ Ioc (p+gap) (2*p+gap) then (1 : ℝ) else 0)=1
  rw [ite_eq_left hh]

theorem paired_blank {p gap t : ℝ} (hg : 0 ≤ gap) (hp : 0 ≤ p)
    (ht : 2 * p + gap < t) : (pairedDisplay p gap).input t=0 := by
  ext i
  have hn : t ∉ Ioc 0 p ∪ Ioc (p+gap) (2*p+gap) := by
    rintro (h | h)
    · linarith [h.2]
    · linarith [h.2]
  change (if t ∈ Ioc 0 p ∪ Ioc (p+gap) (2*p+gap) then (1 : ℝ) else 0)=0
  rw [ite_eq_right hn]

theorem normalized_one (i : Fin 2) : normalizedTarget 1 0 (fun _ ↦ 1) i=1/3 := by
  norm_num [normalizedTarget,pool,Fin.sum_univ_two]

theorem normalized_zero (i : Fin 2) : normalizedTarget 1 0 (0 : Fin 2 → ℝ) i=0 := by
  norm_num [normalizedTarget,pool]

theorem baseX_zero {N : ℕ} (D : Display N) (i : Fin N) : baseX D i 0=0 :=
  expConv_zero _ _ _

theorem baseR_zero {N : ℕ} (D : Display N) (i : Fin N) : baseR D i 0=0 :=
  expConv_zero _ _ _

theorem coefficient_zero {N : ℕ} (P : Parameters) (D : Display N) (i j : Fin N) :
    coefficient P D i j 0=0 := by simp [coefficient]

/-- The coefficient includes the entire remaining blank binding tail. -/
def fullCoefficient {N : ℕ} (P : Parameters) (D : Display N) (i j : Fin N) (t : ℝ) : ℝ :=
  coefficient P D i j t+P.β*baseX D i t*baseR D j t/2+
    P.β*baseX D i t*baseX D j t/4

theorem paired_coefficient (P : Parameters) {p gap : ℝ}
    (hp : 0 ≤ p) (hg : 0 ≤ gap) (i j : Fin 2) :
    fullCoefficient P (pairedDisplay p gap) i j (2*p+gap)=twoCoefficient P.β p gap := by
  let D := pairedDisplay p gap
  let x1 := flowX (1/3) 0 p
  let r1 := flowR (1/3) 0 0 p
  let xg := flowX 0 x1 gap
  let rg := flowR 0 x1 r1 gap
  have hfirst : ∀ t ∈ Ioo (0 : ℝ) (0+p),D.input t=fun _ ↦ 1 := by
    intro t ht
    exact paired_first p gap (by simpa only [zero_add] using ht)
  have hgap : ∀ t ∈ Ioo p (p+gap),D.input t=0 := fun _ ht ↦ paired_gap ht
  have htime : p+gap+p=2*p+gap := by ring
  have hsecond : ∀ t ∈ Ioo (p+gap) (p+gap+p),D.input t=fun _ ↦ 1 := by
    intro t ht
    exact paired_second p gap (by simpa only [htime] using ht)
  have hx1 (k : Fin 2) : baseX D k p=x1 := by
    simpa only [zero_add,normalized_one,baseX_zero,x1] using
      baseX_phase D (fun _ ↦ 1) hp hfirst k
  have hr1 (k : Fin 2) : baseR D k p=r1 := by
    simpa only [zero_add,normalized_one,baseX_zero,baseR_zero,r1] using
      baseR_phase D (fun _ ↦ 1) le_rfl hp hfirst k
  have hxg (k : Fin 2) : baseX D k (p+gap)=xg := by
    simpa only [normalized_zero,hx1,xg] using baseX_phase D 0 hg hgap k
  have hrg (k : Fin 2) : baseR D k (p+gap)=rg := by
    simpa only [normalized_zero,hx1,hr1,rg] using baseR_phase D 0 hp hg hgap k
  have hx2 (k : Fin 2) : baseX D k (2*p+gap)=flowX (1/3) xg p := by
    simpa only [normalized_one,hxg,htime] using
      baseX_phase D (fun _ ↦ 1) hp hsecond k
  have hr2 (k : Fin 2) : baseR D k (2*p+gap)=flowR (1/3) xg rg p := by
    simpa only [normalized_one,hxg,hrg,htime] using
      baseR_phase D (fun _ ↦ 1) (add_nonneg hp hg) hp hsecond k
  have hc1 : coefficient P D i j p=pairedDose P.β 0 0 p := by
    simpa only [zero_add,coefficient_zero,sub_zero,normalized_one,baseX_zero,
      baseR_zero,pairedDose] using coefficient_phase P D (fun _ ↦ 1) le_rfl hp hfirst i j
  have hcg := coefficient_phase P D 0 hp hg hgap i j
  simp only [normalized_zero,hx1,hr1,Pi.zero_apply] at hcg
  have hc2 := coefficient_phase P D (fun _ ↦ 1) (add_nonneg hp hg) hp hsecond i j
  simp only [normalized_one,hxg,hrg,htime] at hc2
  rw [← twoPhaseCoefficient_eq]
  change fullCoefficient P D i j (2*p+gap)=_
  unfold fullCoefficient
  rw [hx2 i,hx2 j,hr2 j]
  dsimp only [twoPhaseCoefficient]
  change coefficient P D i j (2*p+gap)+_+_ =
    pairedDose P.β 0 0 p+phaseDose P.β 0 0 0 x1 x1 r1 gap+
      pairedDose P.β xg rg p+_
  dsimp only [pairedDose] at hc1 ⊢
  nlinarith

theorem fullCoefficient_blank (P : Parameters) (D : Display 2)
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hu : ∀ s ∈ Ioo a (a + t), D.input s = 0) (i j : Fin 2) :
    fullCoefficient P D i j (a+t)=fullCoefficient P D i j a := by
  have hc := coefficient_phase P D 0 ha ht hu i j
  simp only [normalized_zero,Pi.zero_apply] at hc
  unfold fullCoefficient
  rw [baseX_phase D 0 ht hu i,baseX_phase D 0 ht hu j,baseR_phase D 0 ha ht hu j,
    normalized_zero,normalized_zero]
  have hh := blank_tail_conservation P.β (baseX D i a) (baseX D j a) (baseR D j a) t
  linarith

theorem paired_coefficient_error (P : Parameters) {p gap L : ℝ}
    (hp : 0 ≤ p) (hg : gap ∈ Icc 0 L) (i j : Fin 2) :
    |fullCoefficient P (pairedDisplay p gap) i j (2*p+gap)-
      p^2*(b0 P.β+kernel P.β gap)| ≤ (L+3)*p^3 := by
  rw [paired_coefficient P hp hg.1 i j]
  exact twoCoefficient_error P.β_pos.le P.β_lt_one.le hp hg

end
end MindFormal.A695LearningValue.LearningLeading
