import MindFormal.Example.A617PaperConsumers.FormationWeakEnd

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def errorWriter (P : PhysicalGlobalData 6 2 Unit Unit) (i j : Fin 6) (s : ℝ) : ℝ :=
  P.gain s * ((1 / 100) * P.r s j () * actualError P i s)

def bindingWriter (P : PhysicalGlobalData 6 2 Unit Unit) (i j : Fin 6) (s : ℝ) : ℝ :=
  P.gain s * ((99 / 100) * P.x s i * (P.r s j () - P.W s i j))

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω}
local notation "G" => fixedPath B hB stage w ω

theorem actual_writer_split (i j : Fin 6) (s : ℝ) :
    assembledDrift (G).data ((G).input s) ((G).pulse s) ((G).state s) (.inl (i, j)) =
      errorWriter G i j s + bindingWriter G i j s := by
  rw [relation_drift]
  change (G).gain s * ((1 / 100) * (G).r s j () * actualError G i s +
    (99 / 100) * (G).x s i * ((G).r s j () - (G).W s i j)) = _
  unfold errorWriter bindingWriter
  ring

/-- Integrability is derived from the installed native gain contract and
the complete drift, including all delivered and returned input changes. -/
theorem actual_writers_integrable (i j : Fin 6) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    IntervalIntegrable (errorWriter G i j) volume a t ∧
      IntervalIntegrable (bindingWriter G i j) volume a t := by
  have hb : IntervalIntegrable (bindingWriter G i j) volume 0 t :=
    (G).gain_mul_integrable
      (fun s ↦ (99 / 100) * (G).x s i * ((G).r s j () - (G).W s i j))
      (by
        unfold PhysicalGlobalData.x PhysicalGlobalData.r PhysicalGlobalData.W
          mindActivity mindTrace mindRelation
        fun_prop) (ha.trans hat)
  have hsub : uIcc a t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]
    exact Icc_subset_Icc ha le_rfl
  have hb' := hb.mono_set hsub
  refine ⟨?_, hb'⟩
  apply ((physicalGlobal_drift_coordinate_integrable G (.inl (i, j)) ha hat).sub hb').congr
  intro s _
  change assembledDrift (G).data ((G).input s) ((G).pulse s) ((G).state s) (.inl (i, j)) -
    bindingWriter G i j s = errorWriter G i j s
  rw [actual_writer_split (B := B) (hB := hB) (stage := stage) (w := w) (ω := ω)]
  ring

variable (Q : Tube B hB 2 w ω)
local notation "F" => fixedPath B hB 2 w ω
include Q

theorem weak_error_writer_lower {t : ℝ} (ht : t ∈ Icc (5000 : ℝ) 14000)
    (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    -(1 / 50000 : ℝ) ≤ errorWriter F i j t := by
  have R := weak_preparation_box Q ht
  have he := (weak_prefix_loads Q ht R ⟨ht.1, le_rfl⟩ i hi).2.1
  have hr := (weak_filter_upper Q ht R ⟨ht.1, le_rfl⟩ j hj).2
  have hr0 := (Q.caps t
    ⟨by linarith only [ht.1], ht.2.trans (by norm_num [horizon])⟩ j).2.1
  have hA := mul_le_mul_of_nonneg_left he hr0
  have hsum : -(3 / 2000 : ℝ) ≤ (1 / 100) * (F).r t j () * actualError F i t := by
    nlinarith only [hA, hr]
  have hm := gain_cap (B := B) (hB := hB) (stage := 2) (w := w) (ω := ω) t
  have hh := mul_le_mul_of_nonneg_left hsum hm.1
  unfold errorWriter
  nlinarith only [hh, hm.2]

theorem weak_terminal_error {t : ℝ} (ht : t ∈ Icc (10502 : ℝ) 14000)
    (i : Fin 6) (hi : i.val < 2) : 199 / 1000 ≤ actualError F i t := by
  have htW : t ∈ Icc (5000 : ℝ) 14000 := ⟨by linarith only [ht.1], ht.2⟩
  have htM : t ∈ Icc (10500 : ℝ) 14000 := ⟨by linarith only [ht.1], ht.2⟩
  have htH : t ∈ Icc (0 : ℝ) horizon :=
    ⟨by linarith only [ht.1], ht.2.trans (by norm_num [horizon])⟩
  have R := weak_preparation_box Q htW
  have hout := box_outside Q htH R.global
  have hp := prediction_block ((F).W t i) ((F).x t) (by norm_num : (0 : ℝ) ≤ 401 / 100)
    (fun k ↦ (Q.caps t htH k).1.1)
    (fun k hk ↦ (hout.2 t ⟨htH.1, le_rfl⟩ k hk).1)
    (fun k hk ↦ ⟨(weak_middle_relations Q htM i k hi hk).1,
      (weak_middle_relations Q htM i k hi hk).2.le⟩)
    (fun k _ ↦ R.global.absW t ⟨htH.1, le_rfl⟩ i k)
  have hd := drive_small_values delivery_pos.le ((F).input_nonneg t i)
    ((F).pulse_mem t i) ((F).v t i) (Q.values t htH i)
  have hu := weak_input Q htW i hi
  rw [hu] at hd
  have hq : 0 ≤ (F).pulse t i := by
    have h := (F).pulse_mem t i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h <;> simp [h]
  have hS := R.total t ⟨htW.1, le_rfl⟩
  rw [error_formula deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω, hu]
  norm_num [innovationAllowance, deliveryAmplitude] at hp
  linarith only [hp.2, hd.1, hq, hS]

theorem weak_terminal_writer {t : ℝ} (ht : t ∈ Icc (10502 : ℝ) 14000)
    (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    1 / 10 ^ 6 ≤ errorWriter F i j t := by
  have he := weak_terminal_error Q ht i hi
  have hr := (weak_late_filters Q ht j hj).2.1
  have hA := mul_le_mul hr he (by norm_num : (0 : ℝ) ≤ 199 / 1000)
    (by linarith only [hr] : 0 ≤ (F).r t j ())
  have hm := (actual_gain_bounds deliveryAmplitude fixedNoise delivery_pos fixed_noise_pos B hB
    (world deliveryAmplitude delivery_pos.le fixedNoise B (1 / 10000) 2 w) ω t).1
  have hm0 : 0 ≤ (F).gain t := (by norm_num : (0 : ℝ) ≤ 1 / 100).trans hm
  have hh := mul_le_mul_of_nonneg_left hA hm0
  unfold errorWriter
  nlinarith only [hh, hm]

/-- All four active relations have a positive terminal error integral
and a negative full-practice binding integral, on the same original path. -/
theorem weak_signed_integrals (i j : Fin 6) (hi : i.val < 2) (hj : j.val < 2) :
    (34 / 10000 : ℝ) < (∫ s in (10502 : ℝ)..14000, errorWriter F i j s) ∧
      (∫ s in (5000 : ℝ)..14000, bindingWriter F i j s) < -(911 / 1000 : ℝ) := by
  have hI := actual_writers_integrable (B := B) (hB := hB) (stage := 2) (w := w) (ω := ω)
    i j (by norm_num : (0 : ℝ) ≤ 5000) (by norm_num : (5000 : ℝ) ≤ 14000)
  have hJ := actual_writers_integrable (B := B) (hB := hB) (stage := 2) (w := w) (ω := ω)
    i j (by norm_num : (0 : ℝ) ≤ 10502) (by norm_num : (10502 : ℝ) ≤ 14000)
  have hK := actual_writers_integrable (B := B) (hB := hB) (stage := 2) (w := w) (ω := ω)
    i j (by norm_num : (0 : ℝ) ≤ 5000) (by norm_num : (5000 : ℝ) ≤ 10502)
  have hpos := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (10502 : ℝ) ≤ 14000) intervalIntegrable_const hJ.1
    (fun s hs ↦ weak_terminal_writer Q hs i j hi hj)
  have hneg := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (5000 : ℝ) ≤ 10502) intervalIntegrable_const hK.1
    (fun s hs ↦ weak_error_writer_lower Q
      ⟨hs.1, hs.2.trans (by norm_num)⟩ i j hi hj)
  norm_num [intervalIntegral.integral_const, smul_eq_mul] at hpos hneg
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hK.1 hJ.1
  have hinc := physicalGlobal_increment F (.inl (i, j)) rfl
    (by norm_num : (0 : ℝ) ≤ 5000) (by norm_num : (5000 : ℝ) ≤ 14000)
  change (F).W 14000 i j - (F).W 5000 i j = _ at hinc
  have heq : (∫ s in (5000 : ℝ)..14000,
      assembledDrift (F).data ((F).input s) ((F).pulse s) ((F).state s) (.inl (i, j))) =
      (∫ s in (5000 : ℝ)..14000, errorWriter F i j s) +
        ∫ s in (5000 : ℝ)..14000, bindingWriter F i j s := by
    simp_rw [actual_writer_split]
    exact intervalIntegral.integral_add hI.1 hI.2
  rw [heq] at hinc
  have hstart := (weak_start_relations Q i j hi hj).1
  have hend := (weak_endpoint Q i j hi hj).2
  have hn0 := Q.noise 5000 (by norm_num [horizon]) (.inl (i, j))
  have hn1 := Q.noise 14000 (by norm_num [horizon]) (.inl (i, j))
  simp only [billedRow] at hn0 hn1
  have hn := (abs_sub ((F).driver (14000 : ℝ).toNNReal (.inl (i, j)))
    ((F).driver (5000 : ℝ).toNNReal (.inl (i, j)))).trans
    (add_le_add hn1 hn0)
  have hnl := (abs_le.mp hn).1
  norm_num [innovationAllowance, deliveryAmplitude] at hnl hinc
  constructor <;> linarith only [hpos, hneg, hsplit, hinc, hstart, hend, hnl]

end
end MindFormal.A617PaperConsumers.Formation
