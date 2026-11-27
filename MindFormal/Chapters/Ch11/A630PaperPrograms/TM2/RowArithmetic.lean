import MindFormal.Chapters.Ch11.A630PaperPrograms.TM2.Numeric

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The strict arithmetic in the CR0.4 continuing-row envelope.
No row is reset at a primitive. These estimates make explicit what the
still-unfinished native block proof must establish on its joint stop.
In particular an envelope for an arbitrary scalar is not asserted to be
the actual mind's row norm without a comparison proof. -/
namespace MindFormal.A630TM2
open Logic.L82.Paper
noncomputable section
open Set

def rowEnvelope (K d t : ℝ) : ℝ :=
  K*Real.exp (-d*t)+(9*K/128)*(1-Real.exp (-d*t))+K*d/64

theorem decay_room_bounds {n : ℝ} (hn : 4≤n) :
    0<rowDecayRoom n ∧ rowDecayRoom n≤1 := by
  unfold rowDecayRoom activityRoom
  have hd : 0<32*n := by linarith
  constructor
  · positivity
  · apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    apply (div_le_iff₀ hd).mpr
    nlinarith

theorem exp_decay_unit {d : ℝ} (hd : 0≤d) (hu : d≤1) :
    d/2≤1-Real.exp (-d) := by
  have he := Real.add_one_le_exp d
  have hp : 0<1+d := by linarith
  have hi : Real.exp (-d)≤1/(1+d) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le hp (by linarith)
  have hf : 1/(1+d)≤1-d/2 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hu)]
  linarith

theorem row_envelope_ceiling {K d t : ℝ} (hK : 0<K)
    (hd : 0≤d) (hu : d≤1) (ht : 0≤t) : rowEnvelope K d t<2*K := by
  have he0 := (Real.exp_pos (-d*t)).le
  have he1 : Real.exp (-d*t)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  unfold rowEnvelope
  nlinarith [mul_nonneg hK.le (sub_nonneg.mpr he1),
    mul_nonneg hK.le (sub_nonneg.mpr hu)]

/-- Re-entry at unit age has strict room even after the innovation
allowance Kd/128. This uses positive decay, not an equality-on exit. -/
theorem row_envelope_reentry {K d : ℝ} (hK : 0<K)
    (hd : 0<d) (hu : d≤1) : rowEnvelope K d 1<K := by
  have he := exp_decay_unit hd.le hu
  have hmul := mul_le_mul_of_nonneg_left he hK.le
  have hpos := mul_pos hK hd
  unfold rowEnvelope
  simp only [mul_one]
  nlinarith

theorem constructed_row_envelope {n K : ℝ} (hn : 4≤n) (hK : 0<K) :
    (∀ t∈Icc (0:ℝ) 1,rowEnvelope K (rowDecayRoom n) t<2*K) ∧
      rowEnvelope K (rowDecayRoom n) 1<K := by
  have hd := decay_room_bounds hn
  exact ⟨fun t ht ↦ row_envelope_ceiling hK hd.1.le hd.2 ht.1,
    row_envelope_reentry hK hd.1 hd.2⟩

theorem presence_forcing_room {n K c : ℝ} (hn : 4≤n)
    (hc : c≤K*rowDecayRoom n/(256*n)) :
    6*c*n/rowDecayRoom n≤3*K/128 := by
  have hn0 : 0<n := by linarith
  have hd := (decay_room_bounds hn).1
  have hc' := (le_div_iff₀ (by positivity : 0<256*n)).mp hc
  apply (div_le_iff₀ hd).mpr
  nlinarith

theorem cumulative_noise_forcing_room {n K : ℝ} (hn : 4≤n) (hK : 0<K) :
    3*relationNoiseRoom n K/rowDecayRoom n=3*K/64 := by
  have hd := (decay_room_bounds hn).1.ne'
  unfold relationNoiseRoom
  field_simp

theorem full_forcing_ratio {n K c : ℝ} (hn : 4≤n) (hK : 0<K)
    (hc : c≤K*rowDecayRoom n/(256*n)) :
    (6*c*n+3*relationNoiseRoom n K)/rowDecayRoom n≤9*K/128 := by
  have h₁ := presence_forcing_room hn hc
  have h₂ := cumulative_noise_forcing_room hn hK
  rw [add_div,h₂]
  linarith

/-- The lower scalar diagonal margin pays the whole off-diagonal
prediction load. Positive gain can be removed only after the sign of
this complete margin has been established. -/
theorem full_diagonal_margin {n c x : ℝ} (hn : 4≤n)
    (hc : c≤activityRoom n/(16*n)) (hx : activityRoom n≤x) :
    rowDecayRoom n<x/2-c*n := by
  have hn0 : 0<n := by linarith
  have hm : 0<activityRoom n := by unfold activityRoom; positivity
  have hc' := (le_div_iff₀ (by positivity : 0<16*n)).mp hc
  unfold rowDecayRoom
  linarith

theorem moving_gain_diagonal_margin {n c x M : ℝ} (hn : 4≤n)
    (hc : c≤activityRoom n/(16*n)) (hx : activityRoom n≤x) (hM : 1≤M) :
    rowDecayRoom n<M*(x/2-c*n) := by
  have hgap := full_diagonal_margin hn hc hx
  have hd := (decay_room_bounds hn).1
  have hm : 0<x/2-c*n := hd.trans hgap
  nlinarith [mul_nonneg (sub_nonneg.mpr hM) hm.le]

theorem fixed_presence_choice {n K : ℝ} (hn : 4≤n) (hK : 0<K) :
    ∃ c : ℝ,0<c ∧ c≤activityRoom n/(16*n) ∧
      c≤K*rowDecayRoom n/(256*n) := by
  have hn0 : 0<n := by linarith
  have hm : 0<activityRoom n := by unfold activityRoom; positivity
  have hd := (decay_room_bounds hn).1
  let c := min (activityRoom n/(16*n)) (K*rowDecayRoom n/(256*n))
  exact ⟨c,lt_min (by positivity) (by positivity),min_le_left _ _,min_le_right _ _⟩

end
end MindFormal.A630TM2
