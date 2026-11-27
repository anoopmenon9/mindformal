import MindFormal.Chapters.Ch10.L82.PrimitivePool

set_option linter.style.header false
set_option linter.style.whitespace false

/-! One explicit positive ordinary-block amplitude for the whole fixed
paper-program battery. This constructs the numerical CR0.5 allowance.
The physical stopped-block/re-entry proof is not replaced by that number;
value innovations remain positive and are not bounded by this activity
and relation excursion union. Their score correction is globally bounded. -/
namespace MindFormal.Logic.L82.Paper
noncomputable section
open Set

def activityNoiseRoom (n : ℝ) : ℝ := activityRoom n/32
def rowDecayRoom (n : ℝ) : ℝ := activityRoom n/4
def relationNoiseRoom (n K : ℝ) : ℝ := K*rowDecayRoom n/128

def blockScale (n : ℝ) : ℝ := 51200*(primitiveCap:ℝ)*(n+n^2)

def ordinaryNoise (n K : ℝ) : ℝ :=
  min (activityNoiseRoom n) (relationNoiseRoom n K)/(blockScale n+1)

theorem activity_noise_room_positive {n : ℝ} (hn : 4≤n) :
    0<activityNoiseRoom n := by
  unfold activityNoiseRoom activityRoom
  positivity

theorem relation_noise_room_positive {n K : ℝ} (hn : 4≤n) (hK : 0<K) :
    0<relationNoiseRoom n K := by
  unfold relationNoiseRoom rowDecayRoom activityRoom
  positivity

theorem block_scale_positive {n : ℝ} (hn : 4≤n) : 0<blockScale n := by
  have hJ : (0:ℝ)<primitiveCap := by exact_mod_cast cap_positive
  unfold blockScale
  positivity

theorem ordinary_noise_positive {n K : ℝ} (hn : 4≤n) (hK : 0<K) :
    0<ordinaryNoise n K := by
  unfold ordinaryNoise
  exact div_pos (lt_min (activity_noise_room_positive hn)
    (relation_noise_room_positive hn hK)) (by linarith [block_scale_positive hn])

theorem ordinary_exponent {n K b : ℝ} (hn : 4≤n) (hK : 0<K)
    (hb : min (activityNoiseRoom n) (relationNoiseRoom n K)≤b) :
    (blockScale n+1)^2/2≤b^2/(2*(ordinaryNoise n K)^2) := by
  let a := min (activityNoiseRoom n) (relationNoiseRoom n K)
  have ha : 0<a := lt_min (activity_noise_room_positive hn)
    (relation_noise_room_positive hn hK)
  have hs := ordinary_noise_positive hn hK
  have hA := block_scale_positive hn
  have hb0 : 0≤b := ha.le.trans hb
  have he : a^2/(2*(ordinaryNoise n K)^2)=(blockScale n+1)^2/2 := by
    unfold ordinaryNoise
    change a^2/(2*(a/(blockScale n+1))^2)=_
    field_simp
  rw [← he]
  exact div_le_div_of_nonneg_right (sq_le_sq₀ ha.le hb0 |>.mpr hb)
    (by positivity)

theorem ordinary_scalar_tail {n K b : ℝ} (hn : 4≤n) (hK : 0<K)
    (hb : min (activityNoiseRoom n) (relationNoiseRoom n K)≤b) :
    Real.exp (-(b^2/(2*(ordinaryNoise n K)^2)))<1/(2*blockScale n) := by
  have hA := block_scale_positive hn
  have hE := ordinary_exponent hn hK hb
  have he := Real.add_one_le_exp (b^2/(2*(ordinaryNoise n K)^2))
  have hbig : 2*blockScale n<Real.exp (b^2/(2*(ordinaryNoise n K)^2)) := by
    nlinarith [sq_nonneg (blockScale n-1)]
  rw [Real.exp_neg,one_div]
  exact (inv_lt_inv₀ (Real.exp_pos _) (by positivity)).mpr hbig

def ordinaryFailurePrice (n K : ℝ) : ℝ :=
  min 1 (2*n*Real.exp (-((activityNoiseRoom n)^2/(2*(ordinaryNoise n K)^2)))+
    2*n^2*Real.exp (-((relationNoiseRoom n K)^2/(2*(ordinaryNoise n K)^2))))

/-- All N activity and N² relation excursions share this one amplitude.
The finite sum is charged directly; no independence is used here. -/
theorem ordinary_failure_price {n K : ℝ} (hn : 4≤n) (hK : 0<K) :
    ordinaryFailurePrice n K<1/(51200*primitiveCap) := by
  have hn0 : 0<n := by linarith
  have hJ : (0:ℝ)<primitiveCap := by exact_mod_cast cap_positive
  have hA := block_scale_positive hn
  have hx := ordinary_scalar_tail hn hK (min_le_left
    (activityNoiseRoom n) (relationNoiseRoom n K))
  have hw := ordinary_scalar_tail hn hK (min_le_right
    (activityNoiseRoom n) (relationNoiseRoom n K))
  have he : (2*n)*(1/(2*blockScale n))+(2*n^2)*(1/(2*blockScale n))=
      1/(51200*primitiveCap) := by
    unfold blockScale
    field_simp
  apply (min_le_right _ _).trans_lt
  rw [← he]
  exact add_lt_add (mul_lt_mul_of_pos_left hx (by positivity))
    (mul_lt_mul_of_pos_left hw (by positivity))

theorem ordinary_failure_price_nonnegative {n K : ℝ} (hn : 4≤n) :
    0≤ordinaryFailurePrice n K := by
  unfold ordinaryFailurePrice
  apply le_min zero_le_one
  positivity

/-- The native-operation allowance is chosen using the final cap,
before an address or profile is supplied. This is a single parameter,
not 512 separately chosen small-noise limits. -/
theorem uniform_noise_choice {n K : ℝ} (hn : 4≤n) (hK : 0<K) :
    ∃ σ : ℝ,0<σ ∧ ∀ _query : Fin 32,∀ _profile : Fin 16,
      min 1 (2*n*Real.exp (-((activityNoiseRoom n)^2/(2*σ^2)))+
        2*n^2*Real.exp (-((relationNoiseRoom n K)^2/(2*σ^2))))<(1:ℝ)/(51200*primitiveCap) :=
  ⟨ordinaryNoise n K,ordinary_noise_positive hn hK,fun _ _ ↦ ordinary_failure_price hn hK⟩

end
end MindFormal.Logic.L82.Paper
