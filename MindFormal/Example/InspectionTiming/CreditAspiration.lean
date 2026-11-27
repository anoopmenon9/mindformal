import MindFormal.Example.InspectionTiming.CreditValues

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! SF1.6 and paragraph 5's finite contrasts. The unit inspection starts
at zero and holds the tested complete support and bank only in this named
comparison. Its comparison data are read from the actual evolving bank.
All four contents contribute to the pool; the actual run keeps all writers. -/
namespace MindFormal.InspectionTiming.Credit
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def probeInput : Fin 4 → ℝ := ![4/3,0,0,1]
def probeSupport (s : MindState (Fin 4) 2 Unit Unit) : Fin 4 → ℝ :=
  assembledInputs mind.drift probeInput 0 (heldState s 0)
def ownSupport (s : MindState (Fin 4) 2 Unit Unit) : ℝ := probeSupport s 0
def otherSupport (s : MindState (Fin 4) 2 Unit Unit) : ℝ :=
  1+probeSupport s 1+probeSupport s 2+probeSupport s 3

def probeAspiration (s : MindState (Fin 4) 2 Unit Unit) : ℝ :=
  2/5-(1-Real.exp (-1))*normalizedTarget 1 (1/10) (probeSupport s) 0

theorem magnitudeSum_bounds (s : MindState (Fin 4) 2 Unit Unit) (i : Fin 4) :
    0≤ magnitudeSum s i ∧ magnitudeSum s i≤2 := by
  have h0 := Saturation.ratio_bounds (abs_nonneg (mindValue s i 0 ()))
  have h1 := Saturation.ratio_bounds (abs_nonneg (mindValue s i 1 ()))
  change 0≤ Saturation.ratio |mindValue s i 0 ()|+Saturation.ratio |mindValue s i 1 ()| ∧ _
  dsimp [magnitudeSum,Saturation.magnitude]
  constructor <;> linarith

theorem probe_support_eq (s : MindState (Fin 4) 2 Unit Unit)
    (hr : ∀ i,0≤ mindTrace s i ()) (i : Fin 4) :
    probeSupport s i=probeInput i*(1+epsilon*magnitudeSum s i)+tiny*mindTrace s i () := by
  have hu : 0≤ probeInput i := by fin_cases i <;> norm_num [probeInput]
  have hn : 0≤ probeInput i*(1+epsilon*magnitudeSum s i)+tiny*mindTrace s i () := by
    have hm := (magnitudeSum_bounds s i).1
    have := epsilon_pos
    have := tiny_pos
    exact add_nonneg (mul_nonneg hu (by positivity)) (mul_nonneg tiny_pos.le (hr i))
  change max (drive (probeInput i) 0 (mindValue (heldState s 0) i)+
    mind.residue (mindTrace (heldState s 0) i)+
      ∑ j, mindRelation (heldState s 0) i j*mindActivity (heldState s 0) j) 0=_
  rw [(writers (mindTrace (heldState s 0) i) 0).2.1]
  simp only [drive,valueFactor,magnitudeSum,heldState,mindValue,mindTrace,mindRelation,
    mindActivity,Pi.zero_apply,mul_zero,add_zero,Finset.sum_const_zero]
  exact max_eq_left hn

theorem supports (s : MindState (Fin 4) 2 Unit Unit) (hr : ∀ i,0≤ mindTrace s i ()) :
    ownSupport s=(4/3)*(1+epsilon*magnitudeSum s 0)+tiny*mindTrace s 0 () ∧
    otherSupport s=2+epsilon*magnitudeSum s 3+
      tiny*(mindTrace s 1 ()+mindTrace s 2 ()+mindTrace s 3 ()) := by
  constructor
  · rw [ownSupport,probe_support_eq s hr]; norm_num [probeInput]
  · simp only [otherSupport,probe_support_eq s hr]
    norm_num [probeInput]
    ring

theorem support_bounds (s : MindState (Fin 4) 2 Unit Unit)
    (hr : ∀ i,0≤ mindTrace s i () ∧ mindTrace s i ()≤1) :
    1≤ ownSupport s ∧ 1≤ otherSupport s ∧ otherSupport s≤3 := by
  rw [(supports s (fun i ↦ (hr i).1)).1,(supports s (fun i ↦ (hr i).1)).2]
  have h0 := magnitudeSum_bounds s 0
  have h3 := magnitudeSum_bounds s 3
  norm_num [epsilon,tiny,tinyQ]
  constructor
  · nlinarith [(hr 0).1]
  constructor
  · nlinarith [(hr 1).1,(hr 2).1,(hr 3).1]
  · nlinarith [(hr 1).2,(hr 2).2,(hr 3).2]

theorem probe_target_eq (s : MindState (Fin 4) 2 Unit Unit)
    (hr : ∀ i,0≤ mindTrace s i () ∧ mindTrace s i ()≤1) :
    normalizedTarget 1 (1/10) (probeSupport s) 0=
      ownSupport s/(otherSupport s+ownSupport s)-1/10 := by
  have hb := support_bounds s hr
  have hd : 0< otherSupport s+ownSupport s := by linarith [hb.1,hb.2.1]
  have hshare : 1/10< ownSupport s/(otherSupport s+ownSupport s) := by
    apply (lt_div_iff₀ hd).mpr
    linarith [hb.1,hb.2.2]
  have hp : pool 1 (probeSupport s)=otherSupport s+ownSupport s := by
    norm_num [pool,otherSupport,ownSupport,Fin.sum_univ_succ]
    ring
  change max (ownSupport s/pool 1 (probeSupport s)-1/10) 0=_
  rw [hp,max_eq_left (by linarith)]

theorem initial_supports (success candidate : Bool) :
    ownSupport (start success candidate).val=4/3+(if candidate then tiny else 0) ∧
    otherSupport (start success candidate).val=2+(if candidate then 0 else tiny) := by
  have hs := supports (start success candidate).val
    (fun i ↦ (start success candidate).property.2 i ())
  have hm (i : Fin 4) : magnitudeSum (start success candidate).val i=0 := by
    norm_num [magnitudeSum,Saturation.magnitude,Saturation.ratio]
  simp only [hm,mul_zero,add_zero,mul_one,start_r] at hs
  cases candidate <;> norm_num [credited] at hs ⊢ <;> exact hs

variable {Ω : Type*} [MeasurableSpace Ω]
variable (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (success candidate : Bool) (ω : Ω)
local notation "E" => experiment B hB success candidate
local notation "G" => StateExperiment.supportHistory (experiment B hB success candidate) ω

/-- Both strict signs come from native credit histories. Success/failure
is fixed while the candidate/context carrying credit varies. -/
theorem aspiration_direction
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
  (hnoise : ∀ t : ℝ≥0, t≤1/100 → ∀ c, |(G).driver t c|< allowance)
    :
    if candidate then probeAspiration ((G).state (1/100))< probeAspiration (start success
      candidate).val
    else probeAspiration (start success candidate).val< probeAspiration ((G).state (1/100)) := by
  let s := (G).state (1/100)
  let s0 := (start success candidate).val
  have hr : ∀ i,0≤ mindTrace s i () ∧ mindTrace s i ()≤1 :=
    fun i ↦ (run_box B hB success candidate ω hω hnoise (1/100) (by norm_num)).1.2.1 i ()
  have hr0 : ∀ i,0≤ mindTrace s0 i () ∧ mindTrace s0 i ()≤1 :=
    fun i ↦ ⟨(start success candidate).property.2 i (), (start_bounds success candidate).2 i ()⟩
  have hs := supports s (fun i ↦ (hr i).1)
  have hs0 := initial_supports success candidate
  have hm := magnitude_credit B hB success candidate ω hω hnoise
  have hb := support_bounds s hr
  have hb0 := support_bounds s0 hr0
  have hd : 0< otherSupport s+ownSupport s := by linarith [hb.1,hb.2.1]
  have hd0 : 0< otherSupport s0+ownSupport s0 := by linarith [hb0.1,hb0.2.1]
  have he : 0<1-Real.exp (-(1:ℝ)) := by linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(1:ℝ)<0)]
  change (if candidate then probeAspiration s< probeAspiration s0
    else probeAspiration s0< probeAspiration s)
  simp only [probeAspiration,probe_target_eq s hr,probe_target_eq s0 hr0]
  cases candidate
  · simp only [Bool.false_eq_true,ite_false] at *
    have hcomp : 8/100000≤ magnitudeSum s 3 := hm.1
    have hown : magnitudeSum s 0≤1/40000 := hm.2 0 (by decide)
    have hj : ownSupport s≤(4/3)*(1+epsilon/40000)+tiny := by
      rw [hs.1]; have := epsilon_pos; have := tiny_pos
      nlinarith [(hr 0).2]
    have hp : 2+epsilon*(8/100000)≤ otherSupport s := by
      rw [hs.2]; have := epsilon_pos; have := tiny_pos
      nlinarith [(hr 1).1,(hr 2).1,(hr 3).1]
    have hratio : ownSupport s/(otherSupport s+ownSupport s)<
        ownSupport s0/(otherSupport s0+ownSupport s0) := by
      apply (div_lt_div_iff₀ hd hd0).mpr
      change ownSupport s*(otherSupport (start success false).val+ownSupport (start success
        false).val)<
        ownSupport (start success false).val*(otherSupport s+ownSupport s)
      rw [hs0.1,hs0.2]
      norm_num [epsilon,tiny,tinyQ] at hj hp ⊢
      nlinarith
    nlinarith [mul_pos he (sub_pos.mpr hratio)]
  · simp only [ite_true] at *
    have hown : 8/100000≤ magnitudeSum s 0 := hm.1
    have hcomp : magnitudeSum s 3≤1/40000 := hm.2 3 (by decide)
    have hj : (4/3)*(1+epsilon*(8/100000))≤ ownSupport s := by
      rw [hs.1]; have := epsilon_pos; have := tiny_pos
      nlinarith [(hr 0).1]
    have hp : otherSupport s≤2+epsilon/40000+3*tiny := by
      rw [hs.2]; have := epsilon_pos; have := tiny_pos
      nlinarith [(hr 1).2,(hr 2).2,(hr 3).2]
    have hratio : ownSupport s0/(otherSupport s0+ownSupport s0)<
        ownSupport s/(otherSupport s+ownSupport s) := by
      apply (div_lt_div_iff₀ hd0 hd).mpr
      change ownSupport (start success true).val*(otherSupport s+ownSupport s)<
        ownSupport s*(otherSupport (start success true).val+ownSupport (start success true).val)
      rw [hs0.1,hs0.2]
      norm_num [epsilon,tiny,tinyQ] at hj hp ⊢
      nlinarith
    nlinarith [mul_pos he (sub_pos.mpr hratio)]

end
end MindFormal.InspectionTiming.Credit
