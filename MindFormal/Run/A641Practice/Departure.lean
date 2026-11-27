import MindFormal.Run.A641Practice.FiniteActivity

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- AS4.3's complete finite enclosure. These bounds are on the one
actual native history; all writers, pulses, rival inputs and returns
continue. The inverse is supplied only on its attained range. -/
structure DepartureEnclosure (G : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ)
    (z ρ ell U UI Q₀ X bar noise H : ℝ) where
  requirement : RequiredRaw G.data.transform G.data.activity.g z Q₀
  horizon : 0 ≤ H
  rate : 0 < G.data.rate l
  weight : 0 < ρ
  lower_activity : 0 < ell
  level : 0 < z
  level_range : z < 1-G.data.activity.g
  noise_nonnegative : 0 ≤ noise
  below_bar : z < bar-2*noise
  above_bar : bar-2*noise < X
  debt_positive : 0 < UI-requirement.raw
  debt_below_capacity : UI-requirement.raw < ρ*ell
  residue : ∀ r, G.data.residue r= -ρ*r l
  trace_zero : mindTrace (G.state 0) i l=0
  activity : ∀ s ∈ Icc 0 H, ell ≤ G.x s i ∧ G.x s i ≤ U
  rest : ∀ s ∈ Icc 0 H, restInput G.data (G.input s) (G.pulse s) (G.state s) i ≤ UI
  rivals : ∀ s ∈ Icc 0 H, Q₀ ≤ rivalPool G.data (G.input s) (G.pulse s) (G.state s) i
  entering : G.x (chargeTime (G.data.rate l) (UI-requirement.raw) (ρ*ell)) i ≤ X
  innovation : ∀ s ∈ Icc (chargeTime (G.data.rate l) (UI-requirement.raw) (ρ*ell)) H,
    |G.driver s.toNNReal (.inr (.inl i))-
      G.driver (chargeTime (G.data.rate l) (UI-requirement.raw) (ρ*ell)).toNNReal (.inr (.inl i))| ≤ noise

namespace DepartureEnclosure
variable {G : PhysicalGlobalData N n T Λ} {i : Fin N} {l : Λ}
  {z ρ ell U UI Q₀ X bar noise H : ℝ}
  (Q : DepartureEnclosure G i l z ρ ell U UI Q₀ X bar noise H)

def charge : ℝ := chargeTime (G.data.rate l) (UI-Q.requirement.raw) (ρ*ell)
def exit : ℝ := Q.charge+departureTime G.data.activity.ν z X (bar-2*noise)

theorem charge_positive : 0 < Q.charge :=
  (charge_time Q.rate Q.debt_positive Q.debt_below_capacity).1

theorem target_cap {s : ℝ} (hs : s ∈ Icc Q.charge H) : G.target i s ≤ z := by
  have hs₀ : 0 ≤ s := Q.charge_positive.le.trans hs.1
  have ht := (actual_trace_enclosure G i l hs₀ Q.rate.le
    (fun u hu ↦ Q.activity u ⟨hu.1,hu.2.trans hs.2⟩)).1
  rw [Q.trace_zero,mul_zero,zero_add] at ht
  have hc := (charge_time Q.rate Q.debt_positive Q.debt_below_capacity).2
  change Real.exp (-G.data.rate l*Q.charge)=1-(UI-Q.requirement.raw)/(ρ*ell) at hc
  have he : Real.exp (-G.data.rate l*s) ≤ Real.exp (-G.data.rate l*Q.charge) :=
    Real.exp_le_exp.mpr (by nlinarith [hs.1,Q.rate])
  have hcapacity : ρ*ell*(1-Real.exp (-G.data.rate l*Q.charge))=UI-Q.requirement.raw := by
    rw [hc]
    field_simp [Q.weight.ne',Q.lower_activity.ne']
    ring
  have h₁ := mul_le_mul_of_nonneg_left ht Q.weight.le
  have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) (mul_pos Q.weight Q.lower_activity).le
  have hdebt : UI-Q.requirement.raw ≤ ρ*mindTrace (G.state s) i l := by
    nlinarith only [h₁,h₂,hcapacity]
  apply target_upper_from_raw G.data (G.input s) (G.pulse s) (G.state s) i
    Q.level Q.level_range Q.requirement (Q.rivals s ⟨hs₀,hs.2⟩)
  rw [Q.residue]
  linarith [Q.rest s ⟨hs₀,hs.2⟩]

theorem departure {t : ℝ} (ht : t ∈ Icc Q.exit H) :
    G.x t i ≤ bar ∧ (Q.exit < t → G.x t i < bar) := by
  have hd := departure_curve G.data.activity.ν_pos Q.below_bar Q.above_bar
  have hct : Q.charge ≤ t := by have := ht.1; dsimp only [exit] at this; linarith [hd.1]
  have hb := G.activity_from_bounds i Q.charge_positive.le hct (by norm_num) Q.level.le
    Q.level.le Q.noise_nonnegative
    (fun s hs ↦ ⟨(G.target_bounds i s).1,Q.target_cap ⟨hs.1.le,hs.2.trans ht.2⟩⟩)
    (fun s hs ↦ Q.innovation s ⟨hs.1,hs.2.trans ht.2⟩)
  have hstart := referenceActivity_start_mono (ν:=G.data.activity.ν) (c:=z) (t:=t-Q.charge) Q.entering
  have hup : G.x t i ≤ referenceActivity G.data.activity.ν z X (t-Q.charge)+2*noise :=
    hb.2.trans (by simpa only [PhysicalGlobalData.x,charge,add_comm] using add_le_add_left hstart (2*noise))
  have hlate : Q.exit < t → G.x t i < bar := by
    intro hl
    have hh : departureTime G.data.activity.ν z X (bar-2*noise) < t-Q.charge := by
      dsimp only [exit] at hl
      linarith
    linarith [hd.2.2 (t-Q.charge) hh]
  refine ⟨?_,hlate⟩
  rcases ht.1.eq_or_lt with heq|hlt
  · have hh : t-Q.charge=departureTime G.data.activity.ν z X (bar-2*noise) := by
      dsimp only [exit] at heq
      linarith
    rw [hh,hd.2.1] at hup
    linarith
  · exact (hlate hlt).le

end DepartureEnclosure

/-- Complete target/noise bounds over a finite window of the same
native continuation. The original driver and ordinary activity floor
are retained by `activity_from_bounds`. -/
structure ActivityWindow (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    (a H lo hi noise : ℝ) : Prop where
  start : 0 ≤ a
  duration : a ≤ H
  low_nonnegative : 0 ≤ lo
  high_nonnegative : 0 ≤ hi
  ordered : lo ≤ hi
  noise_nonnegative : 0 ≤ noise
  target : ∀ s ∈ Ioc a H, lo ≤ G.target i s ∧ G.target i s ≤ hi
  innovation : ∀ s ∈ Icc a H,
    |G.driver s.toNNReal (.inr (.inl i))-G.driver a.toNNReal (.inr (.inl i))| ≤ noise

namespace ActivityWindow
variable {G : PhysicalGlobalData N n T Λ} {i : Fin N} {a H lo hi noise : ℝ}
  (Q : ActivityWindow G i a H lo hi noise)
include Q

theorem bounds {t : ℝ} (ht : t ∈ Icc a H) :
    referenceActivity G.data.activity.ν lo (G.x a i) (t-a)-2*noise ≤ G.x t i ∧
    G.x t i ≤ referenceActivity G.data.activity.ν hi (G.x a i) (t-a)+2*noise :=
  G.activity_from_bounds i Q.start ht.1 Q.low_nonnegative Q.high_nonnegative Q.ordered Q.noise_nonnegative
    (fun s hs ↦ Q.target s ⟨hs.1,hs.2.trans ht.2⟩)
    (fun s hs ↦ Q.innovation s ⟨hs.1,hs.2.trans ht.2⟩)

theorem return_by {bar : ℝ} (hH : a < H)
    (hneed : deadlineTarget G.data.activity.ν (H-a) (G.x a i) (bar+2*noise) ≤ lo) :
    bar ≤ G.x H i := by
  have hh := ((deadline_target G.data.activity.ν_pos (sub_pos.mpr hH)).2 lo).mpr hneed
  have he := (Q.bounds ⟨Q.duration,le_rfl⟩).1
  linarith

theorem no_hit {bar : ℝ} (hstart : G.x a i+2*noise < bar)
    (hend : referenceActivity G.data.activity.ν hi (G.x a i) (H-a)+2*noise < bar) :
    ∀ t ∈ Icc a H, G.x t i < bar := by
  intro t ht
  have he₀ : Real.exp (-G.data.activity.ν*(t-a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [ht.1,G.data.activity.ν_pos])
  have heH : Real.exp (-G.data.activity.ν*(H-a)) ≤ Real.exp (-G.data.activity.ν*(t-a)) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.2,G.data.activity.ν_pos])
  have hb := (Q.bounds ht).2
  by_cases hx : G.x a i ≤ hi
  · have hm := mul_le_mul_of_nonpos_left heH (sub_nonpos.mpr hx)
    dsimp only [referenceActivity] at hb hend
    linarith
  · have hm := mul_le_mul_of_nonneg_left he₀ (sub_nonneg.mpr (le_of_not_ge hx))
    dsimp only [referenceActivity] at hb
    linarith

end ActivityWindow
end
end MindFormal.A641Practice
