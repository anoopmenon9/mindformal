import MindFormal.Run.RetellingSeparation.ActivityLead
import MindFormal.Run.RestartedActivity
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A target lead proved before a native release controls its continuous state
at that release. The release's own target and selection are not hypotheses. -/
theorem activity_lead_endpoint (R : PhysicalGlobalData N n T Λ) (i j : Fin N)
    {a H c b : ℝ} (ha : 0 ≤ a) (haH : a < H)
    (hstart : -1 ≤ mindActivity (R.state 0) i - mindActivity (R.state 0) j)
    (hb : ∀ u ∈ Icc 0 H, ∀ k, |R.driver u.toNNReal (.inr (.inl k))| ≤ b)
    (hlead : ∀ u ∈ Ico a H, c ≤ R.target i u - R.target j u) :
    c-(1+c)*Real.exp (-R.data.activity.ν*(H-a))-4*b ≤ 
      mindActivity (R.state H) i-mindActivity (R.state H) j := by
  have hp : Ioo a H ⊆ {t | c-(1+c)*Real.exp (-R.data.activity.ν*(t-a))-4*b ≤ 
      mindActivity (R.state t) i-mindActivity (R.state t) j} := by
    intro t ht
    apply activity_lead_after R i j ha ht.1 hstart
    · intro u hu k
      exact hb u ⟨hu.1,hu.2.trans ht.2.le⟩ k
    · intro u hu
      exact hlead u ⟨hu.1,hu.2.trans_lt ht.2⟩
  have hc : IsClosed {t | c-(1+c)*Real.exp (-R.data.activity.ν*(t-a))-4*b ≤ 
      mindActivity (R.state t) i-mindActivity (R.state t) j} := by
    apply isClosed_le
    · fun_prop
    · unfold mindActivity
      fun_prop
  have hh := closure_minimal hp hc
  rw [closure_Ioo haH.ne] at hh
  exact hh ⟨haH.le,le_rfl⟩

/-- The analogous absolute floor, with the original increment allowance after
the cut. It is valid without any reset of the incoming activity. -/
theorem activity_floor_endpoint (R : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a H lo b : ℝ} (ha : 0 ≤ a) (haH : a < H) (hlo : 0 ≤ lo) (hl1 : lo ≤ 1)
    (hb0 : 0 ≤ b)
    (hb : ∀ u ∈ Icc 0 H, |R.driver u.toNNReal (.inr (.inl i))| ≤ b)
    (hfloor : ∀ u ∈ Ico a H, lo ≤ R.target i u) :
    lo-lo*Real.exp (-R.data.activity.ν*(H-a))-4*b ≤ mindActivity (R.state H) i := by
  have hp : Ioo a H ⊆ {t | lo-lo*Real.exp (-R.data.activity.ν*(t-a))-4*b ≤ 
      mindActivity (R.state t) i} := by
    intro t ht
    have hh := R.activity_from_bounds i ha ht.1.le hlo (by norm_num : (0 : ℝ) ≤ 1) hl1
      (b:=2*b) (by positivity) (by
        intro u hu
        exact ⟨hfloor u ⟨hu.1.le,hu.2.trans_lt ht.2⟩,
          by linarith [(R.target_bounds i u).2,R.data.activity.g_pos]⟩) (by
        intro u hu
        exact (abs_sub _ _).trans (by
          linarith [hb u ⟨ha.trans hu.1,hu.2.trans ht.2.le⟩,hb a ⟨ha,haH.le⟩]))
    have hx0 := (R.realPath a).property.1 i
    change 0 ≤ mindActivity (R.state a) i at hx0
    have hm := mul_nonneg hx0 (Real.exp_pos (-R.data.activity.ν*(t-a))).le
    unfold referenceActivity at hh
    change lo-lo*Real.exp (-R.data.activity.ν*(t-a))-4*b ≤ mindActivity (R.state t) i
    nlinarith [hh.1]
  have hc : IsClosed {t | lo-lo*Real.exp (-R.data.activity.ν*(t-a))-4*b ≤ 
      mindActivity (R.state t) i} := by
    apply isClosed_le
    · fun_prop
    · unfold mindActivity
      fun_prop
  have hh := closure_minimal hp hc
  rw [closure_Ioo haH.ne] at hh
  exact hh ⟨haH.le,le_rfl⟩

end
end MindFormal.RetellingSeparation
