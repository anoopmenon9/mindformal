import MindFormal.Equations.NativeRecursion

set_option linter.style.header false

namespace MindFormal.A695LogicPaper.ClockTransport
noncomputable section
open Set

variable {N : ℕ} {g f : ℝ → Fin N → ℝ} {r H ρ : ℝ}

/-- Both native first-hit searches transport by the same positive
physical clock, with ties, fixed priority and deferral retained. -/
def search (S : NativeSearch g f r H) (γ : ℝ) (hγ : 0 < γ) :
    NativeSearch (fun t ↦ g (γ*t)) (fun t ↦ f (γ*t)) (r/γ) (H/γ) where
  continuous_guard i := (S.continuous_guard i).comp
    (continuous_const.mul continuous_id).continuousOn (fun t ht ↦
      ⟨by simpa only [mul_comm] using (div_le_iff₀ hγ).mp ht.1,
        by simpa only [mul_comm] using (le_div_iff₀ hγ).mp ht.2⟩)
  event := S.event.map (fun p ↦ (p.1/γ,p.2))
  attained := by
    intro t i he
    obtain ⟨⟨u,j⟩,hu,he⟩ := Option.map_eq_some_iff.mp he
    cases he
    obtain ⟨hr,hH,hq⟩ := S.attained u j hu
    exact ⟨div_le_div_of_nonneg_right hr hγ.le,div_le_div_of_nonneg_right hH hγ.le,
      by simpa only [mul_div_cancel₀ _ hγ.ne'] using hq⟩
  earliest := by
    intro t i he s hrs hst j
    obtain ⟨⟨u,k⟩,hu,he⟩ := Option.map_eq_some_iff.mp he
    have ht : u/γ=t := congrArg Prod.fst he
    apply S.earliest u k hu (γ*s)
    · simpa only [mul_comm] using (div_le_iff₀ hγ).mp hrs
    · rw [← ht] at hst
      simpa only [mul_comm] using (lt_div_iff₀ hγ).mp hst
  maximal := by
    intro t i he j hj
    obtain ⟨⟨u,k⟩,hu,he⟩ := Option.map_eq_some_iff.mp he
    cases he
    simpa only [mul_div_cancel₀ _ hγ.ne'] using
      S.maximal u k hu j (by simpa only [mul_div_cancel₀ _ hγ.ne'] using hj)
  priority := by
    intro t i he j hj hv
    obtain ⟨⟨u,k⟩,hu,he⟩ := Option.map_eq_some_iff.mp he
    cases he
    exact S.priority u k hu j
      (by simpa only [mul_div_cancel₀ _ hγ.ne'] using hj)
      (by simpa only [mul_div_cancel₀ _ hγ.ne'] using hv)
  deferred := by
    intro he t ht j
    exact S.deferred (Option.map_eq_none_iff.mp he) (γ*t)
      ⟨by simpa only [mul_comm] using (div_le_iff₀ hγ).mp ht.1,
        by simpa only [mul_comm] using (le_div_iff₀ hγ).mp ht.2⟩ j

/-- Every successive release changes with the actual previous event,
including both distinct refractory clocks. -/
def schedule (S : NativeSchedule g f H ρ) (γ : ℝ) (hγ : 0 < γ) :
    NativeSchedule (fun t ↦ g (γ*t)) (fun t ↦ f (γ*t)) (H/γ) (ρ/γ) where
  positive_pause := div_pos S.positive_pause hγ
  release k := S.release k/γ
  initial_release := by rw [S.initial_release,zero_div]
  search k := search (S.search k) γ hγ
  next_release := by
    intro k t i he
    obtain ⟨⟨u,j⟩,hu,he⟩ := Option.map_eq_some_iff.mp he
    have ht : u/γ=t := congrArg Prod.fst he
    rw [S.next_release k u j hu,add_div,ht]
  terminal := by
    intro k he
    change (S.search (k+1)).event.map (fun p ↦ (p.1/γ,p.2))=none
    rw [S.terminal k (Option.map_eq_none_iff.mp he)]
    rfl

/-- The event map is injective, including absence; no label is selected
as an extra hypothesis. -/
theorem search_event (S : NativeSearch g f r H) (γ : ℝ) (hγ : 0 < γ)
    (t : ℝ) (i : Fin N) :
    (search S γ hγ).event=some (t/γ,i) ↔ S.event=some (t,i) := by
  simp only [search,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨u,j⟩,hu,he⟩
    have ht : u=t := (div_left_inj' hγ.ne').mp (congrArg Prod.fst he)
    have hi : j=i := congrArg Prod.snd he
    simpa only [ht,hi] using hu
  · intro he
    exact ⟨(t,i),he,rfl⟩

/-- The entire half-open focus pulse is transported, including its
right-open release endpoint. -/
theorem pulse (S : NativeSchedule g f H ρ) (γ : ℝ) (hγ : 0 < γ)
    (t : ℝ) (i : Fin N) :
    nativeFocusPulse (schedule S γ hγ) t i=nativeFocusPulse S (γ*t) i := by
  classical
  simp only [nativeFocusPulse]
  congr 1
  apply propext
  constructor
  · rintro ⟨k,s,hs,hst,hts⟩
    obtain ⟨⟨u,j⟩,hu,he⟩ := Option.map_eq_some_iff.mp hs
    have ht : u/γ=s := congrArg Prod.fst he
    have hi : j=i := congrArg Prod.snd he
    refine ⟨k,u,by simpa only [hi] using hu,?_,?_⟩
    · rw [← ht] at hst
      simpa only [mul_comm] using (div_le_iff₀ hγ).mp hst
    · rw [← ht,← add_div] at hts
      simpa only [mul_comm] using (lt_div_iff₀ hγ).mp hts
  · rintro ⟨k,s,hs,hst,hts⟩
    refine ⟨k,s/γ,?_,?_,?_⟩
    · exact (search_event (S.search k) γ hγ s i).mpr hs
    · exact (div_le_iff₀ hγ).mpr (by simpa only [mul_comm] using hst)
    · rw [← add_div]
      exact (lt_div_iff₀ hγ).mpr (by simpa only [mul_comm] using hts)

end
end MindFormal.A695LogicPaper.ClockTransport
