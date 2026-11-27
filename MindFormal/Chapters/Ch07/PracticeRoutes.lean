import MindFormal.Chapters.Ch07.HeldPracticeRace
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! LI2.3 on the full existing native search, including every third route
and native priority. The held new-route curve is derived from I. -/
namespace MindFormal.PracticeRoutes
noncomputable section
open Set
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Raw no-third-winner condition, permitting qualified third-route ties. -/
def third (G : PhysicalGlobalData N n T Λ) (old fresh : Fin N) (t : ℝ) : Prop :=
  ∀ j, j≠old → j≠fresh → G.reads.outputs j=true →
    G.reads.actionBar ≤ PracticeSequence.score G t j →
    (G.reads.actionBar ≤ PracticeSequence.score G t old ∧
      PracticeSequence.score G t j ≤ PracticeSequence.score G t old ∧
      (PracticeSequence.score G t j=PracticeSequence.score G t old → old≤j)) ∨
    (G.reads.actionBar ≤ PracticeSequence.score G t fresh ∧
      PracticeSequence.score G t j ≤ PracticeSequence.score G t fresh ∧
      (PracticeSequence.score G t j=PracticeSequence.score G t fresh → fresh≤j))

theorem select (G : PhysicalGlobalData N n T Λ) (H : ℝ) (winner other : Fin N)
    {t : ℝ} (ht : t ∈ Icc 0 H) (hw : G.reads.outputs winner=true)
    (hvalue : PracticeSequence.score G t winner=G.reads.actionBar)
    (hother : PracticeSequence.score G t other ≤ G.reads.actionBar)
    (hpriority : PracticeSequence.score G t other=G.reads.actionBar → winner≤other)
    (before : ∀ s ∈ Ico 0 t, PracticeSequence.score G s winner<G.reads.actionBar ∧
      PracticeSequence.score G s other<G.reads.actionBar)
    (no_third : ∀ s ∈ Icc 0 t, third G winner other s) :
    ((G.native H false).search 0).event=some (t,winner) := by
  apply (native_event_iff _ winner).mpr
  refine ⟨by simpa only [(G.native H false).initial_release] using ht.1,ht.2,?_,?_,?_,?_⟩
  · rw [PracticeSequence.guard_eq,ite_eq_left hw,hvalue];simp
  · intro s hs hst j
    have hs0 : 0 ≤ s := by simpa only [(G.native H false).initial_release] using hs
    rw [PracticeSequence.guard_eq]
    split_ifs with ho
    · by_cases hj : j=winner
      · subst j; linarith [(before s ⟨hs0,hst⟩).1]
      by_cases hj' : j=other
      · subst j; linarith [(before s ⟨hs0,hst⟩).2]
      have hneg : PracticeSequence.score G s j < G.reads.actionBar := by
        by_contra hn
        rcases no_third s ⟨hs0,hst.le⟩ j hj hj' ho (le_of_not_gt hn) with h|h
        · linarith [(before s ⟨hs0,hst⟩).1,h.1]
        · linarith [(before s ⟨hs0,hst⟩).2,h.1]
      linarith
    · norm_num
  · intro j hj
    have ho : G.reads.outputs j=true := by
      by_contra hn
      rw [PracticeSequence.guard_eq,ite_eq_right hn] at hj
      norm_num at hj
    rw [PracticeSequence.guard_eq,ite_eq_left ho] at hj
    change PracticeSequence.score G t j ≤ PracticeSequence.score G t winner
    by_cases hjw : j=winner
    · subst j;exact le_rfl
    by_cases hjo : j=other
    · subst j;linarith
    rcases no_third t ⟨ht.1,le_rfl⟩ j hjw hjo ho (by linarith) with h|h
    · exact h.2.1
    · exact h.2.1.trans (by linarith)
  · intro j hj heq
    have ho : G.reads.outputs j=true := by
      by_contra hn
      rw [PracticeSequence.guard_eq,ite_eq_right hn] at hj
      norm_num at hj
    rw [PracticeSequence.guard_eq,ite_eq_left ho] at hj
    change PracticeSequence.score G t j=PracticeSequence.score G t winner at heq
    by_cases hjw : j=winner
    · subst j;exact le_rfl
    by_cases hjo : j=other
    · subst j;exact hpriority (heq.trans hvalue)
    rcases no_third t ⟨ht.1,le_rfl⟩ j hjw hjo ho (by linarith) with h|h
    · exact h.2.2 heq
    · have he : PracticeSequence.score G t other=G.reads.actionBar := by linarith [h.2.1]
      exact (hpriority he).trans (h.2.2 (by linarith))

theorem two_routes {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : ℝ → LearningReference d H) (G : ℝ → PhysicalGlobalData N n T Λ) (old fresh : Fin N)
    {V Gload g omega limit delta gamma Dold : ℝ}
    (hn : 0 < d.activity.ν) (hG : 0 < Gload) (hg : 0 ≤ g)
    (hchi : 0 < omega-V) (hd : 0 < delta) (hgamma : 0 < gamma)
    (hD : 0 < Dold) (hH : Dold ≤ H) (hpriority : old≤fresh)
    (hbranch : g+(omega-V)/(1-Real.exp (-d.activity.ν*Dold)) < 1)
    (hbelow : limit-delta < PracticeThresholds.required Gload g
      ((omega-V)/(1-Real.exp (-d.activity.ν*Dold))))
    (habove : PracticeThresholds.required Gload g
      ((omega-V)/(1-Real.exp (-d.activity.ν*Dold))) < limit)
    (hbar : ∀ k ∈ Ici (0:ℝ), (G k).reads.actionBar=omega)
    (hout : ∀ k ∈ Ici (0:ℝ), (G k).reads.outputs old=true ∧ (G k).reads.outputs fresh=true)
    (path : ∀ k ∈ Ici (0:ℝ), ∀ t ∈ Icc 0 (H:ℝ), (G k).realPath t=(R k).realPath t)
    (read : ∀ k ∈ Ici (0:ℝ), ∀ s : PhysicalState N n T Λ,
      (G k).reads.scores false s fresh=mindActivity s.val fresh+V)
    (initial : ∀ k ∈ Ici (0:ℝ), mindActivity ((R k).realPath 0).val fresh=0)
    (held : ∀ k ∈ Ici (0:ℝ), ∀ s ∈ Ioc 0 (H:ℝ), (R k).target fresh s=
      PracticeThresholds.target (limit-delta*Real.exp (-gamma*k)) Gload g)
    (old_at : ∀ k ∈ Ici (0:ℝ), PracticeSequence.score (G k) Dold old=omega)
    (old_before : ∀ k ∈ Ici (0:ℝ), ∀ t ∈ Ico 0 Dold, PracticeSequence.score (G k) t old<omega)
    (no_third : ∀ k ∈ Ici (0:ℝ), ∀ t ∈ Icc 0 Dold, third (G k) old fresh t) :
    let star := PracticeThresholds.required Gload g ((omega-V)/(1-Real.exp (-d.activity.ν*Dold)))
    let cut := (1/gamma)*Real.log (delta/(limit-star))
    0 < cut ∧
    (∀ k ∈ Ici (0:ℝ), k ≤ cut → (((G k).native H false).search 0).event=some (Dold,old)) ∧
    (∀ k ∈ Ici (0:ℝ), cut < k → ∃ t ∈ Ico 0 Dold,
      (((G k).native H false).search 0).event=some (t,fresh)) ∧
    (∀ k : ℕ, cut < (k:ℝ) ↔ Nat.floor cut+1 ≤ k) := by
  intro star cut
  have hgam : 0 < 1-Real.exp (-d.activity.ν*Dold) := by
    have h := Real.exp_lt_one_iff.mpr (show -d.activity.ν*Dold < 0 by nlinarith)
    linarith
  have hcut : 0 < cut := by
    apply mul_pos (div_pos zero_lt_one hgamma)
    exact Real.log_pos ((one_lt_div (by linarith : 0 < limit-star)).mpr (by linarith))
  have curve k (hk : k ∈ Ici (0:ℝ)) := HeldPracticeRace.query_curve (R k) (G k) fresh
    (path k hk) (read k hk) (initial k hk) (held k hk)
  have condition k : omega ≤ V+(1-Real.exp (-d.activity.ν*Dold))*
      PracticeThresholds.target (limit-delta*Real.exp (-gamma*k)) Gload g ↔ cut≤k := by
    have h := (PracticeThresholds.learned_crossing (N := k) hd hgamma habove).1
    rw [← h,← PracticeThresholds.query_threshold hG hg hgam hchi hbranch]
    constructor <;> intro h <;> linarith
  have strict_condition k : omega < V+(1-Real.exp (-d.activity.ν*Dold))*
      PracticeThresholds.target (limit-delta*Real.exp (-gamma*k)) Gload g ↔ cut<k := by
    have h := (PracticeThresholds.learned_crossing (N := k) hd hgamma habove).2
    rw [← h,← PracticeThresholds.raw_strict hG hg (div_pos hchi hgam) hbranch]
    rw [div_lt_iff₀ hgam]
    constructor <;> intro h <;> nlinarith
  have new_mono k : Monotone (fun t ↦ V+(1-Real.exp (-d.activity.ν*t))*
      PracticeThresholds.target (limit-delta*Real.exp (-gamma*k)) Gload g) := by
    intro a b hab
    have he := Real.exp_le_exp.mpr (show -d.activity.ν*b ≤ -d.activity.ν*a by nlinarith)
    have ht : 0 ≤ PracticeThresholds.target (limit-delta*Real.exp (-gamma*k)) Gload g := le_max_right _ _
    nlinarith
  refine ⟨hcut,fun k hk hkc ↦ ?_,fun k hk hck ↦ ?_,fun k ↦ ?_⟩
  · have hle : PracticeSequence.score (G k) Dold fresh ≤ omega := by
      rw [curve k hk Dold ⟨hD.le,hH⟩]
      exact le_of_not_gt (fun h ↦ not_lt_of_ge hkc ((strict_condition k).mp h))
    have hbefore : ∀ s ∈ Ico 0 Dold, PracticeSequence.score (G k) s fresh<omega := by
      intro s hs
      rw [curve k hk s ⟨hs.1,hs.2.le.trans hH⟩]
      by_cases hT : 0 < PracticeThresholds.target (limit-delta*Real.exp (-gamma*k)) Gload g
      · have he := Real.exp_lt_exp.mpr (show -d.activity.ν*Dold < -d.activity.ν*s by nlinarith [hs.2])
        rw [curve k hk Dold ⟨hD.le,hH⟩] at hle
        nlinarith
      · have ht : PracticeThresholds.target (limit-delta*Real.exp (-gamma*k)) Gload g=0 :=
          le_antisymm (le_of_not_gt hT) (le_max_right _ _)
        rw [ht,mul_zero,add_zero];linarith
    exact select (G k) H old fresh ⟨hD.le,hH⟩ (hout k hk).1
      ((old_at k hk).trans (hbar k hk).symm) (by simpa only [hbar k hk] using hle)
      (fun _ ↦ hpriority) (by
        intro s hs
        simpa only [hbar k hk] using And.intro (old_before k hk s hs) (hbefore s hs))
      (no_third k hk)
  · let Tq := PracticeThresholds.target (limit-delta*Real.exp (-gamma*k)) Gload g
    have hq := (strict_condition k).mpr hck
    have he1 : 1-Real.exp (-d.activity.ν*Dold) ≤ 1 := by linarith [Real.exp_pos (-d.activity.ν*Dold)]
    have hT : omega-V < Tq := by
      have ht : 0 ≤ Tq := le_max_right _ _
      dsimp [Tq] at ht ⊢
      nlinarith
    have lc := (latency_cases hn (show 0 ≤ Tq from (hchi.trans hT).le) le_rfl).2.1
      (by simpa using hchi) hT
    let t := (1/d.activity.ν)*Real.log ((Tq-0)/(Tq-(omega-V)))
    have hat : Tq+(0-Tq)*Real.exp (-d.activity.ν*t)=omega-V := lc.1
    have hnonneg : 0 ≤ t := lc.2.1.le
    have hless : t < Dold := by
      by_contra hn'
      have hm := new_mono k (le_of_not_gt hn')
      dsimp [t,Tq] at hat
      nlinarith
    have hbefore : ∀ s ∈ Ico 0 t, PracticeSequence.score (G k) s fresh<omega := by
      intro s hs
      rw [curve k hk s ⟨hs.1,hs.2.le.trans (hless.le.trans hH)⟩]
      have hb := lc.2.2 s hs.2
      dsimp only [Tq] at hb
      linarith
    refine ⟨t,⟨hnonneg,hless⟩,?_⟩
    apply select (G k) H fresh old ⟨hnonneg,hless.le.trans hH⟩ (hout k hk).2
    · rw [curve k hk t ⟨hnonneg,hless.le.trans hH⟩,hbar k hk]
      dsimp only [Tq] at hat
      linarith
    · rw [hbar k hk]
      exact (old_before k hk t ⟨hnonneg,hless⟩).le
    · intro he
      rw [hbar k hk] at he
      exact False.elim ((old_before k hk t ⟨hnonneg,hless⟩).ne he)
    · intro s hs
      rw [hbar k hk]
      exact ⟨hbefore s hs,old_before k hk s ⟨hs.1,hs.2.trans hless⟩⟩
    · intro s hs j hjf hjo ho hq
      rcases no_third k hk s ⟨hs.1,hs.2.trans hless.le⟩ j hjo hjf ho hq with h|h
      · exact Or.inr h
      · exact Or.inl h
  · rw [← Nat.floor_lt hcut.le, Nat.add_one_le_iff]

end
end MindFormal.PracticeRoutes
