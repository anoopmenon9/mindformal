import MindFormal.Chapters.Ch06.ResponsiveConsequences.PrefixAlgebra
import MindFormal.Equations.NativeComparison
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set

/-- A protected clock estimate uses reference inequalities and read errors.
The released and transverse outcomes are proved by the native first race.
The reference window includes the already paid release displacement. -/
theorem protected_clock {N : ℕ} {guard score refGuard refScore : ℝ → Fin N → ℝ}
    {release H rbar τ δ err Lg Ls C : ℝ}
    (S : NativeSearch guard score release H) (w : Fin N)
    (hr : 0 ≤ release) (hδ : 0 ≤ δ) (he : 0 ≤ err) (hg : 0 ≤ Lg) (_hs : 0 ≤ Ls)
    (release_error : |release-rbar| ≤ δ)
    (error : ∀ t ∈ Icc (0:ℝ) H, ∀ j,
      |guard t j-refGuard t j| ≤ Lg*err ∧ |score t j-refScore t j| ≤ Ls*err)
    (margins :
      (C=0 ∧ ∀ t ∈ Icc (max 0 (rbar-δ)) H, ∀ j, refGuard t j+Lg*err < 0) ∨
      (C=1 ∧ τ=rbar ∧ rbar+δ ≤ H ∧
        (∀ t ∈ Icc (max 0 (rbar-δ)) (rbar+δ), Lg*err ≤ refGuard t w) ∧
        (∀ t ∈ Icc (max 0 (rbar-δ)) (rbar+δ), ∀ j, j ≠ w →
          0 ≤ refGuard t j+Lg*err → refScore t j+Ls*err < refScore t w-Ls*err)) ∨
      (∃ m : ℝ, 0 < m ∧ C=1+2*Lg/m ∧ rbar ≤ τ ∧
        let ε := Lg*err+m*δ/2
        let rad := 2*ε/m
        0 ≤ τ-rad ∧ τ+rad ≤ H ∧
        (∀ t ∈ Ico (max 0 (rbar-δ)) τ, refGuard t w ≤ -m*(τ-t)) ∧
        (∀ t ∈ Icc τ (τ+rad), m*(t-τ) ≤ refGuard t w) ∧
        (∀ t ∈ Ico (max 0 (rbar-δ)) (τ-rad), ∀ j, j ≠ w →
          refGuard t j+ε < 0) ∧
        (∀ t ∈ Icc (τ-rad) (τ+rad), ∀ j, j ≠ w →
          0 ≤ refGuard t j+Lg*err → Lg*err ≤ refGuard t w ∧
            refScore t j+Ls*err < refScore t w-Ls*err))) :
    (C=0 ∧ S.event=none) ∨ ∃ t, S.event=some (t,w) ∧ |t-τ| ≤ C*(δ+err) := by
  have hrl := (abs_le.mp release_error).1
  have hru := (abs_le.mp release_error).2
  have hlower : max 0 (rbar-δ) ≤ release := max_le hr (by linarith)
  rcases margins with hn | hre | htr
  · left
    refine ⟨hn.1,?_⟩
    apply (native_none_iff S).2
    intro t ht j
    have hb := hn.2 t ⟨hlower.trans ht.1,ht.2⟩ j
    have ha := (abs_le.mp (error t ⟨hr.trans ht.1,ht.2⟩ j).1).2
    linarith
  · obtain ⟨rfl,hτ,hH,qual,dom⟩ := hre
    have ht : release ∈ Icc (max 0 (rbar-δ)) (rbar+δ) := ⟨hlower,by linarith⟩
    have hrelH : release ≤ H := ht.2.trans hH
    have hew := error release ⟨hr,hrelH⟩ w
    have hq : 0 ≤ guard release w := by linarith [qual release ht,(abs_le.mp hew.1).1]
    have hev := released_native S w hrelH hq (by
      intro j hj hgj
      have hej := error release ⟨hr,hrelH⟩ j
      have hd := dom release ht j hj (by linarith [(abs_le.mp hej.1).2])
      linarith [(abs_le.mp hej.2).2,(abs_le.mp hew.2).1])
    right
    refine ⟨release,hev,?_⟩
    rw [hτ,one_mul]
    linarith
  · obtain ⟨m,hm,rfl,hbar,hfit,hH,before,after,earlier,dom⟩ := htr
    let ε := Lg*err+m*δ/2
    let rad := 2*ε/m
    have hε : 0 ≤ ε := by dsimp [ε]; nlinarith [mul_nonneg hm.le hδ]
    have hrad : rad=δ+2*Lg*err/m := by dsimp [rad,ε]; field_simp; ring
    have hrelease : release ≤ τ+rad := by
      have he0 : 0 ≤ 2*Lg*err/m := by positivity
      rw [hrad]; linarith
    have result := transverse_native S w hm hε ⟨hrelease,hH⟩ (by
      intro t ht j
      exact (error t ⟨hr.trans ht.1,ht.2⟩ j).1 |>.trans (by
        dsimp [ε]
        nlinarith [mul_nonneg hm.le hδ]))
      (fun t ht ↦ before t ⟨hlower.trans ht.1,ht.2⟩) after
      (fun t ht j hj ↦ earlier t ⟨hlower.trans ht.1,ht.2⟩ j hj) (by
        intro t ht j hj hgj
        have ht0 : 0 ≤ t := hfit.trans ht.1
        have htH : t ≤ H := ht.2.trans hH
        have hej := error t ⟨ht0,htH⟩ j
        have hew := error t ⟨ht0,htH⟩ w
        have hd := dom t ht j hj (by linarith [(abs_le.mp hej.1).2])
        exact ⟨by linarith [(abs_le.mp hew.1).1],by
          linarith [(abs_le.mp hej.2).2,(abs_le.mp hew.2).1]⟩)
    obtain ⟨t,ht,hev,herr⟩ := result
    right
    refine ⟨t,hev,herr.trans ?_⟩
    change rad ≤ _
    have hrad2 : rad=δ+(2*Lg/m)*err := by rw [hrad]; ring
    rw [hrad2]
    have hratio : 0 ≤ 2*Lg/m := by positivity
    nlinarith [mul_nonneg hratio hδ]

end
end MindFormal.ResponsiveConsequences
