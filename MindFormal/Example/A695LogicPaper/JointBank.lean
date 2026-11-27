import MindFormal.Example.A695LogicPaper.NaturalBank
import MindFormal.Example.A695LogicPaper.JointWide

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Natural
noncomputable section
open Matrix A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators

/-- A finite collection of acquired banks differs only in its received
statistics. Mind parameters and finite training/read calendars coincide. -/
theorem joint_bank_exists {K : Type*} [Finite K] (k0 : K)
    (Qs : K → Generator (Fin 4)) (ds : K → Fin 4 → ℝ)
    (hirs : ∀ k,(Qs k).Irreducible) (hds0 : ∀ k,ds k ᵥ* (Qs k).Q=0)
    (hdss : ∀ k,∑ i,ds k i=1) (hdposs : ∀ k i,0 < ds k i)
    (qs : K → ℝ≥0) (hqs : ∀ k,0 < (qs k:ℝ))
    (hcaps : ∀ k i,-(qs k:ℝ) ≤ (Qs k).Q i i)
    {allow : ℝ} (hallow : 0 < allow) :
    ∃ As : (k : K) → Bank (Qs k) (ds k) (qs k) allow,
      ∀ k,(As k).C.P=(As k0).C.P ∧ (As k).C.T=(As k0).C.T := by
  let P := Grouped.baseParameters sigma cutoff (by norm_num [sigma])
    (by norm_num [cutoff,sigma]) (by norm_num [cutoff,sigma])
  obtain ⟨Cs,hcommon,hCs⟩ :=
    WideRead.joint_wide_choice k0 P Qs ds hirs hds0 hdss hdposs
      (by norm_num [P,Grouped.baseParameters,cutoff,sigma])
      (by norm_num [P,Grouped.baseParameters,sigma]) qs hqs hcaps
      (by norm_num [precision] : 0 < precision)
      (by norm_num [readGoal] : 0 < readGoal)
      (by norm_num [fastGoal] : 0 < fastGoal)
      (by norm_num : (0:ℝ) < 1/5120) hallow
  have hone (k : K) : ∃ A : Bank (Qs k) (ds k) (qs k) allow,A.C=Cs k := by
    let C := Cs k
    obtain ⟨hσ,hg,hrate,hU,hν,hA,hceil,hpositive,hgap,hread,hraw,hprice,
      hM,hK,hX,hLq,hH,_,hT,hKw,_,hwide⟩ := hCs k
    have hAlow : (3/8:ℝ) ≤ amplitude C.P C.D.U := by
      have hh : (3/8:ℝ) < (1-P.activity.g)/2 := by
        norm_num [P,Grouped.baseParameters,cutoff,sigma]
      linarith
    have hAhigh : amplitude C.P C.D.U ≤ 1 := by
      have hden : 0 < C.P.activity.σ+C.D.U := add_pos C.P.activity.σ_pos C.D.U_pos
      have hh : C.D.U/(C.P.activity.σ+C.D.U) ≤ 1 :=
        (div_le_one hden).mpr (by linarith [C.P.activity.σ_pos])
      unfold amplitude
      linarith [C.P.activity.g_pos]
    exact ⟨⟨C,hσ,hg,hrate,hU,hν,hAlow,hAhigh,hceil,hpositive,hgap,hread,hraw,hprice,
      hM,hK,hX,hLq,hH,hT,hKw,hwide⟩,rfl⟩
  choose As hC using hone
  refine ⟨As,fun k ↦ ?_⟩
  simpa only [hC] using hcommon k

end
end MindFormal.A695LogicPaper.Natural
