import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.RowBounds
import MindFormal.Example.RetellingSeparation.Symmetric.InputBound
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem initial_inactive_row (i : Contents) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ preparedPresence k=0), |initialRelation i k| ≤ 8 := by
  fin_cases i <;>
    norm_num [Finset.sum_filter,Fin.sum_univ_succ,initialRelation,preparedPresence,
      event,rival,cue,source,otherSource,original,replacement,primary,acknowledgement,
      promptOne,promptTwo,highOne,lowOne,highTwo,lowTwo,epsilon]

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)

local notation "ℛ" => StateExperiment.supportHistory
  (experiment s hs G hG use sourceQuery high preparation) ω

theorem rowRemainder_bound
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents) :
    |rowRemainder s hs G hG use sourceQuery high ω t i| < 809/100 := by
  let S := Finset.univ.filter (fun k : Contents ↦ preparedPresence k=0)
  have hx := activity_cap s hs G hG use sourceQuery high ω hb t ht
  have hsum : |∑ k ∈ S, (ℛ).W t i k*(ℛ).x t k| ≤ (8+30*innovationAllowance)*(101/100) := by
    calc
      _ ≤ ∑ k ∈ S, |(ℛ).W t i k*(ℛ).x t k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ S, (|initialRelation i k|+2*innovationAllowance)*(101/100) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul,abs_of_nonneg (hx k).1]
        exact mul_le_mul
          (inactive_bound s hs G hG use sourceQuery high ω hb t ht i k
            (Finset.mem_filter.mp hk).2) (hx k).2.le (hx k).1
          (add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) allowance_pos.le))
      _ = ((∑ k ∈ S, |initialRelation i k|)+(S.card:ℝ)*(2*innovationAllowance))*(101/100) := by
        rw [← Finset.sum_mul,Finset.sum_add_distrib]
        simp
      _ ≤ (8+30*innovationAllowance)*(101/100) := by
        have hc : S.card ≤ 15 := (Finset.card_filter_le _ _).trans (by simp)
        have hcr : (S.card:ℝ) ≤ 15 := by exact_mod_cast hc
        have hi := initial_inactive_row i
        change (∑ k ∈ S, |initialRelation i k|) ≤ 8 at hi
        have hn : 0 ≤ innovationAllowance := allowance_pos.le
        nlinarith
  have hd := residual_bound s hs G hG use sourceQuery high ω hb t ht i original (Or.inl rfl)
  have hbb := residual_bound s hs G hG use sourceQuery high ω hb t ht i replacement (Or.inr rfl)
  have hprod (z : Contents) (hbound : |(ℛ).W t i z-epsilon*(ℛ).W t i cue| ≤
      8*epsilon+3*innovationAllowance) :
      |((ℛ).W t i z-epsilon*(ℛ).W t i cue)*(ℛ).x t z| ≤
        (8*epsilon+3*innovationAllowance)*(101/100) := by
    rw [abs_mul,abs_of_nonneg (hx z).1]
    exact mul_le_mul hbound (hx z).2.le (hx z).1
      (by positivity [epsilon_pos,allowance_pos])
  have htri := (abs_add_le
    (((ℛ).W t i original-epsilon*(ℛ).W t i cue)*(ℛ).x t original+
      ((ℛ).W t i replacement-epsilon*(ℛ).W t i cue)*(ℛ).x t replacement)
    (∑ k ∈ S, (ℛ).W t i k*(ℛ).x t k)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
  have hnum : 2*((8*epsilon+3*innovationAllowance)*(101/100))+
      (8+30*innovationAllowance)*(101/100) < (809/100:ℝ) := by
    norm_num [epsilon,innovationAllowance]
  change |rowRemainder s hs G hG use sourceQuery high ω t i| < _
  unfold rowRemainder
  change |(_+_)+∑ k ∈ S, (ℛ).W t i k*(ℛ).x t k| < _
  linarith [hprod original hd,hprod replacement hbb]

theorem cue_relation_bound
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i : Contents) :
    |(ℛ).W t i cue| < 11000 := by
  let D := fun u ↦ assembledDrift (ℛ).data ((ℛ).input u) ((ℛ).pulse u) ((ℛ).state u) (.inl (i,cue))
  let F := fun u ↦ actualGain (ℛ) u * ((1/2)*(ℛ).data.drive ((ℛ).input u i)
    ((ℛ).pulse u i) (mindValue ((ℛ).state u) i)+(1/2)*(ℛ).x u i-
      (1/2)*rowRemainder s hs G hG use sourceQuery high ω u i)
  let L := fun u ↦ (1/2)*actualGain (ℛ) u*((ℛ).x u i+(ℛ).x u cue+
    epsilon*((ℛ).x u original+(ℛ).x u replacement))
  have he := noisy_dissipation_bound ht.1 (b := innovationAllowance) (F := 34)
    (fun u ↦ (ℛ).W u i cue) D (fun u ↦ (ℛ).driver u.toNNReal (.inl (i,cue))) L F
    (((continuous_apply _).comp (ℛ).state.continuous).continuousOn)
    (physicalGlobal_drift_coordinate_integrable (ℛ) _ le_rfl ht.1)
    (fun u hu ↦ hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans ht.2)) _)
    (fun u hu ↦ physicalGlobal_increment (ℛ) (.inl (i,cue)) rfl hu.1 hu.2)
    (by norm_num) ?_ ?_ ?_
  · rw [relation_initial] at he
    have hinit := initialRelation_bound i cue
    have ht1 : t ≤ 301 := ht.2
    have hsmall : 2*innovationAllowance < 1 := by norm_num [innovationAllowance,epsilon]
    linarith
  · intro u hu
    have hm := actual_gain_bounds s hs G hG use sourceQuery high ω u
    have hx := activity_cap s hs G hG use sourceQuery high ω hb u ⟨hu.1,hu.2.trans ht.2⟩ i
    have he := actual_drive_bound s hs G hG use sourceQuery high ω u i
    have hq := abs_lt.mp (rowRemainder_bound s hs G hG use sourceQuery high ω hb u
      ⟨hu.1,hu.2.trans ht.2⟩ i)
    have hf : |(1/2)*(ℛ).data.drive ((ℛ).input u i) ((ℛ).pulse u i)
        (mindValue ((ℛ).state u) i)+(1/2)*(ℛ).x u i-
        (1/2)*rowRemainder s hs G hG use sourceQuery high ω u i| ≤ 17 := by
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    dsimp only [F]
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ actualGain (ℛ) u)]
    exact (mul_le_mul hm.2.le hf (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · intro u hu
    have hm := (actual_gain_bounds s hs G hG use sourceQuery high ω u).1
    have hx (k : Contents) : 0 ≤ (ℛ).x u k := ((ℛ).realPath u).property.1 k
    dsimp only [L]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith))
      (add_nonneg (add_nonneg (hx i) (hx cue))
        (mul_nonneg epsilon_pos.le (add_nonneg (hx original) (hx replacement))))
  · intro u hu
    dsimp only [D,F,L]
    rw [cue_writer s hs G hG use sourceQuery high ω hb u ⟨hu.1,hu.2.trans ht.2⟩ i]
    ring

theorem receiver_relation_bound
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i z : Contents)
    (hz : z = original ∨ z = replacement) : |(ℛ).W t i z| < 21000*epsilon := by
  have hc := cue_relation_bound s hs G hG use sourceQuery high ω hb t ht i
  have hr := residual_bound s hs G hG use sourceQuery high ω hb t ht i z hz
  have he : |(ℛ).W t i z| ≤ |(ℛ).W t i z-epsilon*(ℛ).W t i cue|+
      epsilon*|(ℛ).W t i cue| := by
    calc
      _ = |((ℛ).W t i z-epsilon*(ℛ).W t i cue)+epsilon*(ℛ).W t i cue| := by congr 1; ring
      _ ≤ _ := by
        have htri := abs_add_le ((ℛ).W t i z-epsilon*(ℛ).W t i cue)
          (epsilon*(ℛ).W t i cue)
        simpa only [abs_mul,abs_of_pos epsilon_pos] using htri
  have hsmall : 3*innovationAllowance < 1000*epsilon := by norm_num [epsilon,innovationAllowance]
  have hm := mul_lt_mul_of_pos_left hc epsilon_pos
  linarith [epsilon_pos]

theorem all_relations_bound
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) horizon) (i j : Contents) : |(ℛ).W t i j| < 20000 := by
  by_cases hc : j=cue
  · subst j
    linarith [cue_relation_bound s hs G hG use sourceQuery high ω hb t ht i]
  · by_cases hz : j=original ∨ j=replacement
    · have hr := receiver_relation_bound s hs G hG use sourceQuery high ω hb t ht i j hz
      have he : 21000*epsilon < (20000:ℝ) := by norm_num [epsilon]
      exact hr.trans he
    · have hp : preparedPresence j=0 := by simp [preparedPresence,hc,hz]
      have hi := inactive_bound s hs G hG use sourceQuery high ω hb t ht i j hp
      have hj := initialRelation_bound i j
      have hb' : 2*innovationAllowance < 1 := by norm_num [epsilon,innovationAllowance]
      linarith

end
end MindFormal.RetellingSeparation.Symmetric
