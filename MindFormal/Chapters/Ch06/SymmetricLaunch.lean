import MindFormal.Chapters.Ch06.ClauseProofs
import MindFormal.Chapters.Ch06.SymmetricPhaseLine
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
11.14 (SF2)-(SF6): in the symmetric held comparison a sparse launch fixes the common target band
for all later times, and the band gives each member's pullback (SF5) or recruitment (SF6) clock.
The bands are derived from the launch through the mean's phase line, not supplied.
-/

namespace MindFormal
noncomputable section
open Set Filter Topology
open scoped NNReal

/-- SF5: a member with x'=ν(T(t)-x) at every t>0, continuous on [0,∞), whose target stays at most
Tb, stays below the held-target curve toward Tb. -/
theorem member_upper_curve {ν Tb : ℝ} (hν : 0 ≤ ν) {x T : ℝ → ℝ} (hc : ContinuousOn x (Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt x (ν * (T t - x t)) t) (hT : ∀ t, 0 < t → T t ≤ Tb) :
    ∀ t, 0 ≤ t → x t ≤ referenceActivity ν Tb (x 0) t := by
  have he (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (ν * t)) (Real.exp (ν * t) * ν) t := by
    simpa using ((hasDerivAt_id t).const_mul ν).exp
  have hg (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t ↦ Real.exp (ν * t) * (x t - Tb))
      (Real.exp (ν * t) * ν * (x t - Tb) + Real.exp (ν * t) * (ν * (T t - x t))) t := by
    exact (he t).mul ((hd t ht).sub_const Tb)
  have hanti : AntitoneOn (fun t ↦ Real.exp (ν * t) * (x t - Tb)) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hc.sub continuousOn_const)
    · rw [interior_Ici]
      intro t ht
      exact (hg t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hg t ht).deriv]
      have hep := Real.exp_pos (ν * t)
      have := hT t ht
      nlinarith [mul_nonneg hep.le hν]
  intro t ht
  have h := hanti (mem_Ici.mpr le_rfl) ht ht
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  unfold referenceActivity
  have hinv : Real.exp (-ν * t) * Real.exp (ν * t) = 1 := by rw [← Real.exp_add]; simp
  have hep := Real.exp_pos (-ν * t)
  have := mul_le_mul_of_nonneg_left h hep.le
  rw [← mul_assoc, hinv, one_mul] at this
  linarith

/-- SF6: the lower version: a target at least Tr keeps the member above the held-target curve
toward Tr. -/
theorem member_lower_curve {ν Tr : ℝ} (hν : 0 ≤ ν) {x T : ℝ → ℝ} (hc : ContinuousOn x (Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt x (ν * (T t - x t)) t) (hT : ∀ t, 0 < t → Tr ≤ T t) :
    ∀ t, 0 ≤ t → referenceActivity ν Tr (x 0) t ≤ x t := by
  have he (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (ν * t)) (Real.exp (ν * t) * ν) t := by
    simpa using ((hasDerivAt_id t).const_mul ν).exp
  have hg (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t ↦ Real.exp (ν * t) * (x t - Tr))
      (Real.exp (ν * t) * ν * (x t - Tr) + Real.exp (ν * t) * (ν * (T t - x t))) t := by
    exact (he t).mul ((hd t ht).sub_const Tr)
  have hmono : MonotoneOn (fun t ↦ Real.exp (ν * t) * (x t - Tr)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hc.sub continuousOn_const)
    · rw [interior_Ici]
      intro t ht
      exact (hg t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hg t ht).deriv]
      have hep := Real.exp_pos (ν * t)
      have := hT t ht
      nlinarith [mul_nonneg hep.le hν]
  intro t ht
  have h := hmono (mem_Ici.mpr le_rfl) ht ht
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  unfold referenceActivity
  have hinv : Real.exp (-ν * t) * Real.exp (ν * t) = 1 := by rw [← Real.exp_add]; simp
  have hep := Real.exp_pos (-ν * t)
  have := mul_le_mul_of_nonneg_left h hep.le
  rw [← mul_assoc, hinv, one_mul] at this
  linarith

/-- SF3: a scalar solution whose field is nonpositive along it is antitone on [0,∞). -/
theorem scalarSolution_antitoneOn {F y : ℝ → ℝ} (hy : ScalarSolution F y)
    (hneg : ∀ t, 0 < t → F (y t) ≤ 0) : AntitoneOn y (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hy.continuous
  · rw [interior_Ici]
    exact fun t ht ↦ (hy.inner t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    rw [(hy.inner t ht).deriv]
    exact hneg t ht

/-- SF3: a scalar solution whose field is nonnegative along it is monotone on [0,∞). -/
theorem scalarSolution_monotoneOn {F y : ℝ → ℝ} (hy : ScalarSolution F y)
    (hpos : ∀ t, 0 < t → 0 ≤ F (y t)) : MonotoneOn y (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hy.continuous
  · rw [interior_Ici]
    exact fun t ht ↦ (hy.inner t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    rw [(hy.inner t ht).deriv]
    exact hpos t ht

/-- 11.14 (SF2)-(SF6): the held symmetric launch, its target bands and its clocks. In SF3's
bistable comparison with SF2's critical count m* (1≤m*≤M) and SF4's root inequalities, a sparse
launch of m seeds has: if m<m*, the common target at every later time at most
T_back=T(m·need)<need and every member below the held curve toward T_back, with its time to any
lower level above T_back; if m≥m*, the common target at every later time at least
T_rise=T(m*·need)>need, every member above the held curve toward T_rise, with SF6's passage time
from a start below need, and every member at or above need from ν⁻¹log(T_rise/(T_rise-need)),
the largest of these logarithms (the climb from zero). -/
theorem sym_launch_bands_clocks {ν I W Hx g need : ℝ} {M : ℕ} (hν : 0 < ν) (hM : 1 ≤ M)
    (hI : 0 ≤ I) (hW : 0 < W) (hH : 0 < Hx) (hn : 0 < need) (hq : (M : ℝ) * (g + need) < 1)
    (hD0 : 0 < symD0 M I Hx g) (hD1 : symD1 M I W Hx g < 0)
    (hdisc : 4 * ((M : ℝ) ^ 2 * W) * symD0 M I Hx g < symD1 M I W Hx g ^ 2)
    (hm1 : 1 ≤ criticalCount M (((g + need) * Hx / (1 - M * (g + need)) - I) / (W * need)))
    (hmM : criticalCount M (((g + need) * Hx / (1 - M * (g + need)) - I) / (W * need)) ≤ M)
    (h1 : ((criticalCount M (((g + need) * Hx / (1 - M * (g + need)) - I) / (W * need)) : ℝ) - 1)
      * need / M < symRootLow M I W Hx g)
    (h2 : symRootLow M I W Hx g <
      (criticalCount M (((g + need) * Hx / (1 - M * (g + need)) - I) / (W * need)) : ℝ) * need / M)
    (h3 : need < symRootHigh M I W Hx g)
    (S : Finset (Fin M)) (x : Fin M → ℝ → ℝ) (hx : SymSystemSolution ν I W Hx g x)
    (hs : ∀ j, x j 0 = sparseLaunch S need j) :
    let mstar := criticalCount M (((g + need) * Hx / (1 - M * (g + need)) - I) / (W * need))
    let Tback := symTarget M I W Hx g (S.card * need)
    let Trise := symTarget M I W Hx g (mstar * need)
    (S.card < mstar → Tback < need ∧
      (∀ t, 0 ≤ t → symTarget M I W Hx g (∑ k, x k t) ≤ Tback) ∧
      ∀ j t, 0 ≤ t → x j t ≤ Tback + (x j 0 - Tback) * Real.exp (-ν * t) ∧
        ∀ xlow, Tback < xlow → xlow ≤ x j 0 →
          Real.log ((x j 0 - Tback) / (xlow - Tback)) / ν ≤ t → x j t ≤ xlow) ∧
    (mstar ≤ S.card → need < Trise ∧
      (∀ t, 0 ≤ t → Trise ≤ symTarget M I W Hx g (∑ k, x k t)) ∧
      ∀ j t, 0 ≤ t → Trise + (x j 0 - Trise) * Real.exp (-ν * t) ≤ x j t ∧
        (x j 0 < need → passageTime ν Trise (x j 0) need ≤ t → need ≤ x j t) ∧
        (Real.log (Trise / (Trise - need)) / ν ≤ t → need ≤ x j t)) := by
  intro mstar Tback Trise
  have hM0 : 0 < M := hM
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMr0 : (0 : ℝ) < M := by linarith
  obtain ⟨hxm0, hxmp, hf0, hfm, hfp, hneg1, hpos, -⟩ := sym_roots hν hMr hI hW hH hD0 hD1 hdisc
  have hL := symDrift_lipschitz (g := g) hν.le hMr0.le hI hW.le hH
  have h0 : ∀ j, 0 ≤ x j 0 := fun j ↦ (hs j).symm ▸ sparseLaunch_nonneg S hn.le j
  have hnn := sym_system_nonneg hν.le hx h0
  have hmean := sym_system_mean hν.le hM0 hx h0
  have hy0 : (∑ k, x k 0) / M = S.card * need / M := by
    rw [Finset.sum_congr rfl (fun k _ ↦ hs k), sparseLaunch_sum]
  have hsum_nn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ ∑ k, x k t := Finset.sum_nonneg fun k _ ↦ hnn k t ht
  -- the member derivative form
  have hmember (j : Fin M) : ∀ t, 0 < t → HasDerivAt (x j)
      (ν * ((fun s ↦ symTarget M I W Hx g (∑ k, x k s)) t - x j t)) t :=
    fun t ht ↦ hx.inner j t ht
  -- the SF2 recruitment test at a launch size
  have test (m : ℕ) (hm : m ≤ M) : need < symTarget M I W Hx g (m * need) ↔ mstar ≤ m := by
    rw [critical_count_iff hm]
    have h := symmetric_total_test (X := m * need) (Nat.cast_nonneg M) (by positivity) hH hI hW
      hn hq
    change need < symTarget M I W Hx g (m * need) ↔ _ at h
    rw [h]
    rw [div_lt_iff₀ hW, div_lt_iff₀ (mul_pos hW hn)]
    constructor <;> intro h' <;> nlinarith
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · -- subcritical: the mean does not rise, so the target band is T_back
    have hcard : S.card ≤ M := by simpa using S.card_le_univ
    have hdown : ∀ t, 0 ≤ t → (∑ k, x k t) / M ≤ (∑ k, x k 0) / M := by
      rcases Nat.eq_zero_or_pos S.card with hz | hpos'
      · have he := scalarSolution_equilibrium hL hmean hf0 (by rw [hy0, hz]; simp)
        intro t ht
        rw [he t ht, he 0 le_rfl]
      · have hin : (∑ k, x k 0) / M ∈ Ioo 0 (symRootLow M I W Hx g) := by
          rw [hy0]
          refine ⟨div_pos (mul_pos (by exact_mod_cast hpos') hn) hMr0, lt_of_le_of_lt ?_ h1⟩
          apply div_le_div_of_nonneg_right _ hMr0.le
          apply mul_le_mul_of_nonneg_right _ hn.le
          have : S.card + 1 ≤ mstar := hlt
          have : ((S.card + 1 : ℕ) : ℝ) ≤ mstar := by exact_mod_cast this
          push_cast at this
          linarith
        have hside0 := (scalarSolution_side hL hmean hf0).1 hin.1
        have hsidem := (scalarSolution_side hL hmean hfm).2 hin.2
        have hanti := scalarSolution_antitoneOn hmean (fun t ht ↦
          (hneg1 _ ⟨hside0 t ht.le, hsidem t ht.le⟩).le)
        intro t ht
        exact (hanti (mem_Ici.mpr le_rfl) ht ht : _)
    have hband : ∀ t, 0 ≤ t → symTarget M I W Hx g (∑ k, x k t) ≤ Tback := by
      intro t ht
      have hX : ∑ k, x k t ≤ S.card * need := by
        have := hdown t ht
        rw [hy0] at this
        exact (div_le_div_iff_of_pos_right hMr0).mp this
      exact symmetric_target_mono hMr0.le hI hW hH (hsum_nn t ht) hX
    have hTb : Tback < need := by
      rcases Nat.eq_zero_or_pos S.card with hz | hpos'
      · have hT0 : symTarget M I W Hx g 0 = 0 := by
          have hd := hf0
          unfold symDrift at hd
          rw [max_self, mul_zero, sub_zero] at hd
          exact (mul_eq_zero.mp hd).resolve_left hν.ne'
        change symTarget M I W Hx g (S.card * need) < need
        rw [hz, Nat.cast_zero, zero_mul, hT0]
        exact hn
      · have hin : (S.card : ℝ) * need / M ∈ Ioo 0 (symRootLow M I W Hx g) := by
          refine ⟨div_pos (mul_pos (by exact_mod_cast hpos') hn) hMr0, lt_of_le_of_lt ?_ h1⟩
          apply div_le_div_of_nonneg_right _ hMr0.le
          apply mul_le_mul_of_nonneg_right _ hn.le
          have : S.card + 1 ≤ mstar := hlt
          have : ((S.card + 1 : ℕ) : ℝ) ≤ mstar := by exact_mod_cast this
          push_cast at this
          linarith
        have hd := hneg1 _ hin
        unfold symDrift at hd
        have hpos0 : (0 : ℝ) ≤ S.card * need / M := hin.1.le
        rw [max_eq_left hpos0, mul_div_cancel₀ _ hMr0.ne'] at hd
        have : symTarget M I W Hx g (S.card * need) < S.card * need / M := by
          by_contra hc
          push Not at hc
          have := mul_nonneg hν.le (sub_nonneg.mpr hc)
          linarith
        have hfrac : (S.card : ℝ) * need / M < need := by
          rw [div_lt_iff₀ hMr0]
          have : (S.card : ℝ) < M := by
            have : S.card < M := lt_of_lt_of_le hlt hmM
            exact_mod_cast this
          nlinarith
        exact this.trans hfrac
    refine ⟨hTb, hband, fun j t ht ↦ ?_⟩
    have hcurve := member_upper_curve hν.le (hx.continuous j) (hmember j)
      (fun s hs' ↦ hband s hs'.le) t ht
    unfold referenceActivity at hcurve
    refine ⟨hcurve, fun xlow hlo hx0 hlog ↦ ?_⟩
    have hr : 0 < (x j 0 - Tback) / (xlow - Tback) := div_pos (by linarith) (by linarith)
    have he : Real.exp (-ν * t) ≤ (xlow - Tback) / (x j 0 - Tback) := by
      have h1' : Real.log ((x j 0 - Tback) / (xlow - Tback)) ≤ ν * t := by
        have := (div_le_iff₀ hν).mp hlog
        linarith
      have h3' : Real.exp (-Real.log ((x j 0 - Tback) / (xlow - Tback))) =
          (xlow - Tback) / (x j 0 - Tback) := by
        rw [Real.exp_neg, Real.exp_log hr, inv_div]
      rw [← h3', show -ν * t = -(ν * t) by ring]
      exact Real.exp_le_exp.mpr (neg_le_neg h1')
    have hposx : 0 < x j 0 - Tback := by linarith
    have : (x j 0 - Tback) * Real.exp (-ν * t) ≤ xlow - Tback := by
      have := mul_le_mul_of_nonneg_left he hposx.le
      rw [mul_div_cancel₀ _ hposx.ne'] at this
      exact this
    linarith
  · -- supercritical: the mean does not fall, so the target band is T_rise
    have hcard : S.card ≤ M := by simpa using S.card_le_univ
    have hTr : need < Trise := (test mstar hmM).mpr le_rfl
    have hin : (∑ k, x k 0) / M ∈ Ioo (symRootLow M I W Hx g) (symRootHigh M I W Hx g) := by
      rw [hy0]
      constructor
      · refine lt_of_lt_of_le h2 ?_
        apply div_le_div_of_nonneg_right _ hMr0.le
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hn.le
      · refine lt_of_le_of_lt ?_ h3
        rw [div_le_iff₀ hMr0]
        have : (S.card : ℝ) ≤ M := by exact_mod_cast hcard
        nlinarith
    have hsidem := (scalarSolution_side hL hmean hfm).1 hin.1
    have hsidep := (scalarSolution_side hL hmean hfp).2 hin.2
    have hmono := scalarSolution_monotoneOn hmean (fun t ht ↦
      (hpos _ ⟨hsidem t ht.le, hsidep t ht.le⟩).le)
    have hband : ∀ t, 0 ≤ t → Trise ≤ symTarget M I W Hx g (∑ k, x k t) := by
      intro t ht
      have hup : (∑ k, x k 0) / M ≤ (∑ k, x k t) / M := hmono (mem_Ici.mpr le_rfl) ht ht
      rw [hy0] at hup
      have hX : (mstar : ℝ) * need ≤ ∑ k, x k t := by
        refine le_trans ?_ ((div_le_div_iff_of_pos_right hMr0).mp hup)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hn.le
      exact symmetric_target_mono hMr0.le hI hW hH (by positivity) hX
    refine ⟨hTr, hband, fun j t ht ↦ ?_⟩
    have hcurve := member_lower_curve hν.le (hx.continuous j) (hmember j)
      (fun s hs' ↦ hband s hs'.le) t ht
    have hTr0 : 0 < Trise := lt_trans hn hTr
    refine ⟨by unfold referenceActivity at hcurve; exact hcurve, fun hlow hp ↦ ?_, fun hlog ↦ ?_⟩
    · exact ((qualification_iff hν hlow hTr).mpr hp).trans hcurve
    · have hzero : need ≤ referenceActivity ν Trise 0 t := by
        apply (qualification_iff hν hn hTr).mpr
        unfold passageTime
        simpa using hlog
      exact hzero.trans ((referenceActivity_start_mono (h0 j)).trans hcurve)

end
end MindFormal
