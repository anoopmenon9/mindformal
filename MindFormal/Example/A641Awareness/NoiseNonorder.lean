import MindFormal.Example.A641Awareness.NoiseCorner

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness.ZeroTargets
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

def prepared (P : Parameters) (H : ℝ≥0) : ℝ≥0 :=
  ⟨2*(P.awareness:ℝ)*Real.exp (P.rate*H),by positivity⟩

def awareProbability (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (a : ℝ≥0) (v : Fin 2 → ℝ) (H : ℝ≥0) : ℝ :=
  G.μ.real {ω | (P.awareness:ℝ) ≤  mindActivity ((global P G hG a v ω).state H) 0}

theorem prepared_decay (P : Parameters) (H : ℝ≥0) :
    decayCurve H P.rate (prepared P H) ⟨H,H.coe_nonneg,le_rfl⟩=2*(P.awareness:ℝ) := by
  change (2*(P.awareness:ℝ)*Real.exp (P.rate*H))*Real.exp (-P.rate*H)=_
  rw [mul_assoc,← Real.exp_add]
  ring_nf
  simp

/-- With the entering state, complete mind, original source and returned
world fixed, smaller and larger positive loadings both improve the actual
awareness probability relative to an intermediate loading. The small-noise
arm retains decaying entering activity; the large-noise arm uses the exact
zero-start reflected OU law and same-driver initial-state comparison. -/
theorem loading_probability_nonorder (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (v : Fin 2 → ℝ) (H : ℝ≥0) (hH : 0<H)
    (hbar : 0<P.awareness) :
    ∃ (small large : ℝ) (hs : 0<small) (hl : 0<large),
      small<1 ∧ 1<large ∧
      awareProbability (withNoise P 1 (by norm_num)) G hG (prepared P H) v H <
        awareProbability (withNoise P small hs) G hG (prepared P H) v H ∧
      awareProbability (withNoise P 1 (by norm_num)) G hG (prepared P H) v H <
        awareProbability (withNoise P large hl) G hG (prepared P H) v H := by
  let : IsProbabilityMeasure G.μ := G.probability
  let P₁ := withNoise P 1 (by norm_num)
  let a := prepared P H
  let p := awareProbability P₁ G hG a v H
  have hbr : (0:ℝ)<P.awareness := hbar
  have hm : MeasurableSet {ω | (P.awareness:ℝ) ≤ 
      mindActivity ((global P₁ G hG a v ω).state H) 0} :=
    measurableSet_le measurable_const (measurable_activity P₁ G hG a v H)
  have hp : p<1 := by
    have hb := (endpoint_both_positive P₁ G hG a v H hH hbr).2
    have hb' : 0<G.μ.real {ω | ¬(P.awareness:ℝ) ≤ 
        mindActivity ((global P₁ G hG a v ω).state H) 0} := by
      apply ENNReal.toReal_pos _ (measure_ne_top _ _)
      simpa only [not_le] using hb.ne'
    have hh := probReal_add_probReal_compl (μ:=G.μ) hm
    change p+_=1 at hh
    change 0<G.μ.real {ω | (P.awareness:ℝ) ≤ 
      mindActivity ((global P₁ G hG a v ω).state H) 0}ᶜ at hb'
    linarith
  let bounded : ℕ → Set Ω := fun n ↦ {ω | ‖unitPath G H ω‖≤ (n:ℝ)}
  have hbmono : Monotone bounded := by
    intro n m hnm ω hω
    change ‖unitPath G H ω‖≤ (n:ℝ) at hω
    change ‖unitPath G H ω‖≤ (m:ℝ)
    exact hω.trans (Nat.cast_le.mpr hnm)
  have hbunion : (⋃ n,bounded n)=univ := by
    apply Set.eq_univ_of_forall
    intro ω
    obtain ⟨n,hn⟩ := exists_nat_ge ‖unitPath G H ω‖
    exact mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨N,hN⟩ := exists_exhaustion_mass (μ:=G.μ) bounded hbmono
    (by rw [hbunion,measure_univ]) hp
  let small := min (1/2:ℝ) ((P.awareness:ℝ)/(4*((N:ℝ)+1)))
  have hs : 0<small := lt_min (by norm_num) (div_pos hbr (by positivity))
  have hs1 : small<1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsd : 2*small*(N:ℝ)<P.awareness := by
    have hh := (min_le_right (1/2:ℝ) ((P.awareness:ℝ)/(4*((N:ℝ)+1))))
    have hq : 0<4*((N:ℝ)+1) := by positivity
    have hc := (le_div_iff₀ hq).mp hh
    have hn : (0:ℝ)≤ N := Nat.cast_nonneg _
    dsimp only [small]
    nlinarith
  have hsmall : p<awareProbability (withNoise P small hs) G hG a v H := by
    apply hN.trans_le
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [ae_scalar_original (withNoise P small hs) G hG a v H] with ω hω hbound
    have hd (s : HorizonTime (H:ℝ)) :
        |(scalePath small (unitPath G H ω) s-
          scalePath small (unitPath G H ω) ⟨0,le_rfl,H.coe_nonneg⟩)-
            curveControl H.coe_nonneg P.rate (decayCurve H P.rate a) s|≤ small*(N:ℝ) := by
      rw [decayCurve_control]
      have hz : unitPath G H ω ⟨0,le_rfl,H.coe_nonneg⟩=0 :=
        ReflectedOU.loadedPath_zero _ _ _ _
      change |small*unitPath G H ω s-small*unitPath G H ω ⟨0,le_rfl,H.coe_nonneg⟩-0|≤ _
      rw [hz]
      rw [mul_zero,sub_zero,sub_zero,abs_mul,abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left ((unitPath G H ω).norm_coe_le_norm s |>.trans hbound) hs.le
    have hc := scalar_curve_close H.coe_nonneg ⟨P.rate,P.rate_pos.le⟩
      (decayCurve H P.rate a) (scalePath small (unitPath G H ω))
      (fun _ ↦ mul_nonneg a.coe_nonneg (Real.exp_pos _).le)
      (mul_nonneg hs.le (Nat.cast_nonneg N)) hd ⟨H,H.coe_nonneg,le_rfl⟩
    rw [decayCurve_start,prepared_decay] at hc
    rw [hω ⟨H,H.coe_nonneg,le_rfl⟩]
    have hlo := (abs_le.mp hc).1
    change (P.awareness:ℝ) ≤ scalarOU H.coe_nonneg ⟨P.rate,P.rate_pos.le⟩ 0 a
      (scalePath small (unitPath G H ω)) ⟨H,H.coe_nonneg,le_rfl⟩
    change -(2*(small*(N:ℝ)))≤ _-(2*(P.awareness:ℝ)) at hlo
    linarith
  let rising : ℕ → Set Ω := fun n ↦ {ω | 1/((n:ℝ)+1)≤ zeroEndpoint P G H ω}
  have hrmono : Monotone rising := by
    intro n m hnm ω hω
    change 1/((n:ℝ)+1)≤ zeroEndpoint P G H ω at hω
    change 1/((m:ℝ)+1)≤ zeroEndpoint P G H ω
    have hnm' : (n:ℝ)+1≤ (m:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hnm
    exact (one_div_le_one_div_of_le (by positivity) hnm').trans hω
  have hrunion : (⋃ n,rising n)={ω | 0<zeroEndpoint P G H ω} := by
    ext ω
    constructor
    · intro hω
      obtain ⟨n,hn⟩ := mem_iUnion.mp hω
      exact (one_div_pos.mpr (by positivity : 0<(n:ℝ)+1)).trans_le hn
    · intro hω
      change 0<zeroEndpoint P G H ω at hω
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hω
      exact mem_iUnion.mpr ⟨n,hn.le⟩
  have hru : G.μ (⋃ n,rising n)=1 := by
    rw [hrunion]
    calc
      _=G.μ univ := measure_congr (by
        filter_upwards [zeroEndpoint_positive P G hH] with ω hω
        exact propext (iff_true_intro hω))
      _=1 := measure_univ
  obtain ⟨M,hM⟩ := exists_exhaustion_mass rising hrmono hru hp
  let large := (P.awareness:ℝ)*((M:ℝ)+1)+2
  have hl : 0<large := by dsimp [large]; positivity
  have hl1 : 1<large := by
    dsimp [large]
    nlinarith [mul_nonneg P.awareness.coe_nonneg (show (0:ℝ)≤ (M:ℝ)+1 by positivity)]
  have hlarge : p<awareProbability (withNoise P large hl) G hG a v H := by
    apply hM.trans_le
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [ae_large_lower (withNoise P large hl) G hG a v H] with ω hω hrise
    have hmul := mul_le_mul_of_nonneg_left hrise hl.le
    have hden : 0<(M:ℝ)+1 := by positivity
    have hfrac : (P.awareness:ℝ)≤ large*(1/((M:ℝ)+1)) := by
      rw [mul_one_div]
      apply (le_div_iff₀ hden).mpr
      dsimp [large]
      linarith
    exact hfrac.trans (hmul.trans hω)
  exact ⟨small,large,hs,hl,hs1,hl1,hsmall,hlarge⟩

end
end MindFormal.A641Awareness.ZeroTargets
