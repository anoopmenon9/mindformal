import MindFormal.Chapters.Ch10.A595Paper.NativeBlock

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory A595Paper Logic.L82.Paper

/-- Primitive parameter choices for the single computing mind. These are
coefficient inequalities, with no state enclosure or native success field. -/
structure EnvelopeParameters (n : ℕ) where
  parameters : ComputationalParameters (n+4)
  K : ℝ
  K_pos : 0 < K
  K_bound : K ≤ 1/(64*(n+4))
  χ_bound : parameters.χ ≤ 1/(4096*(n+4))
  c_bound : parameters.c ≤ activityRoom (n+4)/(16*(n+4))
  forcing_bound : parameters.c ≤ K*rowDecayRoom (n+4)/(96*(n+4))

theorem targets (n : ℕ) (P : EnvelopeParameters n) (G : PhysicalGlobalData (n+4) 2 Unit Unit)
    (hdata : G.data=P.parameters.mind.drift) (t : ℝ)
    (foreground : Finset (Fin (n+4))) (hl : 1 ≤ foreground.card) (hu : foreground.card ≤ 2)
    (hinput : G.input t=sensoryCode n foreground)
    (hx : ∀ i,G.x t i ≤ 2) (hr : ∀ i,G.r t i () ≤ 2)
    (hW : ∀ i j,|G.W t i j| ≤ 2*P.K) :
    (∀ i,2*activityRoom (n+4)<G.target i t) ∧
      (∀ i∈foreground,(41/100:ℝ)<G.target i t) ∧
      (∀ i,i∉foreground → G.target i t<12/100) := by
  let raw := fun i ↦ rawInput
    (fun j ↦ P.parameters.mind.drive (G.input t j) (G.pulse t j) (mindValue (G.state t) j))
    (fun j ↦ P.parameters.mind.residue (mindTrace (G.state t) j))
    (mindRelation (G.state t)) (mindActivity (G.state t)) i
  have hN : (4:ℝ) ≤ n+4 := by exact_mod_cast (show 4 ≤ n+4 by omega)
  have hsmall := raw_discrepancy_small hN P.K_bound
    P.χ_bound
  have hunon : ∀ j,0 ≤ G.input t j := by
    intro j
    rw [hinput]
    exact (sensory_code_bounds n foreground j).1.le
  have hraw (i : Fin (n+4)) : |raw i-bareSignal foreground i|<1/8 := by
    have h := computational_raw_discrepancy P.parameters (G.input t) (G.pulse t) (G.realPath t)
      P.K_pos.le hunon
      (G.pulse_mem t) hx hr hW i
    change |raw i-sensoryGain (n+4)*G.input t i| ≤ _ at h
    rw [hinput,code_bare_signal] at h
    apply h.trans_lt
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hsmall
  have hJ : G.J t=raw := by
    funext i
    change G.data.transform.ψ _=raw i
    rw [hdata]
    change max (raw i) 0=raw i
    exact max_eq_left (((pool_from_raw foreground hl hu raw hraw).1 i).le)
  have htarg (i : Fin (n+4)) : G.target i t=
      normalizedTarget 1 (activityFloor (n+4)) raw i := by
    change normalizedTarget G.data.activity.σ G.data.activity.g (G.J t) i=_
    rw [hJ,hdata]
    change normalizedTarget 1 (activityFloor (↑(n+4))) raw i=_
    simp only [Nat.cast_add,Nat.cast_ofNat]
  have ht := all_targets_from_raw foreground (by simp) hl hu raw hraw
  simpa only [htarg,Nat.cast_add,Nat.cast_ofNat] using ht


/-- The original full II operator controls all incoming signed rows from
any cut. Both writers and arbitrary live values remain in the equation. -/
theorem row_envelope (n : ℕ) (P : EnvelopeParameters n)
    (G : PhysicalGlobalData (n+4) 2 Unit Unit)
    (hdata : G.data=P.parameters.mind.drift) {a H : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H)
    (hinput : ∀ t ∈ Icc 0 H, ∀ i, G.input (a+t) i ∈ Icc (0 : ℝ) 1)
    (hx : ∀ t ∈ Icc 0 H, ∀ i, G.x (a+t) i ∈ Icc (activityRoom (n+4)) 2)
    (hstart : ∀ i j, |G.W a i j| ≤ P.K)
    (hnoise : ∀ t ∈ Icc 0 H, ∀ i j,
      |G.driver (a+t).toNNReal (.inl (i,j))-G.driver a.toNNReal (.inl (i,j))| ≤
        relationNoiseRoom (n+4) P.K) :
    ∀ t ∈ Icc 0 H, ∀ i j,
      |G.W (a+t) i j| ≤ rowEnvelope P.K (rowDecayRoom (n+4)) t := by
  have hχ : P.parameters.χ ≤ 1/(4096*(↑(n+4):ℝ)) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using P.χ_bound
  have hc : P.parameters.c ≤ activityRoom (↑(n+4))/(16*↑(n+4)) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using P.c_bound
  have hf : P.parameters.c ≤ P.K*rowDecayRoom (↑(n+4))/(96*↑(n+4)) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using P.forcing_bound
  simpa only [Nat.cast_add,Nat.cast_ofNat] using
    actual_row_envelope_from P.parameters G hdata ha hH P.K_pos hχ hc hf
      (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hinput)
      (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hx) hstart
      (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hnoise)

theorem joint_clearance (n : ℕ) (P : EnvelopeParameters n)
    (G : PhysicalGlobalData (n + 4) 2 Unit Unit)
    (hdata : G.data = P.parameters.mind.drift)
    {a : ℝ} (ha : 0 ≤ a)
    (hcode : ∀ t ∈ Icc (0 : ℝ) 1, ∃ foreground : Finset (Fin (n + 4)),
      1 ≤ foreground.card ∧ foreground.card ≤ 2 ∧ G.input (a + t) = sensoryCode n foreground)
    (hxlo : ∀ i, 3 * activityRoom (n + 4) / 2 ≤ G.x a i)
    (hxhi : ∀ i, G.x a i ≤ 11 / 10) (hr0 : ∀ i, G.r a i () ≤ 2)
    (hW0 : ∀ i j, |G.W a i j| ≤ P.K)
    (hξx : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      |G.driver (a + s).toNNReal (.inr (.inl i)) -
        G.driver a.toNNReal (.inr (.inl i))| ≤ activityNoiseRoom (n + 4))
    (hξW : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j,
      |G.driver (a + s).toNNReal (.inl (i, j)) - G.driver a.toNNReal (.inl (i, j))| ≤
        relationNoiseRoom (n + 4) (P.K)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ i, activityRoom (n + 4) < G.x (a + t) i ∧ G.x (a + t) i < 2) ∧
      (∀ i j, |G.W (a + t) i j| < 2 * P.K) := by
  have hsize : (4 : ℝ) ≤ n + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm := room_bounds hsize
  have hK := P.K_pos
  have hden : 0 < 2 - activityRoom (n + 4) := by linarith [hm.2]
  have hxu := activity_upper_from G ha hsize hxhi hξx
  have hru := trace_upper_from G ha hsize hxhi hr0 hξx
  let q : C(HorizonTime 1, Fin (n + 4) ⊕ (Fin (n + 4) × Fin (n + 4)) → ℝ) :=
    ⟨fun t k ↦ match k with
      | .inl i => (2 - G.x (a + t) i) / (2 - activityRoom (n + 4))
      | .inr ij => G.W (a + t) ij.1 ij.2 / (2 * P.K), by
        apply continuous_pi
        intro k
        cases k <;>
          dsimp [PhysicalGlobalData.x, PhysicalGlobalData.W, mindActivity, mindRelation] <;>
          fun_prop⟩
  have q0 : ‖q ⟨0, by norm_num, by norm_num⟩‖ < 1 := by
    apply (pi_norm_lt_iff zero_lt_one).mpr
    intro k
    cases k with
    | inl i =>
      change ‖(2 - G.x (a + 0) i) / (2 - activityRoom (n + 4))‖ < 1
      rw [add_zero, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith [hxhi i]) hden)]
      apply (div_lt_one hden).mpr
      linarith [hxlo i, hm.1]
    | inr ij =>
      change ‖G.W (a + 0) ij.1 ij.2 / (2 * P.K)‖ < 1
      rw [add_zero, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (by norm_num) hK)]
      apply (div_lt_one (mul_pos (by norm_num) hK)).mpr
      linarith [hW0 ij.1 ij.2]
  have qbounds (s : HorizonTime 1) (hs : ‖q s‖ ≤ 1) :
      (∀ i, activityRoom (n + 4) ≤ G.x (a + s) i) ∧
      (∀ i j, |G.W (a + s) i j| ≤ 2 * P.K) := by
    constructor
    · intro i
      have hi := (norm_le_pi_norm (q s) (.inl i)).trans hs
      change ‖(2 - G.x (a + s) i) / (2 - activityRoom (n + 4))‖ ≤ 1 at hi
      rw [Real.norm_eq_abs] at hi
      have hh := (div_le_one hden).mp (abs_le.mp hi).2
      linarith
    · intro i j
      have hi := (norm_le_pi_norm (q s) (.inr (i, j))).trans hs
      change ‖G.W (a + s) i j / (2 * P.K)‖ ≤ 1 at hi
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (by norm_num) hK)] at hi
      exact (div_le_one (mul_pos (by norm_num) hK)).mp hi
  have qinside : ∀ s : HorizonTime 1, ‖q s‖ < 1 := by
    by_contra hn
    push Not at hn
    obtain ⟨T, _, hT, hpre⟩ := continuousPath_first_exit (by norm_num : (0 : ℝ) ≤ 1) q q0 hn
    have hclosed (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) :
        (∀ i, activityRoom (n + 4) ≤ G.x (a + s) i) ∧
        (∀ i j, |G.W (a + s) i j| ≤ 2 * P.K) :=
      qbounds ⟨s, hs.1, hs.2.trans T.property.2⟩ (hpre _ hs.2)
    have htargets (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) :
        ∀ i, 2 * activityRoom (n + 4) < G.target i (a + s) := by
      have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans T.property.2⟩
      obtain ⟨fg, hfg1, hfg2, hfg⟩ := hcode s hs1
      exact (targets n P G hdata (a + s) fg hfg1 hfg2 hfg
        (fun i ↦ (hxu s hs1 i).le) (hru s hs1) (hclosed s hs).2).1
    have hinput (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) (i : Fin (n + 4)) :
        G.input (a + s) i ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨fg, _, _, hfg⟩ := hcode s ⟨hs.1, hs.2.trans T.property.2⟩
      rw [hfg]
      exact ⟨(sensory_code_bounds n fg i).1.le, (sensory_code_bounds n fg i).2⟩
    have hrow := row_envelope n P G hdata ha T.property.1 hinput
      (fun s hs i ↦ ⟨(hclosed s hs).1 i,
        (hxu s ⟨hs.1, hs.2.trans T.property.2⟩ i).le⟩) hW0
      (fun s hs ↦ hξW s ⟨hs.1, hs.2.trans T.property.2⟩) T ⟨T.property.1, le_rfl⟩
    have hxT (i : Fin (n + 4)) : activityRoom (n + 4) < G.x (a + T) i :=
      activity_lower_from G ha hsize T.property i (hxlo i) (hξx i)
        (fun s hs ↦ (htargets s ⟨hs.1.le, hs.2⟩ i).le)
    have hwT (i j : Fin (n + 4)) : |G.W (a + T) i j| < 2 * P.K :=
      (hrow i j).trans_lt ((constructed_row_envelope hsize hK).1 T T.property)
    have hstrict : ‖q T‖ < 1 := by
      apply (pi_norm_lt_iff zero_lt_one).mpr
      intro k
      cases k with
      | inl i =>
        change ‖(2 - G.x (a + T) i) / (2 - activityRoom (n + 4))‖ < 1
        rw [Real.norm_eq_abs, abs_of_pos (div_pos (by linarith [hxu T T.property i]) hden)]
        exact (div_lt_one hden).mpr (by linarith [hxT i])
      | inr ij =>
        change ‖G.W (a + T) ij.1 ij.2 / (2 * P.K)‖ < 1
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (by norm_num) hK)]
        exact (div_lt_one (mul_pos (by norm_num) hK)).mpr (hwT ij.1 ij.2)
    exact (ne_of_lt hstrict) hT
  intro t ht
  have hqt := qinside ⟨t, ht⟩
  constructor
  · intro i
    have hi := (norm_le_pi_norm (q ⟨t, ht⟩) (.inl i)).trans_lt hqt
    change ‖(2 - G.x (a + t) i) / (2 - activityRoom (n + 4))‖ < 1 at hi
    rw [Real.norm_eq_abs] at hi
    have hh := (div_lt_one hden).mp (abs_lt.mp hi).2
    exact ⟨by linarith, hxu t ht i⟩
  · intro i j
    have hi := (norm_le_pi_norm (q ⟨t, ht⟩) (.inr (i, j))).trans_lt hqt
    change ‖G.W (a + t) i j / (2 * P.K)‖ < 1 at hi
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (by norm_num) hK)] at hi
    exact (div_lt_one (mul_pos (by norm_num) hK)).mp hi

/-- Unit-age re-entry follows from the closed joint stop. All incoming rows,
traces, and activities are carried, and the values remain arbitrary and live. -/
theorem block_reentry (n : ℕ) (P : EnvelopeParameters n)
    (G : PhysicalGlobalData (n + 4) 2 Unit Unit)
    (hdata : G.data = P.parameters.mind.drift)
    {a : ℝ} (ha : 0 ≤ a)
    (hcode : ∀ t ∈ Icc (0 : ℝ) 1, ∃ foreground : Finset (Fin (n + 4)),
      1 ≤ foreground.card ∧ foreground.card ≤ 2 ∧ G.input (a + t) = sensoryCode n foreground)
    (hxlo : ∀ i, 3 * activityRoom (n + 4) / 2 ≤ G.x a i)
    (hxhi : ∀ i, G.x a i ≤ 11 / 10) (hr0 : ∀ i, G.r a i () ≤ 2)
    (hW0 : ∀ i j, |G.W a i j| ≤ P.K)
    (hξx : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      |G.driver (a + s).toNNReal (.inr (.inl i)) -
        G.driver a.toNNReal (.inr (.inl i))| ≤ activityNoiseRoom (n + 4))
    (hξW : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j,
      |G.driver (a + s).toNNReal (.inl (i, j)) - G.driver a.toNNReal (.inl (i, j))| ≤
        relationNoiseRoom (n + 4) (P.K)) :
    (∀ i, 3 * activityRoom (n + 4) / 2 ≤ G.x (a + 1) i ∧ G.x (a + 1) i ≤ 11 / 10) ∧
    (∀ i, G.r (a + 1) i () ≤ 2) ∧ (∀ i j, |G.W (a + 1) i j| < P.K) := by
  have hsize : (4 : ℝ) ≤ n + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hclear := joint_clearance n P G hdata ha hcode hxlo hxhi hr0 hW0 hξx hξW
  have hru := trace_upper_from G ha hsize hxhi hr0 hξx
  have htarget (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∀ i, 2 * activityRoom (n + 4) ≤ G.target i (a + s) := by
    obtain ⟨fg, hl, hu, hfg⟩ := hcode s hs
    have h := targets n P G hdata (a + s) fg hl hu hfg
      (fun i ↦ ((hclear s hs).1 i).2.le) (hru s hs)
      (fun i j ↦ ((hclear s hs).2 i j).le)
    exact fun i ↦ (h.1 i).le
  have hν : 20 ≤ G.data.activity.ν := by rw [hdata]; exact P.parameters.ν_lower
  refine ⟨fun i ↦ activity_reentry_from G ha hsize hν i (hxlo i) (hxhi i)
    (hξx i) (fun s hs ↦ htarget s ⟨hs.1.le, hs.2⟩ i), hru 1 ⟨by norm_num, le_rfl⟩, ?_⟩
  have hinput (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin (n + 4)) :
      G.input (a + s) i ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨fg, _, _, hfg⟩ := hcode s hs
    rw [hfg]
    exact ⟨(sensory_code_bounds n fg i).1.le, (sensory_code_bounds n fg i).2⟩
  have hrow := row_envelope n P G hdata ha (by norm_num : (0 : ℝ) ≤ 1) hinput
    (fun s hs i ↦ ⟨((hclear s hs).1 i).1.le, ((hclear s hs).1 i).2.le⟩) hW0 hξW
    1 ⟨by norm_num, le_rfl⟩
  exact fun i j ↦ (hrow i j).trans_lt
    (constructed_row_envelope hsize (P.K_pos)).2


end
end MindFormal.A695LogicPaper.PrivatePaper
