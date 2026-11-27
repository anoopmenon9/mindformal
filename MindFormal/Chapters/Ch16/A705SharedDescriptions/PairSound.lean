import MindFormal.Chapters.Ch16.A705SharedDescriptions.PairPhase

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29 part 6: soundness of a checked phase on the actual sharp path of a pair mind. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped NNReal

set_option maxHeartbeats 1000000 in
-- the soundness proof assembles many interval estimates in one elaboration
/-- A checked phase is sound: on a pair mind's sharp path with every innovation within
`10⁻⁶` through the horizon and the received input in the phase's band, bands at the phase's
entry give the box throughout the phase, the exponential mixtures of the entering bands with
the target bands at every time of the phase, and the computed bands at its end. -/
theorem phase_sound {k : Bool} (G : SharpPath 3 2 Unit Unit) (hG : G.data = pairDrift k) {H : ℝ}
    (S : PairBands) (P : PairPhase) (hc : PairPhase.Check S P) (hbH : (P.b : ℝ) ≤ H)
    (hξ : ∀ t ∈ Icc (0 : ℝ) H, ∀ c, |G.driver t.toNNReal c| ≤ 1 / 10 ^ 6)
    (he : (P.el : ℝ) ≤ Real.exp (-4 * ((P.b : ℝ) - P.a)) ∧ Real.exp (-4 * ((P.b : ℝ) - P.a)) ≤ P.eh)
    (hu : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, (P.ul i : ℝ) ≤ G.input s i ∧ G.input s i ≤ P.uh i)
    (hS : BandsAt G S P.a) :
    BandsAt G (PairPhase.next S P) P.b ∧
    (∀ t ∈ Icc (P.a : ℝ) P.b, ∀ i,
      (P.Xl i : ℝ) < mindActivity (G.state t) i ∧ mindActivity (G.state t) i < P.Xh i) ∧
    (∀ t ∈ Icc (P.a : ℝ) P.b, ∀ i,
      Real.exp (-4 * (t - P.a)) * S.ml i + (1 - Real.exp (-4 * (t - P.a))) * PairPhase.Tl P i ≤
        G.targetConv i t ∧
      G.targetConv i t ≤
        Real.exp (-4 * (t - P.a)) * S.mh i + (1 - Real.exp (-4 * (t - P.a))) * PairPhase.Th P i) := by
  obtain ⟨ha0, hab, hxc, hwc⟩ := hc
  have ha0' : (0 : ℝ) ≤ P.a := by exact_mod_cast ha0
  have hab' : (P.a : ℝ) ≤ P.b := by exact_mod_cast hab
  have hpw : ((PairPhase.pw : ℚ) : ℝ) = 1 / 10 ^ 6 := by norm_num [PairPhase.pw]
  have hxc' (i : Fin 3) : (P.Xl i : ℝ) < min (S.ml i : ℝ) (PairPhase.Tl P i) - 2 * (1 / 10 ^ 6) ∧
      max (S.mh i : ℝ) (PairPhase.Th P i) + 2 * (1 / 10 ^ 6) < P.Xh i := by
    rw [← hpw]; exact_mod_cast hxc i
  have hwc' (i j : Fin 3) : (P.Wl i j : ℝ) < S.wl i j + min 0 ((PairPhase.Fl S P i j : ℝ) * (P.b - P.a)) -
      1 / 10 ^ 6 ∧ (S.wh i j : ℝ) + max 0 ((PairPhase.Fh S P i j : ℝ) * (P.b - P.a)) + 1 / 10 ^ 6 <
      P.Wh i j := by
    rw [← hpw]; exact_mod_cast hwc i j
  have hν : G.data.activity.ν = 4 := by rw [hG]; exact pair_nu k
  -- the monitored box
  let Q : ℝ → Prop := fun s ↦
    (∀ i, (P.Xl i : ℝ) < mindActivity (G.state s) i ∧ mindActivity (G.state s) i < P.Xh i) ∧
    (∀ i j, (P.Wl i j : ℝ) < mindRelation (G.state s) i j ∧ mindRelation (G.state s) i j < P.Wh i j)
  have hxcont (i : Fin 3) : Continuous fun s ↦ mindActivity (G.state s) i :=
    (continuous_apply _).comp G.state.continuous
  have hWcont (i j : Fin 3) : Continuous fun s ↦ mindRelation (G.state s) i j :=
    (continuous_apply _).comp G.state.continuous
  have hQo : IsOpen {s | Q s} := by
    have h1 : IsOpen (⋂ i : Fin 3, {s | (P.Xl i : ℝ) < mindActivity (G.state s) i} ∩
        {s | mindActivity (G.state s) i < P.Xh i}) :=
      isOpen_iInter_of_finite fun i ↦
        (isOpen_lt continuous_const (hxcont i)).inter (isOpen_lt (hxcont i) continuous_const)
    have h2 : IsOpen (⋂ i : Fin 3, ⋂ j : Fin 3, {s | (P.Wl i j : ℝ) < mindRelation (G.state s) i j} ∩
        {s | mindRelation (G.state s) i j < P.Wh i j}) :=
      isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
        (isOpen_lt continuous_const (hWcont i j)).inter (isOpen_lt (hWcont i j) continuous_const)
    convert h1.inter h2 using 1
    ext s
    simp only [Q, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  have hQc : IsClosed {s | ¬ Q s} := by
    have := hQo.isClosed_compl
    rwa [Set.compl_ofPred] at this
  -- traces from the box on [a, s]
  have htr : ∀ s ∈ Icc (P.a : ℝ) P.b, (∀ s' ∈ Icc (P.a : ℝ) s, Q s') → ∀ j,
      ((PairPhase.Rl S P j : ℚ) : ℝ) ≤ mindTrace (G.state s) j () ∧
        mindTrace (G.state s) j () ≤ (PairPhase.Rh S P j : ℝ) := by
    intro s hs hQ j
    constructor
    · apply trace_lower_of G ha0' hs.1 j ()
      · have : ((PairPhase.Rl S P j : ℚ) : ℝ) ≤ S.rl j := by
          simp only [PairPhase.Rl]; push_cast; exact min_le_left _ _
        exact this.trans (hS.2.2 j).1
      · intro s' hs'
        have hq := (hQ s' hs').1 j
        have hx0 := (G.physical s').1 j
        simp only [PairPhase.Rl, PairPhase.X0]; push_cast
        exact (min_le_right _ _).trans (max_le hq.1.le hx0)
    · apply trace_upper_of G ha0' hs.1 j ()
      · have : (S.rh j : ℝ) ≤ ((PairPhase.Rh S P j : ℚ) : ℝ) := by
          simp only [PairPhase.Rh]; push_cast; exact le_max_left _ _
        exact (hS.2.2 j).2.trans this
      · intro s' hs'
        have hq := (hQ s' hs').1 j
        simp only [PairPhase.Rh]; push_cast
        exact hq.2.le.trans (le_max_right _ _)
  -- the target and link-drift bands from the box
  have hband : ∀ s ∈ Ico (P.a : ℝ) P.b, (∀ s' ∈ Icc (P.a : ℝ) s, Q s') →
      (∀ i, (PairPhase.Tl P i : ℝ) ≤ G.target i s ∧ G.target i s ≤ PairPhase.Th P i) ∧
      (∀ i j, (PairPhase.Fl S P i j : ℝ) ≤
          assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) ∧
        assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) ≤
          PairPhase.Fh S P i j) := by
    intro s hs hQ
    have hQs := hQ s ⟨hs.1, le_rfl⟩
    have h := pair_box_bands k S P (G.state s) (G.input s) (G.pulse s)
      (fun i ↦ ⟨by simp only [PairPhase.X0]; push_cast; exact max_le (hQs.1 i).1.le ((G.physical s).1 i),
        (hQs.1 i).2.le⟩)
      (fun i j ↦ ⟨(hQs.2 i j).1.le, (hQs.2 i j).2.le⟩)
      (htr s ⟨hs.1, hs.2.le⟩ hQ) (fun j ↦ (G.physical s).2 j ()) (hu s hs) (G.pulse_mem s)
    unfold SharpPath.target
    rw [hG]
    exact h
  -- the carried quantities at σ from the box before σ
  have hkey : ∀ σ ∈ Icc (P.a : ℝ) P.b, (∀ s ∈ Ico (P.a : ℝ) σ, Q s) →
      (∀ i, Real.exp (-4 * (σ - P.a)) * S.ml i + (1 - Real.exp (-4 * (σ - P.a))) * PairPhase.Tl P i ≤
          G.targetConv i σ ∧
        G.targetConv i σ ≤
          Real.exp (-4 * (σ - P.a)) * S.mh i + (1 - Real.exp (-4 * (σ - P.a))) * PairPhase.Th P i) ∧
      (∀ i j, (S.wl i j : ℝ) + PairPhase.Fl S P i j * (σ - P.a) ≤
          mindRelation (G.state σ) i j - G.driver σ.toNNReal (.inl (i, j)) ∧
        mindRelation (G.state σ) i j - G.driver σ.toNNReal (.inl (i, j)) ≤
          (S.wh i j : ℝ) + PairPhase.Fh S P i j * (σ - P.a)) := by
    intro σ hσ hQ
    have hQ' : ∀ s ∈ Ico (P.a : ℝ) σ, ∀ s' ∈ Icc (P.a : ℝ) s, Q s' :=
      fun s hs s' hs' ↦ hQ s' ⟨hs'.1, hs'.2.trans_lt hs.2⟩
    have hσ0 : 0 ≤ σ := ha0'.trans hσ.1
    constructor
    · intro i
      have hTi := G.target_integrable i hσ0
      have hT1 : IntervalIntegrable (G.target i) volume 0 P.a :=
        hTi.mono_set (by rw [uIcc_of_le ha0', uIcc_of_le hσ0]; exact Icc_subset_Icc le_rfl hσ.1)
      have hT2 : IntervalIntegrable (G.target i) volume P.a (P.a + (σ - P.a)) := by
        rw [add_sub_cancel]
        exact hTi.mono_set (by rw [uIcc_of_le hσ.1, uIcc_of_le hσ0]; exact Icc_subset_Icc ha0' le_rfl)
      have hrest := A595Carried.expConv_restart (ν := G.data.activity.ν)
        (x := mindActivity (G.state 0) i) (G.target i) hT1 hT2
      rw [add_sub_cancel] at hrest
      have hint : IntervalIntegrable (fun w ↦ G.target i (P.a + w)) volume 0 (σ - P.a) := by
        have := hT2.comp_add_left (P.a : ℝ)
        simpa only [sub_self, add_sub_cancel_left] using this
      have hb := expConv_band (x₀ := G.targetConv i P.a) G.data.activity.ν_pos
        (sub_nonneg.mpr hσ.1) hint
        (fun w hw ↦ ((hband (P.a + w) ⟨by linarith [hw.1], by linarith [hw.2, hσ.2]⟩
          (hQ' _ ⟨by linarith [hw.1], by linarith [hw.2]⟩)).1 i).1)
        (fun w hw ↦ ((hband (P.a + w) ⟨by linarith [hw.1], by linarith [hw.2, hσ.2]⟩
          (hQ' _ ⟨by linarith [hw.1], by linarith [hw.2]⟩)).1 i).2)
      have hm := hS.1 i
      have hconv : G.targetConv i σ = expConv G.data.activity.ν (G.targetConv i P.a)
          (fun w ↦ G.target i (P.a + w)) (σ - P.a) := hrest
      rw [hconv]
      rw [hν] at hb ⊢
      have he0 : 0 ≤ Real.exp (-4 * (σ - P.a)) := (Real.exp_pos _).le
      constructor <;> nlinarith [hb.1, hb.2, hm.1, hm.2]
    · intro i j
      have hinc := G.increment (.inl (i, j)) rfl ha0' hσ.1
      have hint := G.drift_integrable (.inl (i, j)) ha0' hσ.1
      have hlo : (PairPhase.Fl S P i j : ℝ) * (σ - P.a) ≤ ∫ s in (P.a : ℝ)..σ,
          assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) := by
        have := intervalIntegral.integral_mono_on_of_le_Ioo hσ.1 intervalIntegrable_const hint
          (fun s hs ↦ ((hband s ⟨hs.1.le, hs.2.trans_le hσ.2⟩ (hQ' s ⟨hs.1.le, hs.2⟩)).2 i j).1)
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        linarith
      have hhi : ∫ s in (P.a : ℝ)..σ,
          assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) ≤
            (PairPhase.Fh S P i j : ℝ) * (σ - P.a) := by
        have := intervalIntegral.integral_mono_on_of_le_Ioo hσ.1 hint intervalIntegrable_const
          (fun s hs ↦ ((hband s ⟨hs.1.le, hs.2.trans_le hσ.2⟩ (hQ' s ⟨hs.1.le, hs.2⟩)).2 i j).2)
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        linarith
      have hw := hS.2.1 i j
      change G.state σ (.inl (i, j)) - G.state P.a (.inl (i, j)) = _ at hinc
      change (S.wl i j : ℝ) ≤ G.state P.a (.inl (i, j)) - G.driver (P.a : ℝ).toNNReal (.inl (i, j)) ∧
        G.state P.a (.inl (i, j)) - G.driver (P.a : ℝ).toNNReal (.inl (i, j)) ≤ S.wh i j at hw
      change (S.wl i j : ℝ) + _ ≤ G.state σ (.inl (i, j)) - G.driver σ.toNNReal (.inl (i, j)) ∧
        G.state σ (.inl (i, j)) - G.driver σ.toNNReal (.inl (i, j)) ≤ _
      constructor <;> linarith [hw.1, hw.2]
  -- continuous induction
  have hQall : ∀ s ∈ Icc (P.a : ℝ) P.b, Q s := by
    apply bootstrap_Icc Q hQc
    intro σ hσ hbefore
    obtain ⟨hm, hw⟩ := hkey σ hσ hbefore
    have hσ0 : 0 ≤ σ := ha0'.trans hσ.1
    have hσH : σ ≤ H := hσ.2.trans hbH
    have he0 : 0 ≤ Real.exp (-4 * (σ - P.a)) := (Real.exp_pos _).le
    have he1 : Real.exp (-4 * (σ - P.a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hσ.1])
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · have hnear := G.activity_near_targetConv i (t1 := H) (ϖ := 1 / 10 ^ 6)
        (fun s hs ↦ hξ s hs _) σ ⟨hσ0, hσH⟩
      have hm' := hm i
      have hc' := hxc' i
      have hmin : min (S.ml i : ℝ) (PairPhase.Tl P i) ≤ Real.exp (-4 * (σ - P.a)) * S.ml i +
          (1 - Real.exp (-4 * (σ - P.a))) * PairPhase.Tl P i := by
        have h1 := min_le_left (S.ml i : ℝ) (PairPhase.Tl P i)
        have h2 := min_le_right (S.ml i : ℝ) (PairPhase.Tl P i)
        nlinarith
      have hmax : Real.exp (-4 * (σ - P.a)) * S.mh i + (1 - Real.exp (-4 * (σ - P.a))) *
          PairPhase.Th P i ≤ max (S.mh i : ℝ) (PairPhase.Th P i) := by
        have h1 := le_max_left (S.mh i : ℝ) (PairPhase.Th P i)
        have h2 := le_max_right (S.mh i : ℝ) (PairPhase.Th P i)
        nlinarith
      rw [abs_le] at hnear
      constructor <;> linarith [hm'.1, hm'.2, hnear.1, hnear.2, hc'.1, hc'.2]
    · have hw' := hw i j
      have hc' := hwc' i j
      have hξij := hξ σ ⟨hσ0, hσH⟩ (.inl (i, j))
      rw [abs_le] at hξij
      have hFl : min 0 ((PairPhase.Fl S P i j : ℝ) * (P.b - P.a)) ≤
          (PairPhase.Fl S P i j : ℝ) * (σ - P.a) := by
        rcases le_total 0 (PairPhase.Fl S P i j : ℝ) with h | h
        · exact (min_le_left _ _).trans (mul_nonneg h (by linarith [hσ.1]))
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left (by linarith [hσ.2]) h)
      have hFh : (PairPhase.Fh S P i j : ℝ) * (σ - P.a) ≤
          max 0 ((PairPhase.Fh S P i j : ℝ) * (P.b - P.a)) := by
        rcases le_total 0 (PairPhase.Fh S P i j : ℝ) with h | h
        · exact (mul_le_mul_of_nonneg_left (by linarith [hσ.2]) h).trans (le_max_right _ _)
        · have : (PairPhase.Fh S P i j : ℝ) * (σ - P.a) ≤ 0 := by nlinarith [hσ.1]
          exact this.trans (le_max_left _ _)
      constructor <;> linarith [hw'.1, hw'.2, hξij.1, hξij.2, hc'.1, hc'.2]
  have hkeyall : ∀ t ∈ Icc (P.a : ℝ) P.b, _ := fun t ht ↦
    hkey t ht (fun s hs ↦ hQall s ⟨hs.1, hs.2.le.trans ht.2⟩)
  have hb : (P.b : ℝ) ∈ Icc (P.a : ℝ) P.b := ⟨hab', le_rfl⟩
  refine ⟨⟨fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩, fun t ht i ↦ (hQall t ht).1 i,
    fun t ht i ↦ (hkeyall t ht).1 i⟩
  · have h := (hkeyall P.b hb).1 i
    simp only [PairPhase.next]
    push_cast
    have hel := he.1
    have heh := he.2
    constructor
    · rcases le_total (S.ml i : ℝ) (PairPhase.Tl P i) with h' | h'
      · exact (min_le_right _ _).trans (by nlinarith [h.1])
      · exact (min_le_left _ _).trans (by nlinarith [h.1])
    · rcases le_total (S.mh i : ℝ) (PairPhase.Th P i) with h' | h'
      · exact (by nlinarith [h.2] : _ ≤ _).trans (le_max_left _ _)
      · exact (by nlinarith [h.2] : _ ≤ _).trans (le_max_right _ _)
  · have h := (hkeyall P.b hb).2 i j
    simp only [PairPhase.next]
    push_cast
    exact h
  · have h := htr P.b hb (fun s hs ↦ hQall s hs) i
    simp only [PairPhase.next]
    exact h

end
end MindFormal.A705SharedDescriptions
