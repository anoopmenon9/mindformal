import MindFormal.Tools.A735HeldSurvival.HeldRace
import MindFormal.Run.GroupsWorld.NativeMargins
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G21, RT1.7's transfer to the moving mind. On a certificate event the actual
qualification reads stay within `E` of the noisy reference less its
requirement, from an eligible start, with no unoffered action.
Then the actual native first act and deferral are bracketed, pathwise, by the
reference's raised and lowered first hits, and their probabilities by the
evaluated survival integrals and products, up to the certificate's failure. -/

namespace MindFormal.A735HeldSurvival
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open MindFormal.A699Shared
open scoped NNReal ENNReal

section Search
variable {M : ℕ} {guard score : ℝ → Fin M → ℝ} {r H : ℝ}

/-- A raised own hit before every lowered rival forces the actual first act. -/
theorem search_wins (Sr : NativeSearch guard score r H) (hr : r = 0) (S : Finset (Fin M))
    (X : Fin M → ℝ → ℝ) (b : Fin M → ℝ) (err : ℝ)
    (hcert : ∀ t ∈ Icc 0 H, ∀ j ∈ S, |guard t j - (X j t - b j)| ≤ err)
    (hun : ∀ t w, Sr.event = some (t, w) → w ∈ S) (i : Fin M) (hi : i ∈ S)
    {s : ℝ} (hs : s ∈ Icc 0 H) (hX : b i + err ≤ X i s)
    (hriv : ∀ j ∈ S, j ≠ i → ∀ u ∈ Icc 0 s, X j u < b j - err) :
    ∃ t, Sr.event = some (t, i) := by
  have hgi : 0 ≤ guard s i := by
    have := (abs_le.mp (hcert s hs i hi)).1
    linarith
  cases he : Sr.event with
  | none =>
    exact absurd hgi (not_le.mpr (Sr.deferred he s (by rw [hr]; exact hs) i))
  | some p =>
    obtain ⟨t, w⟩ := p
    have ha := Sr.attained t w he
    rw [hr] at ha
    have hts : t ≤ s := by
      by_contra hn
      exact absurd hgi (not_le.mpr (Sr.earliest t w he s (by rw [hr]; exact hs.1)
        (lt_of_not_ge hn) i))
    have htH : t ∈ Icc 0 H := ⟨ha.1, ha.2.1⟩
    have hw : w = i := by
      by_contra hwi
      have hwS := hun t w he
      have hc := (abs_le.mp (hcert t htH w hwS)).2
      have hx := hriv w hwS hwi t ⟨ha.1, hts⟩
      linarith [ha.2.2]
    exact ⟨t, by rw [hw]⟩

/-- An actual first act satisfies the lowered own hit and raised rival survival. -/
theorem search_won (Sr : NativeSearch guard score r H) (hr : r = 0) (S : Finset (Fin M))
    (X : Fin M → ℝ → ℝ) (b : Fin M → ℝ) (err : ℝ)
    (hcert : ∀ t ∈ Icc 0 H, ∀ j ∈ S, |guard t j - (X j t - b j)| ≤ err)
    (hun : ∀ t w, Sr.event = some (t, w) → w ∈ S) (i : Fin M) {t : ℝ}
    (he : Sr.event = some (t, i)) :
    i ∈ S ∧ t ∈ Icc 0 H ∧ b i - err ≤ X i t ∧
      ∀ j ∈ S, j ≠ i → ∀ u ∈ Ico 0 t, X j u < b j + err := by
  have ha := Sr.attained t i he
  rw [hr] at ha
  have htH : t ∈ Icc 0 H := ⟨ha.1, ha.2.1⟩
  have hiS : i ∈ S := hun t i he
  refine ⟨hiS, htH, ?_, fun j hj _ u hu ↦ ?_⟩
  · have := (abs_le.mp (hcert t htH i hiS)).2
    linarith [ha.2.2]
  · have hg := Sr.earliest t i he u (by rw [hr]; exact hu.1) hu.2 j
    have := (abs_le.mp (hcert u ⟨hu.1, hu.2.le.trans htH.2⟩ j hj)).1
    linarith

/-- Lowered requirements never reached force deferral. -/
theorem search_defers (Sr : NativeSearch guard score r H) (hr : r = 0) (S : Finset (Fin M))
    (X : Fin M → ℝ → ℝ) (b : Fin M → ℝ) (err : ℝ)
    (hcert : ∀ t ∈ Icc 0 H, ∀ j ∈ S, |guard t j - (X j t - b j)| ≤ err)
    (hun : ∀ t w, Sr.event = some (t, w) → w ∈ S)
    (hlow : ∀ j ∈ S, ∀ u ∈ Icc 0 H, X j u < b j - err) : Sr.event = none := by
  cases he : Sr.event with
  | none => rfl
  | some p =>
    obtain ⟨t, w⟩ := p
    have ha := Sr.attained t w he
    rw [hr] at ha
    have htH : t ∈ Icc 0 H := ⟨ha.1, ha.2.1⟩
    have hw := hun t w he
    have hc := (abs_le.mp (hcert t htH w hw)).2
    have := hlow w hw t htH
    linarith [ha.2.2]

/-- Actual deferral keeps every raised requirement unreached. -/
theorem search_deferred (Sr : NativeSearch guard score r H) (hr : r = 0) (S : Finset (Fin M))
    (X : Fin M → ℝ → ℝ) (b : Fin M → ℝ) (err : ℝ)
    (hcert : ∀ t ∈ Icc 0 H, ∀ j ∈ S, |guard t j - (X j t - b j)| ≤ err)
    (he : Sr.event = none) : ∀ j ∈ S, ∀ u ∈ Icc 0 H, X j u < b j + err := by
  intro j hj u hu
  have hg := Sr.deferred he u (by rw [hr]; exact hu) j
  have := (abs_le.mp (hcert u hu j hj)).1
  linarith

end Search

theorem levelHit_le_of {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous fun t ↦ X t ω) {c : ℝ} {t : ℝ≥0} (h : c ≤ X t ω) :
    levelHit X c ω ≤ t :=
  (levelHit_le_iff hc c t).mpr ⟨t, le_rfl, h⟩

theorem lt_of_levelHit {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous fun t ↦ X t ω) {c : ℝ} {u : ℝ≥0}
    (h : (u : ℝ≥0∞) < levelHit X c ω) : X u ω < c := by
  by_contra hn
  exact (not_le.mpr h) (levelHit_le_of hc (le_of_not_gt hn))

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- The reference process of option `j`: its own held reflected path from rest. -/
def refPath {K : Type*} {𝒢 : Filtration ℝ≥0 mΩ} {R : K → ℝ≥0 → Ω → ℝ}
    (hR : BrownianFiltration μ 𝒢 R) (ν : ℝ≥0) (T ς : K → ℝ) (j : K) (t : ℝ) (ω : Ω) : ℝ :=
  heldGlobal ν (T j) (ς j) (optionSource hR j) (optionSource_continuous hR j) t.toNNReal ω

theorem certificate_failure {good : Set Ω} (hgood : MeasurableSet good) {Q : ℝ}
    (hQ : 1 - Q ≤ μ.real good) : μ.real goodᶜ ≤ Q := by
  rw [measureReal_compl hgood, probReal_univ]
  linarith

variable {K : Type*} [Fintype K] [DecidableEq K] {𝒢 : Filtration ℝ≥0 mΩ}
  {R : K → ℝ≥0 → Ω → ℝ}

/-- Amplitudes off the offered menu are irrelevant; give them a positive value. -/
def menuAmplitude (S : Finset K) (ς : K → ℝ) (j : K) : ℝ := if j ∈ S then ς j else 1

/-- Requirements with the candidate's shifted by `d` and every offered rival's by `e`. -/
def shiftedNeed (S : Finset K) (b : K → ℝ) (i : K) (d e : ℝ) (j : K) : ℝ :=
  if j = i then b i + d else if j ∈ S then b j + e else 1

omit [Fintype K] in
theorem menuAmplitude_pos {S : Finset K} {ς : K → ℝ} (hς : ∀ j ∈ S, 0 < ς j) (j : K) :
    0 < menuAmplitude S ς j := by
  unfold menuAmplitude
  split_ifs with h
  · exact hς j h
  · exact one_pos

omit [Fintype K] in
theorem shiftedNeed_pos {S : Finset K} {b : K → ℝ} {i : K} (hi : i ∈ S) {d e : ℝ}
    (hd : ∀ j ∈ S, 0 < b j + d) (he : ∀ j ∈ S, 0 < b j + e) (j : K) :
    0 < shiftedNeed S b i d e j := by
  unfold shiftedNeed
  split_ifs with h1 h2
  · exact hd i hi
  · exact he j h2
  · exact one_pos

omit [IsProbabilityMeasure μ] [Fintype K] in
theorem refHit_eq (hR : BrownianFiltration μ 𝒢 R) (ν : ℝ≥0) (T : K → ℝ) {S : Finset K}
    (ς : K → ℝ) (b : K → ℝ) {i : K} (d e : ℝ) {j : K} (hj : j ∈ S) (ω : Ω) :
    raceHit hR ν T (menuAmplitude S ς) (shiftedNeed S b i d e) j ω =
      levelHit (heldGlobal ν (T j) (ς j) (optionSource hR j) (optionSource_continuous hR j))
        (if j = i then b i + d else b j + e) ω := by
  unfold raceHit heldHit menuAmplitude shiftedNeed
  by_cases hji : j = i
  · subst hji
    simp only [hj, ite_true]
  · simp only [hj, hji, ite_true, ite_false]

set_option maxHeartbeats 1000000 in
-- Two coupled events, their pathwise brackets and two evaluated menu races.
/-- RT1.7, first winner: the raised/lowered survival integrals bound the actual
native first act in both directions, up to the certificate's failure `Q`. -/
theorem native_first_bounds (r : GroupsWorld.ObservedContinuation μ ℱ A N n V Λ J) (a : A)
    (H : ℝ≥0) (k : ℕ) {R : Fin (N a) → ℝ≥0 → Ω → ℝ} {𝒢 : Filtration ℝ≥0 mΩ}
    (hR : BrownianFiltration μ 𝒢 R) (ν : ℝ≥0) (T ς b : Fin (N a) → ℝ)
    (S : Finset (Fin (N a))) (hς : ∀ j ∈ S, 0 < ς j) {err : ℝ} (herr : 0 ≤ err)
    (hneed : ∀ j ∈ S, err < b j) {good : Set Ω} (hgood : MeasurableSet good) {Q : ℝ}
    (hQ : 1 - Q ≤ μ.real good)
    (released : ∀ ω ∈ good, r.nativeRelease H ω a false k = 0)
    (cert : ∀ ω ∈ good, ∀ t ∈ Icc 0 (H : ℝ), ∀ j ∈ S,
      |r.nativeGuard H ω a false t j - (refPath hR ν T ς j t ω - b j)| ≤ err)
    (offered : ∀ ω ∈ good, ∀ t w, (r.nativeSearch H ω a false k).event = some (t, w) → w ∈ S)
    (i : Fin (N a)) (hi : i ∈ S) :
    (∫ t in (0 : ℝ)..H, heldF ν (T i) (ς i) (b i + err) t *
        ∏ j ∈ S.erase i, heldS ν (T j) (ς j) (b j - err) t) - Q ≤
      μ.real {ω | ∃ t, (r.nativeSearch H ω a false k).event = some (t, i)} ∧
    μ.real {ω | ∃ t, (r.nativeSearch H ω a false k).event = some (t, i)} ≤
      (∫ t in (0 : ℝ)..H, heldF ν (T i) (ς i) (b i - err) t *
        ∏ j ∈ S.erase i, heldS ν (T j) (ς j) (b j + err) t) + Q := by
  have hςm := menuAmplitude_pos hς
  have hup := shiftedNeed_pos (b := b) hi (d := err) (e := -err)
    (fun j hj ↦ by linarith [hneed j hj]) (fun j hj ↦ by linarith [hneed j hj])
  have hdn := shiftedNeed_pos (b := b) hi (d := -err) (e := err)
    (fun j hj ↦ by linarith [hneed j hj]) (fun j hj ↦ by linarith [hneed j hj])
  have hfail := certificate_failure hgood hQ
  let X : Fin (N a) → ℝ≥0 → Ω → ℝ := fun j ↦
    heldGlobal ν (T j) (ς j) (optionSource hR j) (optionSource_continuous hR j)
  have hXc (j) (ω : Ω) : Continuous fun t ↦ X j t ω := heldGlobal_continuous _ ν _ _ ω
  have hX0 (j) (ω : Ω) : X j 0 ω = 0 := globalScalar_zero ν _ le_rfl _ _
  let win := {ω | ∃ t, (r.nativeSearch H ω a false k).event = some (t, i)}
  -- lower bound
  let Aup := menuFirst (raceHit hR ν T (menuAmplitude S ς) (shiftedNeed S b i err (-err))) S i H
    fun _ ↦ true
  have hAup : Aup ∩ good ⊆ win := by
    rintro ω ⟨⟨h1, h2⟩, hg⟩
    rw [refHit_eq hR ν T ς b err (-err) hi ω] at h1 h2
    simp only [ite_true] at h1 h2
    obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, levelHit (X i) (b i + err) ω = s :=
      ⟨_, (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top h1)).symm⟩
    have hsH : s ≤ H := by
      have h1' : levelHit (X i) (b i + err) ω ≤ H := h1
      rw [hs] at h1'
      exact ENNReal.coe_le_coe.mp h1'
    have hcon : X i s ω = b i + err := levelHit_contact (hXc i ω)
      ((hX0 i ω).trans_le (by linarith [hneed i hi])) hs
    apply search_wins (r.nativeSearch H ω a false k) (released ω hg) S
      (fun j t ↦ refPath hR ν T ς j t ω) b err (cert ω hg) (offered ω hg) i hi
      (s := s) ⟨s.coe_nonneg, by exact_mod_cast hsH⟩
    · change b i + err ≤ X i (s : ℝ).toNNReal ω
      rw [Real.toNNReal_coe, hcon]
    · intro j hj hji u hu
      have hlt := h2 j hj hji
      rw [refHit_eq hR ν T ς b err (-err) hj ω] at hlt
      simp only [hji, ite_false] at hlt
      have hu' : (u.toNNReal : ℝ≥0∞) < levelHit (X j) (b j + -err) ω := by
        refine lt_of_le_of_lt ?_ hlt
        change (u.toNNReal : ℝ≥0∞) ≤ levelHit (X i) (b i + err) ω
        rw [hs]
        exact ENNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hu.2)
      have := lt_of_levelHit (hXc j ω) hu'
      change X j u.toNNReal ω < b j - err
      linarith
  have hlow : μ.real Aup - Q ≤ μ.real win := by
    have h1 : μ Aup ≤ μ win + μ goodᶜ := by
      calc μ Aup ≤ μ ((Aup ∩ good) ∪ goodᶜ) := measure_mono fun ω hω ↦ by
            by_cases hg : ω ∈ good
            · exact Or.inl ⟨hω, hg⟩
            · exact Or.inr hg
        _ ≤ μ (Aup ∩ good) + μ goodᶜ := measure_union_le _ _
        _ ≤ μ win + μ goodᶜ := add_le_add_left (measure_mono hAup) _
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
      measure_ne_top _ _⟩) h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
    change μ.real Aup ≤ μ.real win + μ.real goodᶜ at h2
    linarith
  have hAupv : μ.real Aup = ∫ t in (0 : ℝ)..H, heldF ν (T i) (ς i) (b i + err) t *
      ∏ j ∈ S.erase i, heldS ν (T j) (ς j) (b j - err) t := by
    rw [held_menu_first hR ν T hςm hup S i H]
    congr 1
    funext t
    simp only [menuAmplitude, shiftedNeed, hi, ite_true]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
    simp only [hjS, hji, ite_true, ite_false, sub_eq_add_neg]
  -- upper bound
  let Adn := menuFirst (raceHit hR ν T (menuAmplitude S ς) (shiftedNeed S b i (-err) err)) S i H
    fun _ ↦ false
  have hAdn : win ∩ good ⊆ Adn := by
    rintro ω ⟨⟨t, ht⟩, hg⟩
    obtain ⟨-, htH, hown, hriv⟩ := search_won (r.nativeSearch H ω a false k) (released ω hg) S
      (fun j t ↦ refPath hR ν T ς j t ω) b err (cert ω hg) (offered ω hg) i ht
    have hhit : levelHit (X i) (b i + -err) ω ≤ t.toNNReal := by
      apply levelHit_le_of (hXc i ω)
      have : b i - err ≤ X i t.toNNReal ω := hown
      linarith
    refine ⟨?_, fun j hj hji ↦ ?_⟩
    · rw [refHit_eq hR ν T ς b (-err) err hi ω]
      simp only [ite_true]
      exact hhit.trans (ENNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr htH.2))
    · rw [refHit_eq hR ν T ς b (-err) err hi ω, refHit_eq hR ν T ς b (-err) err hj ω]
      simp only [hji, ite_true, ite_false, Bool.false_eq_true]
      refine hhit.trans (le_of_not_gt fun hlt ↦ ?_)
      obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, levelHit (X j) (b j + err) ω = v :=
        ⟨_, (ENNReal.coe_toNNReal (ne_top_of_lt hlt)).symm⟩
      rw [hv] at hlt
      have hvt : (v : ℝ) < t := by
        have := ENNReal.coe_lt_coe.mp hlt
        exact (Real.lt_toNNReal_iff_coe_lt).mp this
      obtain ⟨u, hu, hX⟩ := (levelHit_le_iff (hXc j ω) _ v).mp (le_of_eq hv)
      have := hriv j hj hji u ⟨u.coe_nonneg, lt_of_le_of_lt (by exact_mod_cast hu) hvt⟩
      change X j (u : ℝ).toNNReal ω < b j + err at this
      rw [Real.toNNReal_coe] at this
      linarith
  have hupper : μ.real win ≤ μ.real Adn + Q := by
    have h1 : μ win ≤ μ Adn + μ goodᶜ := by
      calc μ win ≤ μ ((win ∩ good) ∪ goodᶜ) := measure_mono fun ω hω ↦ by
            by_cases hg : ω ∈ good
            · exact Or.inl ⟨hω, hg⟩
            · exact Or.inr hg
        _ ≤ μ (win ∩ good) + μ goodᶜ := measure_union_le _ _
        _ ≤ μ Adn + μ goodᶜ := add_le_add_left (measure_mono hAdn) _
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
      measure_ne_top _ _⟩) h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
    change μ.real win ≤ μ.real Adn + μ.real goodᶜ at h2
    linarith
  have hAdnv : μ.real Adn = ∫ t in (0 : ℝ)..H, heldF ν (T i) (ς i) (b i - err) t *
      ∏ j ∈ S.erase i, heldS ν (T j) (ς j) (b j + err) t := by
    rw [held_menu_first hR ν T hςm hdn S i H]
    congr 1
    funext t
    simp only [menuAmplitude, shiftedNeed, hi, ite_true, ← sub_eq_add_neg]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
    simp only [hjS, hji, ite_true, ite_false]
  exact ⟨hAupv ▸ hlow, hAdnv ▸ hupper⟩

/-- Offered requirements shifted by `e`; unoffered ones are irrelevant. -/
def menuNeed (S : Finset K) (b : K → ℝ) (e : ℝ) (j : K) : ℝ := if j ∈ S then b j + e else 1

omit [Fintype K] in
theorem menuNeed_pos {S : Finset K} {b : K → ℝ} {e : ℝ} (he : ∀ j ∈ S, 0 < b j + e) (j : K) :
    0 < menuNeed S b e j := by
  unfold menuNeed
  split_ifs with h
  · exact he j h
  · exact one_pos

omit [IsProbabilityMeasure μ] [Fintype K] in
theorem refHit_menu (hR : BrownianFiltration μ 𝒢 R) (ν : ℝ≥0) (T : K → ℝ) {S : Finset K}
    (ς : K → ℝ) (b : K → ℝ) (e : ℝ) {j : K} (hj : j ∈ S) (ω : Ω) :
    raceHit hR ν T (menuAmplitude S ς) (menuNeed S b e) j ω =
      levelHit (heldGlobal ν (T j) (ς j) (optionSource hR j) (optionSource_continuous hR j))
        (b j + e) ω := by
  unfold raceHit heldHit menuAmplitude menuNeed
  simp only [hj, ite_true]

set_option maxHeartbeats 1000000 in
-- Two coupled events, their pathwise brackets and two evaluated survival products.
/-- RT1.7, deferral: the raised/lowered survival products bound the actual
native deferral in both directions, up to the certificate's failure `Q`. -/
theorem native_defer_bounds (r : GroupsWorld.ObservedContinuation μ ℱ A N n V Λ J) (a : A)
    (H : ℝ≥0) (k : ℕ) {R : Fin (N a) → ℝ≥0 → Ω → ℝ} {𝒢 : Filtration ℝ≥0 mΩ}
    (hR : BrownianFiltration μ 𝒢 R) (ν : ℝ≥0) (T ς b : Fin (N a) → ℝ)
    (S : Finset (Fin (N a))) (hς : ∀ j ∈ S, 0 < ς j) {err : ℝ} (herr : 0 ≤ err)
    (hneed : ∀ j ∈ S, err < b j) {good : Set Ω} (hgood : MeasurableSet good) {Q : ℝ}
    (hQ : 1 - Q ≤ μ.real good)
    (released : ∀ ω ∈ good, r.nativeRelease H ω a false k = 0)
    (cert : ∀ ω ∈ good, ∀ t ∈ Icc 0 (H : ℝ), ∀ j ∈ S,
      |r.nativeGuard H ω a false t j - (refPath hR ν T ς j t ω - b j)| ≤ err)
    (offered : ∀ ω ∈ good, ∀ t w, (r.nativeSearch H ω a false k).event = some (t, w) → w ∈ S) :
    (∏ j ∈ S, heldS ν (T j) (ς j) (b j - err) H) - Q ≤
      μ.real {ω | (r.nativeSearch H ω a false k).event = none} ∧
    μ.real {ω | (r.nativeSearch H ω a false k).event = none} ≤
      (∏ j ∈ S, heldS ν (T j) (ς j) (b j + err) H) + Q := by
  have hςm := menuAmplitude_pos hς
  have hlo := menuNeed_pos (b := b) (e := -err) (S := S) fun j hj ↦ by linarith [hneed j hj]
  have hhi := menuNeed_pos (b := b) (e := err) (S := S) fun j hj ↦ by linarith [hneed j hj]
  have hfail := certificate_failure hgood hQ
  let X : Fin (N a) → ℝ≥0 → Ω → ℝ := fun j ↦
    heldGlobal ν (T j) (ς j) (optionSource hR j) (optionSource_continuous hR j)
  have hXc (j) (ω : Ω) : Continuous fun t ↦ X j t ω := heldGlobal_continuous _ ν _ _ ω
  let dfr := {ω | (r.nativeSearch H ω a false k).event = none}
  let Dlo := menuNone (raceHit hR ν T (menuAmplitude S ς) (menuNeed S b (-err))) S H
  let Dhi := menuNone (raceHit hR ν T (menuAmplitude S ς) (menuNeed S b err)) S H
  have hDlo : Dlo ∩ good ⊆ dfr := by
    rintro ω ⟨h, hg⟩
    apply search_defers (r.nativeSearch H ω a false k) (released ω hg) S
      (fun j t ↦ refPath hR ν T ς j t ω) b err (cert ω hg) (offered ω hg)
    intro j hj u hu
    have hH := h j hj
    rw [refHit_menu hR ν T ς b (-err) hj ω] at hH
    have hu' : (u.toNNReal : ℝ≥0∞) < levelHit (X j) (b j + -err) ω :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hu.2)) hH
    have := lt_of_levelHit (hXc j ω) hu'
    change X j u.toNNReal ω < b j - err
    linarith
  have hDhi : dfr ∩ good ⊆ Dhi := by
    rintro ω ⟨hd, hg⟩
    have hb := search_deferred (r.nativeSearch H ω a false k) (released ω hg) S
      (fun j t ↦ refPath hR ν T ς j t ω) b err (cert ω hg) hd
    intro j hj
    rw [refHit_menu hR ν T ς b err hj ω]
    refine lt_of_not_ge fun hle ↦ ?_
    obtain ⟨u, hu, hX⟩ := (levelHit_le_iff (hXc j ω) _ H).mp hle
    have := hb j hj u ⟨u.coe_nonneg, by exact_mod_cast hu⟩
    change X j (u : ℝ).toNNReal ω < b j + err at this
    rw [Real.toNNReal_coe] at this
    linarith
  have hlow : μ.real Dlo - Q ≤ μ.real dfr := by
    have h1 : μ Dlo ≤ μ dfr + μ goodᶜ := by
      calc μ Dlo ≤ μ ((Dlo ∩ good) ∪ goodᶜ) := measure_mono fun ω hω ↦ by
            by_cases hg : ω ∈ good
            · exact Or.inl ⟨hω, hg⟩
            · exact Or.inr hg
        _ ≤ μ (Dlo ∩ good) + μ goodᶜ := measure_union_le _ _
        _ ≤ μ dfr + μ goodᶜ := add_le_add_left (measure_mono hDlo) _
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
      measure_ne_top _ _⟩) h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
    change μ.real Dlo ≤ μ.real dfr + μ.real goodᶜ at h2
    linarith
  have hupper : μ.real dfr ≤ μ.real Dhi + Q := by
    have h1 : μ dfr ≤ μ Dhi + μ goodᶜ := by
      calc μ dfr ≤ μ ((dfr ∩ good) ∪ goodᶜ) := measure_mono fun ω hω ↦ by
            by_cases hg : ω ∈ good
            · exact Or.inl ⟨hω, hg⟩
            · exact Or.inr hg
        _ ≤ μ (dfr ∩ good) + μ goodᶜ := measure_union_le _ _
        _ ≤ μ Dhi + μ goodᶜ := add_le_add_left (measure_mono hDhi) _
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
      measure_ne_top _ _⟩) h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
    change μ.real dfr ≤ μ.real Dhi + μ.real goodᶜ at h2
    linarith
  have hlov : μ.real Dlo = ∏ j ∈ S, heldS ν (T j) (ς j) (b j - err) H := by
    rw [held_menu_none hR ν T hςm hlo S H]
    apply Finset.prod_congr rfl
    intro j hj
    simp only [menuAmplitude, menuNeed, hj, ite_true, ← sub_eq_add_neg]
  have hhiv : μ.real Dhi = ∏ j ∈ S, heldS ν (T j) (ς j) (b j + err) H := by
    rw [held_menu_none hR ν T hςm hhi S H]
    apply Finset.prod_congr rfl
    intro j hj
    simp only [menuAmplitude, menuNeed, hj, ite_true]
  exact ⟨hlov ▸ hlow, hhiv ▸ hupper⟩

end
end MindFormal.A735HeldSurvival
