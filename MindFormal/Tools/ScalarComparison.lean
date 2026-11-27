import MindFormal.Tools.ReflectedExit
set_option linter.style.header false

/-!
02.20 / SE1--SE4: scalar comparison with a shared continuous innovation.
Only ordinary integrals and the minimal floor regulator enter the proof.
The stochastic applications are restricted to constant additive amplitudes.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory

/-- SE1 comparison geometry. A continuous scalar path on a nonnegative
finite horizon, starting below a level and ending above it at t, has a last
contact with that level before t and stays above it thereafter through t.
No stochastic or differentiability hypothesis is used. -/
theorem scalar_last_contact {H c : ℝ} (hH : 0 ≤ H)
    (d : C(HorizonTime H, ℝ)) (t : HorizonTime H)
    (h0 : d ⟨0, le_rfl, hH⟩ ≤ c) (ht : c < d t) :
    ∃ s : HorizonTime H, s ≤ t ∧ d s = c ∧ ∀ u ∈ Icc s t, c ≤ d u := by
  let g := d.IccExtend hH
  have hg : Continuous g := g.continuous
  have he (u : HorizonTime H) : g u = d u := Set.IccExtend_val hH d u
  have hn : ({s : HorizonTime H | s ≤ t ∧ d s = c} : Set _).Nonempty := by
    obtain ⟨r,hr,heq⟩ := intermediate_value_Icc t.property.1 hg.continuousOn
      (show c ∈ Icc (g 0) (g t) from ⟨by rw [he ⟨0,le_rfl,hH⟩]; exact h0,
        by rw [he]; exact ht.le⟩)
    let s : HorizonTime H := ⟨r,hr.1,hr.2.trans t.property.2⟩
    exact ⟨s,hr.2,(he s).symm.trans heq⟩
  have hc : IsCompact {s : HorizonTime H | s ≤ t ∧ d s = c} :=
    (isClosed_Iic.inter (isClosed_eq d.continuous continuous_const)).isCompact
  obtain ⟨s,hs,hmax⟩ := hc.exists_isMaxOn hn continuous_subtype_val.continuousOn
  refine ⟨s,hs.1,hs.2,fun u hu ↦ ?_⟩
  by_contra hh
  have hul : d u < c := lt_of_not_ge hh
  obtain ⟨r,hr,heq⟩ := intermediate_value_Icc hu.2 hg.continuousOn
    (show c ∈ Icc (g u) (g t) from ⟨by rw [he]; exact hul.le,
      by rw [he]; exact ht.le⟩)
  let v : HorizonTime H := ⟨r,u.property.1.trans hr.1,hr.2.trans t.property.2⟩
  have hv : d v = c := (he v).symm.trans heq
  have huv : (u : ℝ) < v := lt_of_le_of_ne hr.1 (by
    intro heq'
    have huv' : u = v := Subtype.ext heq'
    rw [huv',hv] at hul
    exact (lt_irrefl c) hul)
  have hvs : (v : ℝ) ≤ s := hmax ⟨hr.2,hv⟩
  exact (not_lt_of_ge hvs) (lt_of_le_of_lt hu.1 huv)

/-- SE1--SE4: the primitive scalar reflected integral equation. The
regulator starts at zero, is nondecreasing, and is constant on every closed
interval of strict positivity. This predicate asserts an equation, not
pathwise ordering, a corridor, or a passage probability. -/
structure ScalarDynamics {H : ℝ} (hH : 0 ≤ H)
    (x w : C(HorizonTime H, ℝ)) (f : ℝ → ℝ) : Prop where
  integrable : IntervalIntegrable f volume 0 H
  regulator : ∃ k : C(HorizonTime H, ℝ),
    k ⟨0, le_rfl, hH⟩ = 0 ∧ Monotone k ∧
    (∀ a b, a ≤ b → (∀ t ∈ Icc a b, 0 < x t) → k a = k b) ∧
    ∀ t, x t = x ⟨0, le_rfl, hH⟩ + (∫ s in (0 : ℝ)..(t : ℝ), f s) +
      (w t - w ⟨0, le_rfl, hH⟩) + k t
  nonnegative : ∀ t, 0 ≤ x t

/-- SE1--SE4. The explicit Skorokhod reflection of start plus the integral
of an interval-integrable scalar forcing and the centered continuous driver
satisfies ScalarDynamics, provided H>=0 and start>=0. All regulator
properties, including support at the floor, follow from its running maximum. -/
theorem scalarDynamics_of_reflection {H start : ℝ} (hH : 0 ≤ H)
    (x w F : C(HorizonTime H, ℝ)) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hs : 0 ≤ start)
    (hF : ∀ t, F t = start + (∫ s in (0 : ℝ)..(t : ℝ), f s) +
      (w t - w ⟨0, le_rfl, hH⟩)) (hx : floorReflection F = x) :
    ScalarDynamics hH x w f := by
  have hF0 : F ⟨0, le_rfl, hH⟩ = start := by simp [hF]
  have hinit := floorReflection_initial hH F (by rw [hF0]; exact hs)
  have hx0 : x ⟨0, le_rfl, hH⟩ = start := by rw [← hx,hinit.2,hF0]
  refine ⟨hf,⟨floorRegulatorCM F,hinit.1,floorRegulator_monotone F,?_,?_⟩,?_⟩
  · intro a b hab hp
    exact floorRegulator_flat F a b hab (by simpa only [hx] using hp)
  · intro t
    rw [hx0,← hx]
    change F t + floorRegulator F t = _
    rw [hF]
    rfl
  · intro t
    rw [← hx]
    exact (floorReflection_nonnegative F t).2

/-- The scalar comparison also permits a nonnegative upper path whose regulator is
merely increasing. Its regulator need not be supported on the floor. This is the
same last-contact argument used by `scalar_dissipative_comparison`. -/
theorem scalar_dissipative_upper_comparison {H δ : ℝ} (hH : 0 ≤ H)
    (x y w v : C(HorizonTime H, ℝ)) (f g : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f) (hg : IntervalIntegrable g volume 0 H)
    (hy0 : ∀ t, 0 ≤ y t)
    (hy : ∃ k : C(HorizonTime H, ℝ), Monotone k ∧ ∀ t,
      y t = y ⟨0, le_rfl, hH⟩ + (∫ s in (0 : ℝ)..(t : ℝ), g s) +
        (v t - v ⟨0, le_rfl, hH⟩) + k t)
    (T : HorizonTime H) (_hδ : 0 ≤ δ)
    (hstart : x ⟨0, le_rfl, hH⟩ - y ⟨0, le_rfl, hH⟩ ≤ δ)
    (hdriver : ∀ s, s ≤ T →
      |(w s - w ⟨0, le_rfl, hH⟩) - (v s - v ⟨0, le_rfl, hH⟩)| ≤ δ)
    (horder : ∀ s : HorizonTime H, s ≤ T → y s ≤ x s → f s ≤ g s) :
    x T - y T ≤ 2 * δ := by
  obtain ⟨kx,_,_,hflatx,heqx⟩ := hx.regulator
  obtain ⟨ky,hmonoy,heqy⟩ := hy
  let n : C(HorizonTime H, ℝ) :=
    (w - ContinuousMap.const _ (w ⟨0, le_rfl, hH⟩)) -
      (v - ContinuousMap.const _ (v ⟨0, le_rfl, hH⟩))
  let d : C(HorizonTime H, ℝ) := x - y - n
  have hd0 : d ⟨0, le_rfl, hH⟩ ≤ δ := by simpa [d,n] using hstart
  have hdn (s : HorizonTime H) (hs : s ≤ T) : |n s| ≤ δ := hdriver s hs
  have hd : d T ≤ δ := by
    by_contra hh
    have hδd : δ < d T := lt_of_not_ge hh
    let c := (δ + d T) / 2
    have hδc : δ < c := by dsimp [c]; linarith
    have hct : c < d T := by dsimp [c]; linarith
    obtain ⟨s,hs,he,hafter⟩ := scalar_last_contact hH d T (hd0.trans hδc.le) hct
    have hxy (u : HorizonTime H) (hu : u ∈ Icc s T) : y u < x u := by
      have hdu := hafter u hu
      have hnu := (abs_le.mp (hdn u hu.2)).1
      change c ≤ x u - y u - n u at hdu
      linarith
    have hkx : kx s = kx T := hflatx s T hs (fun u hu ↦
      (hy0 u).trans_lt (hxy u hu))
    have hky : ky s ≤ ky T := hmonoy hs
    have hfs : IntervalIntegrable f volume 0 (s : ℝ) := hx.integrable.mono_set (by
      simpa only [uIcc_of_le hH,uIcc_of_le s.property.1] using
        Icc_subset_Icc le_rfl s.property.2)
    have hft : IntervalIntegrable f volume (s : ℝ) (T : ℝ) := hx.integrable.mono_set (by
      simpa only [uIcc_of_le hH,uIcc_of_le (show (s : ℝ) ≤ T from hs)] using
        Icc_subset_Icc s.property.1 T.property.2)
    have hgs : IntervalIntegrable g volume 0 (s : ℝ) := hg.mono_set (by
      simpa only [uIcc_of_le hH,uIcc_of_le s.property.1] using
        Icc_subset_Icc le_rfl s.property.2)
    have hgt : IntervalIntegrable g volume (s : ℝ) (T : ℝ) := hg.mono_set (by
      simpa only [uIcc_of_le hH,uIcc_of_le (show (s : ℝ) ≤ T from hs)] using
        Icc_subset_Icc s.property.1 T.property.2)
    have hint : (∫ u in (s : ℝ)..(T : ℝ), f u) ≤ ∫ u in (s : ℝ)..(T : ℝ), g u := by
      apply intervalIntegral.integral_mono_on hs hft hgt
      intro u hu
      let u' : HorizonTime H := ⟨u,s.property.1.trans hu.1,hu.2.trans T.property.2⟩
      exact horder u' hu.2 (hxy u' hu).le
    have hfx := intervalIntegral.integral_add_adjacent_intervals hfs hft
    have hgx := intervalIntegral.integral_add_adjacent_intervals hgs hgt
    have hxs := heqx s
    have hxt := heqx T
    have hys := heqy s
    have hyt := heqy T
    change x s - y s - ((w s - w ⟨0, le_rfl, hH⟩) -
      (v s - v ⟨0, le_rfl, hH⟩)) = c at he
    change c < x T - y T - ((w T - w ⟨0, le_rfl, hH⟩) -
      (v T - v ⟨0, le_rfl, hH⟩)) at hct
    linarith
  have hnT := (abs_le.mp (hdn T le_rfl)).2
  change x T - y T - n T ≤ δ at hd
  linarith

/-- SE1 comparison, including a quantitative perturbation. On H>=0 take
two scalar reflected integral equations with integrable drifts f,g. Through
T suppose f(s)<=g(s) whenever y(s)<=x(s). If their initial difference is at
most delta>=0 and their centered drivers differ by at most delta, then
x(T)-y(T)<=2 delta. In particular a shared innovation preserves order.
The proof uses a last contact and regulator minimality, not drift smoothness. -/
theorem scalar_dissipative_comparison {H δ : ℝ} (hH : 0 ≤ H)
    (x y w v : C(HorizonTime H, ℝ)) (f g : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f) (hy : ScalarDynamics hH y v g)
    (T : HorizonTime H) (_hδ : 0 ≤ δ)
    (hstart : x ⟨0, le_rfl, hH⟩ - y ⟨0, le_rfl, hH⟩ ≤ δ)
    (hdriver : ∀ s, s ≤ T →
      |(w s - w ⟨0, le_rfl, hH⟩) - (v s - v ⟨0, le_rfl, hH⟩)| ≤ δ)
    (horder : ∀ s : HorizonTime H, s ≤ T → y s ≤ x s → f s ≤ g s) :
    x T - y T ≤ 2 * δ := by
  apply scalar_dissipative_upper_comparison hH x y w v f g hx hy.integrable
    hy.nonnegative ?_ T _hδ hstart hdriver horder
  obtain ⟨k,_,hm,_,he⟩ := hy.regulator
  exact ⟨k,hm,he⟩

/-- SE1--SE3. Two scalar reflected integral equations on H>=0 driven by
the identical continuous innovation, with ordered initial states and drift
order wherever their states would reverse, remain ordered through T.
No conditioning, independence, or smoothness of the time-dependent targets
is assumed; integrability and the minimal regulator are in ScalarDynamics. -/
theorem scalar_same_innovation_order {H : ℝ} (hH : 0 ≤ H)
    (x y w : C(HorizonTime H, ℝ)) (f g : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f) (hy : ScalarDynamics hH y w g)
    (T : HorizonTime H) (hstart : x ⟨0, le_rfl, hH⟩ ≤ y ⟨0, le_rfl, hH⟩)
    (horder : ∀ s : HorizonTime H, s ≤ T → y s ≤ x s → f s ≤ g s) :
    x T ≤ y T := by
  have hh := scalar_dissipative_comparison hH x y w w f g hx hy T
    (δ := 0) le_rfl (by linarith) (by intro s _; simp) horder
  linarith

end
end MindFormal
