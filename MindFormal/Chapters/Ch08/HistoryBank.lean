import MindFormal.Chapters.Ch08.ValueWriter
import MindFormal.Chapters.Ch08.ValueCurves
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
13.14's history bank (VH1) and the tests 13.15–13.19 reuse: the exact contrast on the reference
and its constancy test, equal presences writing no contrast, the two-content held difference, the
swap response's unstable mode, the context-calibration rank test, the two drift-sign tests (H9),
and the held two-content limiting value. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology

/-! ### Contrasts on the reference -/

section reference

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 13.14 (H5): on the verified continuing reference, the contrast Δ_ij=v_iba−v_jba changes over
[t₀,t₁] by ∫(c(r_i)−c(r_j))η_bk_b(δ(a)). -/
theorem reference_contrast_change (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    (b : Fin n) (a : T) {t0 t1 : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon) :
    (C.refValue z i b a t1 - C.refValue z j b a t1) -
        (C.refValue z i b a t0 - C.refValue z j b a t0) =
      ∫ s in t0..t1, (C.refPresence z i s - C.refPresence z j s) *
        C.data.toPhysicalNoiseData.data.η b *
          C.data.toPhysicalNoiseData.data.response (fun b' ↦ C.refSurprise z a b' s) b := by
  have hint (k : Fin N) : IntervalIntegrable (fun s ↦ C.refDrift z s (.inr (.inr (.inl (k, b, a)))))
      volume t0 t1 := by
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (.inr (.inr (.inl (k, b, a))))
    have hall : IntervalIntegrable (fun s ↦ C.refDrift z s (.inr (.inr (.inl (k, b, a)))))
        volume 0 C.horizon :=
      ⟨proj.integrable_comp (C.reference z).integrable.1,
        proj.integrable_comp (C.reference z).integrable.2⟩
    exact hall.mono_set (by
      rw [uIcc_of_le h01, uIcc_of_le C.horizon.coe_nonneg]; exact Icc_subset_Icc h0 h1)
  have hi := learningRun_value_change C z i b a h0 h01 h1
  have hj := learningRun_value_change C z j b a h0 h01 h1
  rw [show (C.refValue z i b a t1 - C.refValue z j b a t1) -
      (C.refValue z i b a t0 - C.refValue z j b a t0) =
      (C.refValue z i b a t1 - C.refValue z i b a t0) -
        (C.refValue z j b a t1 - C.refValue z j b a t0) by ring, hi, hj,
    ← intervalIntegral.integral_sub (hint i) (hint j)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [learningRun_value_drift_response C]
  ring

/-- 13.14 (H5): on the reference the contrast Δ_ij stays constant through [t₀,t₁] exactly when
(c(r_i)−c(r_j))k_b(δ(a))=0 at almost every time of (t₀,t₁) (η_b>0). -/
theorem reference_contrast_const_iff (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    (b : Fin n) (a : T) (hη : 0 < C.data.toPhysicalNoiseData.data.η b) {t0 t1 : ℝ} (h0 : 0 ≤ t0)
    (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon) :
    (∀ s ∈ Icc t0 t1, C.refValue z i b a s - C.refValue z j b a s =
      C.refValue z i b a t0 - C.refValue z j b a t0) ↔
      ∀ᵐ w, w ∈ Ioo t0 t1 → (C.refPresence z i w - C.refPresence z j w) *
        C.data.toPhysicalNoiseData.data.response (fun b' ↦ C.refSurprise z a b' w) b = 0 := by
  set g := fun w ↦ (C.refPresence z i w - C.refPresence z j w) *
    C.data.toPhysicalNoiseData.data.η b *
      C.data.toPhysicalNoiseData.data.response (fun b' ↦ C.refSurprise z a b' w) b
  have hint (k : Fin N) : IntervalIntegrable (fun s ↦ C.refDrift z s (.inr (.inr (.inl (k, b, a)))))
      volume t0 t1 := by
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (.inr (.inr (.inl (k, b, a))))
    have hall : IntervalIntegrable (fun s ↦ C.refDrift z s (.inr (.inr (.inl (k, b, a)))))
        volume 0 C.horizon :=
      ⟨proj.integrable_comp (C.reference z).integrable.1,
        proj.integrable_comp (C.reference z).integrable.2⟩
    exact hall.mono_set (by
      rw [uIcc_of_le h01, uIcc_of_le C.horizon.coe_nonneg]; exact Icc_subset_Icc h0 h1)
  have hg : IntervalIntegrable g volume t0 t1 :=
    ((hint i).sub (hint j)).congr fun s _ ↦ by
      simp only [g, learningRun_value_drift_response C]; ring
  have hch : ∀ s ∈ Icc t0 t1, (C.refValue z i b a s - C.refValue z j b a s) -
      (C.refValue z i b a t0 - C.refValue z j b a t0) = ∫ w in t0..s, g w :=
    fun s hs ↦ reference_contrast_change C z i j b a h0 hs.1 (hs.2.trans h1)
  constructor
  · intro h
    have hz := ae_zero_of_integral_zero_from h01 hg (fun t ht ↦ by
      rw [← hch t ht, h t ht, sub_self])
    filter_upwards [hz] with w hw hwI
    have := hw hwI
    simp only [g] at this
    rcases mul_eq_zero.mp this with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · rw [h'', zero_mul]
      · exact absurd h'' hη.ne'
    · rw [h', mul_zero]
  · intro h s hs
    have hz : ∀ᵐ w, w ∈ Ioo t0 t1 → g w = 0 := by
      filter_upwards [h] with w hw hwI
      simp only [g]
      rw [mul_right_comm, hw hwI, zero_mul]
    have := hch s hs
    rw [integral_zero_of_ae_zero hs hz] at this
    linarith

/-- 13.14: selection alone writes no difference: on the reference, if contents i and j have equal
presence through [t₀,t₁], every contrast v_iba−v_jba is unchanged there, whatever the focus, actions
and other writers do. -/
theorem reference_equal_presence (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i j : Fin N)
    (b : Fin n) (a : T) {t0 t1 : ℝ} (h0 : 0 ≤ t0) (h01 : t0 ≤ t1) (h1 : t1 ≤ C.horizon)
    (heq : ∀ s ∈ Icc t0 t1, C.refPresence z i s = C.refPresence z j s) :
    C.refValue z i b a t1 - C.refValue z j b a t1 =
      C.refValue z i b a t0 - C.refValue z j b a t0 := by
  have h := reference_contrast_change C z i j b a h0 h01 h1
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0:ℝ)) (fun s hs ↦ by
    rw [uIcc_of_le h01] at hs; simp only [heq s hs, sub_self, zero_mul])] at h
  simp only [intervalIntegral.integral_zero] at h
  linarith

end reference

/-! ### Whole and parts; the pool route below awareness -/

/-- 13.16 (C4): a whole is opposite in sign to every part of a nonempty part set exactly when
𝒱_z<0<min_i𝒱_i or 𝒱_z>0>max_i𝒱_i. -/
theorem whole_parts_opposite {ι : Type*} (P : Finset ι) (hP : P.Nonempty) (Vz : ℝ) (V : ι → ℝ) :
    (∀ i ∈ P, Vz * V i < 0) ↔ (Vz < 0 ∧ 0 < P.inf' hP V) ∨ (0 < Vz ∧ P.sup' hP V < 0) := by
  constructor
  · intro h
    obtain ⟨i0, hi0⟩ := hP
    rcases lt_or_gt_of_ne (show Vz ≠ 0 from fun h0 ↦ by
      have := h i0 hi0; rw [h0, zero_mul] at this; exact lt_irrefl _ this) with hz | hz
    · left
      refine ⟨hz, (Finset.lt_inf'_iff _).mpr fun i hi ↦ ?_⟩
      have := h i hi
      by_contra hc; push Not at hc; nlinarith
    · right
      refine ⟨hz, (Finset.sup'_lt_iff _).mpr fun i hi ↦ ?_⟩
      have := h i hi
      by_contra hc; push Not at hc; nlinarith
  · rintro (⟨hz, hmin⟩ | ⟨hz, hmax⟩) i hi
    · exact mul_neg_of_neg_of_pos hz ((Finset.lt_inf'_iff _).mp hmin i hi)
    · exact mul_neg_of_pos_of_neg hz ((Finset.sup'_lt_iff _).mp hmax i hi)

/-- 13.17: with transformed inputs J (J_i ≥ 0, floor σ>0), the sought content i≠d's normalized
target [J_i/(𝒫_¬d+J_d)−g]_+ weakly falls as the owner's transformed input J_d rises, and is zero
once J_d ≥ J_i/g−𝒫_¬d (g>0). -/
theorem owner_target_antitone {N : ℕ} {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (J : Fin N → ℝ)
    (hJ : ∀ j, 0 ≤ J j) (i d : Fin N) (hid : i ≠ d) {x x' : ℝ} (hx : 0 ≤ x) (hxx : x ≤ x') :
    normalizedTarget σ g (Function.update J d x') i ≤
      normalizedTarget σ g (Function.update J d x) i ∧
    (J i / g - (σ + ∑ j ∈ Finset.univ.erase d, J j) ≤ x →
      normalizedTarget σ g (Function.update J d x) i = 0) := by
  have hpool : ∀ y, pool σ (Function.update J d y) = σ + ∑ j ∈ Finset.univ.erase d, J j + y := by
    intro y
    simp only [pool]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d), Function.update_self]
    have : ∑ j ∈ Finset.univ.erase d, Function.update J d y j = ∑ j ∈ Finset.univ.erase d, J j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this]; ring
  have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase d, J j := Finset.sum_nonneg fun j _ ↦ hJ j
  have hPd : 0 < σ + ∑ j ∈ Finset.univ.erase d, J j := by linarith
  have hJi : Function.update J d x i = J i := Function.update_of_ne hid _ _
  have hJi' : Function.update J d x' i = J i := Function.update_of_ne hid _ _
  constructor
  · simp only [normalizedTarget, hJi, hJi', hpool]
    apply max_le_max _ le_rfl
    have h1 : J i / (σ + ∑ j ∈ Finset.univ.erase d, J j + x') ≤
        J i / (σ + ∑ j ∈ Finset.univ.erase d, J j + x) :=
      div_le_div_of_nonneg_left (hJ i) (by linarith) (by linarith)
    linarith
  · intro hcl
    simp only [normalizedTarget, hJi, hpool]
    apply max_eq_right
    rw [sub_nonpos, div_le_iff₀ (by linarith)]
    rw [div_sub' (ne_of_gt hg), div_le_iff₀ hg] at hcl
    nlinarith

/-! ### The swap response's unstable mode -/

section swap

variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]

namespace ValueComparison

variable {I : EquationInstance N n T Λ J} {a : T}

/-- 13.14 (H8): in a comparison with presences held at F (no presence rate), two elements b₁≠b₂ of
equal rate η, the swap response k_{b₁}(z)=z_{b₂}, k_{b₂}(z)=z_{b₁}, and constant deliveries K₁,K₂,
the difference forecast Π_d=Σ_iF_i(v_{ib₁}−v_{ib₂}) is Π_d(t)=τ(K₁−K₂)+(Π_d(0)−τ(K₁−K₂))e^{𝒮ηt/τ},
𝒮=ΣF_j². -/
theorem swap_mode (C : ValueComparison I a) (F : Fin N → ℝ) (b1 b2 : Fin n)
    {η K1 K2 t : ℝ} (ht : 0 ≤ t) (hη1 : I.η b1 = η) (hη2 : I.η b2 = η) (hη : 0 < η)
    (hτ : 0 < I.τ a) (hS : 0 < ∑ j, F j ^ 2)
    (hk : ∀ z, I.response z b1 = z b2 ∧ I.response z b2 = z b1)
    (hC : ∀ w ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path w) j) = F j)
    (hD : ∀ w ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path w) j = 0)
    (hK1 : ∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b1 = K1)
    (hK2 : ∀ w ∈ Icc 0 t, I.drift.reward (C.input w) b2 = K2) :
    C.forecast F b1 t - C.forecast F b2 t = I.τ a * (K1 - K2) +
      (C.forecast F b1 0 - C.forecast F b2 0 - I.τ a * (K1 - K2)) *
        Real.exp ((∑ j, F j ^ 2) * η / I.τ a * t) := by
  set S := ∑ j, F j ^ 2
  set Pd := fun w ↦ C.forecast F b1 w - C.forecast F b2 w
  have hres : ∀ w ∈ Icc 0 t, ∀ b, assembledResidual I.drift (C.input w) (C.path w) a b =
      I.drift.reward (C.input w) b - C.forecast F b w / I.τ a := by
    intro w hw b
    simp only [assembledResidual, forecast, Finset.sum_div, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hD w hw j]
    change (0 - I.presence (mindTrace (C.path w) j) / I.τ a) * _ = _
    rw [hC w hw j]
    ring
  set g := fun w ↦ η * (-(K1 - K2) + Pd w / I.τ a)
  have hdrift : ∀ w ∈ Icc 0 t, ∀ i,
      assembledDrift I.drift (C.input w) (C.mode w) (C.path w) (.inr (.inr (.inl (i, b1, a)))) -
        assembledDrift I.drift (C.input w) (C.mode w) (C.path w) (.inr (.inr (.inl (i, b2, a)))) =
      F i * g w := by
    intro w hw i
    rw [valueDrift_eq, valueDrift_eq]
    change I.presence _ * I.η b1 * I.response _ b1 - I.presence _ * I.η b2 * I.response _ b2 = _
    rw [(hk _).1, (hk _).2, hC w hw i, hη1, hη2, hres w hw b1, hres w hw b2, hK1 w hw, hK2 w hw]
    simp only [g, Pd]
    ring
  have hPc : ContinuousOn Pd (Icc 0 t) :=
    (C.forecast_continuousOn ht F b1).sub (C.forecast_continuousOn ht F b2)
  have hgi : IntervalIntegrable g volume 0 t := ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le ht]
    exact continuousOn_const.mul (continuousOn_const.add (hPc.div_const _)))
  have hval : ∀ s ∈ Icc 0 t, ∀ i, mindValue (C.path s) i b1 a - mindValue (C.path s) i b2 a =
      (mindValue (C.path 0) i b1 a - mindValue (C.path 0) i b2 a) + F i * ∫ w in (0:ℝ)..s, g w := by
    intro s hs i
    rw [C.value s hs.1 i b1, C.value s hs.1 i b2, ← intervalIntegral.integral_const_mul]
    have hsub : uIcc 0 s ⊆ uIcc 0 t := by
      rw [uIcc_of_le hs.1, uIcc_of_le ht]; exact Icc_subset_Icc le_rfl hs.2
    rw [show ∀ x y z w : ℝ, x + y - (z + w) = (x - z) + (y - w) from fun _ _ _ _ ↦ by ring,
      ← intervalIntegral.integral_sub ((C.value_integrable s hs.1 i b1))
        ((C.value_integrable s hs.1 i b2))]
    congr 1
    refine intervalIntegral.integral_congr fun w hw ↦ ?_
    rw [uIcc_of_le hs.1] at hw
    exact hdrift w ⟨hw.1, hw.2.trans hs.2⟩ i
  have hPd : ∀ s ∈ Icc 0 t, Pd s = Pd 0 + S * ∫ w in (0:ℝ)..s, g w := by
    intro s hs
    simp only [Pd, forecast, ← Finset.sum_sub_distrib, ← mul_sub, hval s hs, mul_add,
      Finset.sum_add_distrib, S, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsol := segment_linear ht Pd (fun _ ↦ -(S * η / I.τ a)) (fun _ ↦ -(S * η * (K1 - K2))) hPc
    intervalIntegrable_const intervalIntegrable_const (fun s hs ↦ by
      rw [hPd s hs, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      simp only [g]
      ring)
  change Pd t = _
  rw [hsol]
  have hκ : S * η / I.τ a ≠ 0 := by positivity
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hint : ∫ s in (0:ℝ)..t, Real.exp (s * -(S * η / I.τ a)) * -(S * η * (K1 - K2)) =
      -(S * η * (K1 - K2)) * ((1 - Real.exp (-(S * η / I.τ a) * t)) / (S * η / I.τ a)) := by
    rw [intervalIntegral.integral_mul_const, ← integral_exp_neg hκ]
    rw [mul_comm]
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by ring_nf
  rw [hint]
  rw [show (∑ j, F j ^ 2) * η / I.τ a * t = -(t * -(S * η / I.τ a)) by simp only [S]; ring]
  simp only [Pd]
  field_simp
  have he' : Real.exp (t * S * η / I.τ a) * Real.exp (-(t * S * η / I.τ a)) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination (I.τ a * (K1 - K2)) * he'

/-- 13.18 (P5): in a comparison with presences held at F (no presence rate), equal element rates η,
and constant deliveries K_b, a weight w with Σ_bw_bk_b(z)=λΣ_bw_bz_b for every z gives the mode
P_w=Σ_bw_bΠ_b the solution P_w(t)=τK_w+(P_w(0)−τK_w)e^{−𝒮ηλt/τ}, K_w=Σ_bw_bK_b. -/
theorem eigen_mode (C : ValueComparison I a) (F : Fin N → ℝ) (w : Fin n → ℝ) {η lam t : ℝ}
    (ht : 0 ≤ t) (hη : ∀ b, w b ≠ 0 → I.η b = η)
    (hk : ∀ z, ∑ b, w b * I.response z b = lam * ∑ b, w b * z b)
    (K : Fin n → ℝ) (hC : ∀ v ∈ Icc 0 t, ∀ j, I.presence (mindTrace (C.path v) j) = F j)
    (hD : ∀ v ∈ Icc 0 t, ∀ j, assembledPresenceRate I.drift (C.path v) j = 0)
    (hK : ∀ v ∈ Icc 0 t, ∀ b, w b ≠ 0 → I.drift.reward (C.input v) b = K b) (hτ : I.τ a ≠ 0) :
    ∑ b, w b * C.forecast F b t = I.τ a * (∑ b, w b * K b) +
      (∑ b, w b * C.forecast F b 0 - I.τ a * (∑ b, w b * K b)) *
        Real.exp (-((∑ j, F j ^ 2) * η * lam / I.τ a) * t) := by
  set S := ∑ j, F j ^ 2
  set Kw := ∑ b, w b * K b
  set Pw := fun v ↦ ∑ b, w b * C.forecast F b v
  have hres : ∀ v ∈ Icc 0 t, ∀ b, w b ≠ 0 →
      assembledResidual I.drift (C.input v) (C.path v) a b = K b - C.forecast F b v / I.τ a := by
    intro v hv b hb
    simp only [assembledResidual, forecast, Finset.sum_div, sub_eq_add_neg,
      ← Finset.sum_neg_distrib, hK v hv b hb]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hD v hv j]
    change (0 - I.presence (mindTrace (C.path v) j) / I.τ a) * _ = _
    rw [hC v hv j]
    ring
  -- every content's weighted drift is F_i times one scalar
  set g := fun v ↦ η * lam * (Kw - Pw v / I.τ a)
  set D := fun (i : Fin N) (b : Fin n) (v : ℝ) ↦
    assembledDrift I.drift (C.input v) (C.mode v) (C.path v) (.inr (.inr (.inl (i, b, a))))
  have hdrift : ∀ v ∈ Icc 0 t, ∀ i, ∑ b, w b * D i b v = F i * g v := by
    intro v hv i
    simp only [D, valueDrift_eq]
    change ∑ b, w b * (I.presence _ * I.η b * I.response _ b) = _
    set δv := assembledResidual I.drift (C.input v) (C.path v) a
    have hsw : ∑ b, w b * (I.presence (mindTrace (C.path v) i) * I.η b * I.response δv b) =
        ∑ b, w b * (F i * η * I.response δv b) := Finset.sum_congr rfl fun b _ ↦ by
      by_cases hw : w b = 0
      · simp [hw]
      · rw [hη b hw, hC v hv i]
    rw [hsw]
    have e : ∑ b, w b * (F i * η * I.response δv b) =
        F i * η * ∑ b, w b * I.response δv b := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    have hδ : ∑ b, w b * δv b = Kw - Pw v / I.τ a := by
      have : ∑ b, w b * δv b = ∑ b, w b * (K b - C.forecast F b v / I.τ a) :=
        Finset.sum_congr rfl fun b _ ↦ by
          by_cases hw : w b = 0
          · simp [hw]
          · simp only [δv]; rw [hres v hv b hw]
      rw [this]
      simp only [mul_sub, Finset.sum_sub_distrib, Kw, Pw, Finset.sum_div, mul_div_assoc]
    rw [e, hk, hδ]
    simp only [g]
    ring
  have hPc : ContinuousOn Pw (Icc 0 t) :=
    continuousOn_finsetSum _ fun b _ ↦ continuousOn_const.mul (C.forecast_continuousOn ht F b)
  have hval : ∀ s ∈ Icc 0 t, ∀ i, ∑ b, w b * mindValue (C.path s) i b a =
      ∑ b, w b * mindValue (C.path 0) i b a + F i * ∫ v in (0:ℝ)..s, g v := by
    intro s hs i
    have hv : ∀ b, mindValue (C.path s) i b a = mindValue (C.path 0) i b a +
        ∫ v in (0:ℝ)..s, D i b v := fun b ↦ C.value s hs.1 i b
    simp only [hv, mul_add, Finset.sum_add_distrib]
    congr 1
    have hsum : ∑ b, w b * ∫ v in (0:ℝ)..s, D i b v = ∫ v in (0:ℝ)..s, ∑ b, w b * D i b v := by
      rw [intervalIntegral.integral_finsetSum (fun b _ ↦
        (C.value_integrable s hs.1 i b).const_mul (w b))]
      simp only [intervalIntegral.integral_const_mul]
      rfl
    rw [hsum, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv' ↦ ?_
    rw [uIcc_of_le hs.1] at hv'
    exact hdrift v ⟨hv'.1, hv'.2.trans hs.2⟩ i
  have hPw : ∀ s ∈ Icc 0 t, Pw s = Pw 0 + S * ∫ v in (0:ℝ)..s, g v := by
    intro s hs
    have hrw : ∀ v, Pw v = ∑ i, F i * ∑ b, w b * mindValue (C.path v) i b a := fun v ↦ by
      simp only [Pw, forecast, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hrw s, hrw 0]
    simp only [hval s hs, mul_add, Finset.sum_add_distrib, S, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  set μ := S * η * lam / I.τ a
  have hsol := segment_linear ht Pw (fun _ ↦ μ) (fun _ ↦ μ * (I.τ a * Kw)) hPc
    intervalIntegrable_const intervalIntegrable_const (fun s hs ↦ by
      rw [hPw s hs, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      simp only [g, μ]
      field_simp)
  have hint : ∫ s in (0:ℝ)..t, Real.exp (∫ v in (0:ℝ)..s, μ) * (μ * (I.τ a * Kw)) =
      I.τ a * Kw * (Real.exp (μ * t) - 1) := by
    have hder : ∀ x ∈ uIcc 0 t, HasDerivAt (fun s ↦ I.τ a * Kw * Real.exp (μ * s))
        (Real.exp (∫ v in (0:ℝ)..x, μ) * (μ * (I.τ a * Kw))) x := by
      intro x _
      have h0 : HasDerivAt (fun s : ℝ ↦ μ * s) μ x := by
        simpa using (hasDerivAt_id x).const_mul μ
      convert (h0.exp).const_mul (I.τ a * Kw) using 1
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring_nf
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (by
      apply Continuous.intervalIntegrable
      have : (fun s ↦ Real.exp (∫ v in (0:ℝ)..s, μ) * (μ * (I.τ a * Kw))) =
          fun s ↦ Real.exp (s * μ) * (μ * (I.τ a * Kw)) := by
        funext s; simp
      rw [this]; fun_prop)]
    simp
    ring
  change Pw t = _
  rw [hsol, hint]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have he : Real.exp (-(t * μ)) * Real.exp (μ * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [show -((∑ j, F j ^ 2) * η * lam / I.τ a) * t = -(t * μ) by simp only [μ, S]; ring]
  linear_combination (I.τ a * Kw) * he

end ValueComparison

end swap

/-! ### Real-number tests -/

/-- 13.14: the held two-content limiting own value τKF₁/(F₁²+F₂²) (K>0, F₂>0) is at most τK/(2F₂),
with equality exactly at F₁=F₂. -/
theorem two_content_max {τ K F1 F2 : ℝ} (hτ : 0 < τ) (hK : 0 < K) (hF2 : 0 < F2) :
    τ * K * F1 / (F1 ^ 2 + F2 ^ 2) ≤ τ * K / (2 * F2) ∧
      (τ * K * F1 / (F1 ^ 2 + F2 ^ 2) = τ * K / (2 * F2) ↔ F1 = F2) := by
  have hS : 0 < F1 ^ 2 + F2 ^ 2 := by positivity
  have key : τ * K / (2 * F2) - τ * K * F1 / (F1 ^ 2 + F2 ^ 2) =
      τ * K * (F1 - F2) ^ 2 / (2 * F2 * (F1 ^ 2 + F2 ^ 2)) := by
    field_simp; ring
  have hpos : 0 < τ * K := by positivity
  have hnn : 0 ≤ τ * K * (F1 - F2) ^ 2 / (2 * F2 * (F1 ^ 2 + F2 ^ 2)) := by positivity
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    have h0 : τ * K * (F1 - F2) ^ 2 / (2 * F2 * (F1 ^ 2 + F2 ^ 2)) = 0 := by rw [← key, h, sub_self]
    have : (F1 - F2) ^ 2 = 0 := by
      rcases div_eq_zero_iff.mp h0 with h' | h'
      · exact (mul_eq_zero.mp h').resolve_left hpos.ne'
      · exact absurd h' (by positivity)
    nlinarith [sq_nonneg (F1 - F2)]
  · rintro rfl
    field_simp
    ring

/-- 13.14 (H9): with the identity response and the complete surprise δ=K+𝒥−Π/τ (𝒥=Σ_jċ_jv_j,
Π=Σ_jc_jv_j), a present value (c_i>0) has negative drift c_iηδ exactly when K<Π/τ−𝒥, and the
complete forecast's drift 𝒥+𝒮ηδ (𝒮=Σc_j²>0) is negative exactly when K<Π/τ−(1+1/(η𝒮))𝒥. -/
theorem drift_sign_tests {K Jf Pf τ η S Ci : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hS : 0 < S)
    (hC : 0 < Ci) :
    (Ci * η * (K + Jf - Pf / τ) < 0 ↔ K < Pf / τ - Jf) ∧
    (Jf + S * η * (K + Jf - Pf / τ) < 0 ↔ K < Pf / τ - (1 + 1 / (η * S)) * Jf) := by
  constructor
  · constructor
    · intro h
      have : K + Jf - Pf / τ < 0 := by
        by_contra hc; push Not at hc; nlinarith [mul_pos hC hη]
      linarith
    · intro h
      have : K + Jf - Pf / τ < 0 := by linarith
      exact mul_neg_of_pos_of_neg (mul_pos hC hη) this
  · have hSη : 0 < S * η := mul_pos hS hη
    rw [show Pf / τ - (1 + 1 / (η * S)) * Jf = Pf / τ - Jf - Jf / (S * η) by
      field_simp; ring]
    constructor
    · intro h
      have h2 : K + Jf - Pf / τ < -Jf / (S * η) := by rw [lt_div_iff₀ hSη]; nlinarith
      rw [neg_div] at h2
      linarith
    · intro h
      have h2 : K + Jf - Pf / τ < -Jf / (S * η) := by rw [neg_div]; linarith
      rw [lt_div_iff₀ hSη] at h2
      nlinarith

/-- 13.14: for fixed presences and presence derivatives in finitely many contexts m, one bank v
calibrates them all, K^{[m]}+Σ_j(Ċ^{[m]}_j−C^{[m]}_j/τ)v_j=0, exactly when the coefficient matrix
A_{mj}=C^{[m]}_j/τ−Ċ^{[m]}_j and its augmentation by the delivery column have the same rank. -/
theorem calibration_rank_iff {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (K : Fin M → ℝ) :
    (∃ v : Fin N → ℝ, A.mulVec v = K) ↔
      (Matrix.of fun m (k : Fin N ⊕ Unit) ↦ Sum.elim (A m) (fun _ ↦ K m) k).rank = A.rank := by
  set Aug := Matrix.of fun m (k : Fin N ⊕ Unit) ↦ Sum.elim (A m) (fun _ ↦ K m) k
  have hcolA : ∀ k, A.col k = Aug.col (.inl k) := fun k ↦ rfl
  have hcolK : K = Aug.col (.inr ()) := rfl
  have hle : Submodule.span ℝ (Set.range A.col) ≤ Submodule.span ℝ (Set.range Aug.col) :=
    Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨.inl k, rfl⟩)
  have hmem : (∃ v, A.mulVec v = K) ↔ K ∈ Submodule.span ℝ (Set.range A.col) := by
    rw [← Matrix.range_mulVecLin, LinearMap.mem_range]
    simp
  rw [hmem, Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  constructor
  · intro hK
    have hge : Submodule.span ℝ (Set.range Aug.col) ≤ Submodule.span ℝ (Set.range A.col) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      rcases k with k | u
      · exact Submodule.subset_span ⟨k, rfl⟩
      · exact hK
    rw [le_antisymm hge hle]
  · intro h
    have heq := Submodule.eq_of_le_of_finrank_eq hle h.symm
    rw [heq, hcolK]
    exact Submodule.subset_span ⟨.inr (), rfl⟩

/-! ### The one-content exposure factor (H10) -/

section exposure

/-- 13.14 (H10): a nonnegative f with a one-sided Lipschitz bound f(t) ≤ f(s)+L(s−t) (s ≥ t ≥ 0),
continuous on [0,∞), whose integral from 0 converges, tends to zero. -/
theorem tendsto_zero_of_integral_tendsto {f : ℝ → ℝ} {L Hinf : ℝ} (hL : 0 < L)
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (hlip : ∀ s t, 0 ≤ t → t ≤ s → f t ≤ f s + L * (s - t))
    (hcont : ContinuousOn f (Ici 0))
    (hint : Tendsto (fun t ↦ ∫ u in (0:ℝ)..t, f u) atTop (𝓝 Hinf)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / (4 * L) with hδ
  have hδ0 : 0 < δ := by positivity
  have hdiff : Tendsto (fun t ↦ (∫ u in (0:ℝ)..t + δ, f u) - ∫ u in (0:ℝ)..t, f u) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ ∫ u in (0:ℝ)..t + δ, f u) atTop (𝓝 Hinf) :=
      hint.comp (tendsto_atTop_add_const_right _ δ tendsto_id)
    simpa using h1.sub hint
  obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp hdiff (ε * δ / 2) (by positivity)
  refine ⟨max T0 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  have hT := hT0 t ((le_max_left _ _).trans ht)
  rw [Real.dist_eq, sub_zero] at hT ⊢
  have hi : ∀ a b, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := fun a b ha hab ↦
    (hcont.mono (fun x hx ↦ by rw [uIcc_of_le hab] at hx; exact ha.trans hx.1)).intervalIntegrable
  have hsplit : (∫ u in (0:ℝ)..t + δ, f u) - ∫ u in (0:ℝ)..t, f u = ∫ u in t..t + δ, f u :=
    intervalIntegral.integral_interval_sub_left (hi 0 (t + δ) le_rfl (by linarith))
      (hi 0 t le_rfl ht0)
  rw [hsplit] at hT
  have hlow : δ * (f t - L * δ) ≤ ∫ u in t..t + δ, f u := by
    have : ∫ u in t..t + δ, (f t - L * δ) = δ * (f t - L * δ) := by simp; ring
    rw [← this]
    exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hi t (t + δ) ht0 (by linarith)) fun s hs ↦ by
        have := hlip s t ht0 hs.1
        nlinarith [hs.2]
  have hft := hf0 t ht0
  rw [abs_of_nonneg hft]
  have habs := (abs_lt.mp hT).2
  have : δ * (f t - L * δ) < ε * δ / 2 := lt_of_le_of_lt hlow habs
  have h2 : f t - L * δ < ε / 2 := by nlinarith
  have h3 : L * δ = ε / 4 := by rw [hδ]; field_simp
  linarith

/-- 13.14 (H10): the exposure factor e^{𝓛(t)}, 𝓛(t)=η[C(t)²−C(0)²]/2−(η/τ)∫_0^tC² of a presence path
with bounded derivative and bounded size tends to 0 when the squared-presence dose ∫_0^tC² is
unbounded, and to e^{−ηC(0)²/2−η𝓗_∞/τ} when the dose converges to 𝓗_∞. -/
theorem exposure_limits {η τ Cmax Dmax : ℝ} (hη : 0 < η) (hτ : 0 < τ) {Cp Dp : ℝ → ℝ}
    (hder : ∀ s, 0 ≤ s → HasDerivAt Cp (Dp s) s) (hD : ∀ s, 0 ≤ s → |Dp s| ≤ Dmax)
    (hC : ∀ s, 0 ≤ s → |Cp s| ≤ Cmax) :
    (Tendsto (fun t ↦ ∫ u in (0:ℝ)..t, Cp u ^ 2) atTop atTop →
      Tendsto (fun t ↦ Real.exp (η * (Cp t ^ 2 - Cp 0 ^ 2) / 2 - η / τ * ∫ u in (0:ℝ)..t, Cp u ^ 2))
        atTop (𝓝 0)) ∧
    (∀ Hinf, Tendsto (fun t ↦ ∫ u in (0:ℝ)..t, Cp u ^ 2) atTop (𝓝 Hinf) →
      Tendsto (fun t ↦ Real.exp (η * (Cp t ^ 2 - Cp 0 ^ 2) / 2 - η / τ * ∫ u in (0:ℝ)..t, Cp u ^ 2))
        atTop (𝓝 (Real.exp (-(η * Cp 0 ^ 2 / 2) - η * Hinf / τ)))) := by
  have hCmax : 0 ≤ Cmax := (abs_nonneg _).trans (hC 0 le_rfl)
  have hDmax : 0 ≤ Dmax := (abs_nonneg _).trans (hD 0 le_rfl)
  constructor
  · intro hinf
    apply Real.tendsto_exp_atBot.comp
    have hbound : ∀ t, 0 ≤ t → η * (Cp t ^ 2 - Cp 0 ^ 2) / 2 ≤ η * Cmax ^ 2 / 2 := by
      intro t ht
      have h1 := hC t ht
      have : Cp t ^ 2 ≤ Cmax ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith [sq_nonneg (Cp 0)]
    have hlin : Tendsto (fun t ↦ η * Cmax ^ 2 / 2 - η / τ * ∫ u in (0:ℝ)..t, Cp u ^ 2)
        atTop atBot :=
      tendsto_atBot_add_const_left _ _ ((tendsto_neg_atTop_atBot.comp
        (hinf.const_mul_atTop (by positivity : 0 < η / τ))).congr fun t ↦ by simp)
    refine tendsto_atBot_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop 0] with t ht
    linarith [hbound t ht]
  · intro Hinf hconv
    have hcont : ContinuousOn Cp (Ici 0) := fun s hs ↦ (hder s hs).continuousAt.continuousWithinAt
    -- the squared presence tends to zero
    have hsq : Tendsto (fun t ↦ Cp t ^ 2) atTop (𝓝 0) := by
      refine tendsto_zero_of_integral_tendsto (L := 2 * Cmax * Dmax + 1) (Hinf := Hinf)
        (by positivity) (fun t _ ↦ sq_nonneg _) (fun s t ht hts ↦ ?_) (hcont.pow 2) hconv
      have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun u ↦ Cp u ^ 2)
        (f' := fun u ↦ 2 * Cp u * Dp u) (a := t) (b := s) (C := 2 * Cmax * Dmax)
        (fun x hx ↦ by
          have := ((hder x (ht.trans hx.1)).pow 2).hasDerivWithinAt (s := Icc t s)
          convert this using 1; simp)
        (fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
          have h1 := hC x (ht.trans hx.1)
          have h2 := hD x (ht.trans hx.1)
          have : |Cp x| * |Dp x| ≤ Cmax * Dmax := mul_le_mul h1 h2 (abs_nonneg _) hCmax
          nlinarith) s ⟨hts, le_rfl⟩
      rw [Real.norm_eq_abs] at hmv
      have := (abs_le.mp hmv).1
      nlinarith [mul_nonneg (mul_nonneg hCmax hDmax) (sub_nonneg.mpr hts)]
    apply (Real.continuous_exp.tendsto _).comp
    have := ((hsq.sub_const (Cp 0 ^ 2)).const_mul η).div_const 2 |>.sub (hconv.const_mul (η / τ))
    convert this using 2
    ring

/-- 13.14 (H10), 13.18 (VH5.4): the one-content exposure bound. With presence C₋ ≤ p ≤ C₊ (C₋>0) and
delivery 0 ≤ K ≤ K₊ on [0,t], the integrating-factor value e^{𝓛(t)}[v₀+η∫_0^te^{−𝓛(s)}p(s)K(s)ds],
𝓛(s)=η[p(s)²−p(0)²]/2−(η/τ)∫_0^sp², is at most e^{ηC₊²/2}max{|v₀|e^{−ηp(0)²/2},τK₊/C₋} in absolute
value; with no delivery it is at most |v₀|e^{ηC₊²/2}. -/
theorem exposure_bound {η τ Cm CM KM v0 t : ℝ} {p K : ℝ → ℝ} (hη : 0 < η) (hτ : 0 < τ)
    (hCm : 0 < Cm) (ht : 0 ≤ t) (hpc : Continuous p)
    (hp : ∀ s ∈ Icc 0 t, Cm ≤ p s ∧ p s ≤ CM) (hK : ∀ s ∈ Icc 0 t, 0 ≤ K s ∧ K s ≤ KM)
    (hKi : IntervalIntegrable (fun s ↦ η * p s * K s) volume 0 t) :
    let 𝓛 := fun s ↦ η * (p s ^ 2 - p 0 ^ 2) / 2 - η / τ * ∫ u in (0:ℝ)..s, p u ^ 2
    |Real.exp (𝓛 t) * (v0 + ∫ s in (0:ℝ)..t, Real.exp (-𝓛 s) * (η * p s * K s))| ≤
      Real.exp (η * CM ^ 2 / 2) * max (|v0| * Real.exp (-(η * p 0 ^ 2 / 2))) (τ * KM / Cm) := by
  intro 𝓛
  set R := fun s ↦ η / τ * ∫ u in (0:ℝ)..s, p u ^ 2
  set A := Real.exp (-(η * p 0 ^ 2 / 2)) * v0
  set M := τ * KM / Cm
  have hp0 : Cm ≤ p 0 ∧ p 0 ≤ CM := hp 0 ⟨le_rfl, ht⟩
  have hCM : 0 < CM := hCm.trans_le (hp0.1.trans hp0.2)
  have hKM : 0 ≤ KM := (hK 0 ⟨le_rfl, ht⟩).1.trans (hK 0 ⟨le_rfl, ht⟩).2
  have hM : 0 ≤ M := by positivity
  -- R has derivative (η/τ)p² and is nondecreasing
  have hRd : ∀ x, HasDerivAt R (η / τ * p x ^ 2) x := fun x ↦
    ((hpc.pow 2).integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul (η / τ)
  have hR0 : R 0 = 0 := by simp [R]
  have hRt : 0 ≤ R t := by
    simp only [R]
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ht fun u _ ↦ sq_nonneg _)
  -- the rewritten integrand
  set g := fun s ↦ Real.exp (-(R t - R s)) * (Real.exp (-(η * p s ^ 2 / 2)) * (η * p s * K s))
  have hsplit : Real.exp (𝓛 t) * (v0 + ∫ s in (0:ℝ)..t, Real.exp (-𝓛 s) * (η * p s * K s)) =
      Real.exp (η * p t ^ 2 / 2) * (A * Real.exp (-R t) + ∫ s in (0:ℝ)..t, g s) := by
    rw [mul_add, mul_add, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    congr 1
    · have h𝓛 : 𝓛 t = η * p t ^ 2 / 2 + -(η * p 0 ^ 2 / 2) + -R t := by simp only [𝓛, R]; ring
      rw [h𝓛, Real.exp_add, Real.exp_add]
      simp only [A]
      ring
    · refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have h𝓛 : 𝓛 t + -𝓛 s = η * p t ^ 2 / 2 + -(R t - R s) + -(η * p s ^ 2 / 2) := by
        simp only [𝓛, R]; ring
      simp only [g]
      rw [← mul_assoc, ← Real.exp_add, h𝓛, Real.exp_add, Real.exp_add]
      ring
  -- the integrand lies between 0 and M times the derivative of e^{−(R t−R s)}
  set h := fun s ↦ Real.exp (-(R t - R s)) * (η / τ * p s ^ 2)
  have hg0 : ∀ s ∈ Icc 0 t, 0 ≤ g s := fun s hs ↦ by
    have hps : 0 ≤ p s := hCm.le.trans (hp s hs).1
    have hKs := (hK s hs).1
    simp only [g]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg hη.le hps) hKs))
  have hgM : ∀ s ∈ Icc 0 t, g s ≤ M * h s := fun s hs ↦ by
    obtain ⟨h1, h2⟩ := hp s hs
    obtain ⟨k1, k2⟩ := hK s hs
    have hps : 0 < p s := hCm.trans_le h1
    have he : Real.exp (-(η * p s ^ 2 / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := sq_nonneg (p s); nlinarith
    have hpk : η * p s * K s ≤ η / τ * p s ^ 2 * M := by
      simp only [M]
      have : p s * K s ≤ p s ^ 2 * (KM / Cm) := by
        have hk' : K s ≤ p s * (KM / Cm) := by
          rw [mul_div_assoc', le_div_iff₀ hCm]
          nlinarith
        nlinarith
      have hητ : η / τ * p s ^ 2 * (τ * KM / Cm) = η * (p s ^ 2 * (KM / Cm)) := by
        field_simp
      rw [hητ]; nlinarith
    simp only [g, h]
    have hE := Real.exp_pos (-(R t - R s))
    have hpos : 0 ≤ η * p s * K s := by positivity
    calc Real.exp (-(R t - R s)) * (Real.exp (-(η * p s ^ 2 / 2)) * (η * p s * K s)) ≤
        Real.exp (-(R t - R s)) * (η * p s * K s) := by
          apply mul_le_mul_of_nonneg_left _ hE.le; nlinarith
      _ ≤ Real.exp (-(R t - R s)) * (η / τ * p s ^ 2 * M) := mul_le_mul_of_nonneg_left hpk hE.le
      _ = M * (Real.exp (-(R t - R s)) * (η / τ * p s ^ 2)) := by ring
  have hhint : ∫ s in (0:ℝ)..t, h s = 1 - Real.exp (-R t) := by
    have hder : ∀ x ∈ uIcc 0 t, HasDerivAt (fun s ↦ Real.exp (-(R t - R s))) (h x) x := by
      intro x _
      have := (((hasDerivAt_const x (R t)).sub (hRd x)).neg).exp
      convert this using 1
      simp only [h, Pi.neg_apply, Pi.sub_apply]; ring_nf
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (by
      apply ContinuousOn.intervalIntegrable
      have hRc : Continuous R := continuous_iff_continuousAt.mpr fun x ↦ (hRd x).continuousAt
      exact ((Real.continuous_exp.comp ((continuous_const.sub hRc).neg)).mul
        (continuous_const.mul (hpc.pow 2))).continuousOn)]
    simp [hR0]
  have hRc : Continuous R := continuous_iff_continuousAt.mpr fun x ↦ (hRd x).continuousAt
  have hgi : IntervalIntegrable g volume 0 t := by
    have hc : Continuous (fun s ↦ Real.exp (-(R t - R s)) * Real.exp (-(η * p s ^ 2 / 2))) := by
      fun_prop
    exact (hKi.continuousOn_mul hc.continuousOn).congr fun s _ ↦ by simp only [g]; ring
  have hhi : IntervalIntegrable h volume 0 t := by
    have hRc : Continuous R := continuous_iff_continuousAt.mpr fun x ↦ (hRd x).continuousAt
    exact ((Real.continuous_exp.comp ((continuous_const.sub hRc).neg)).mul
      (continuous_const.mul (hpc.pow 2))).intervalIntegrable _ _
  have hI0 : 0 ≤ ∫ s in (0:ℝ)..t, g s := intervalIntegral.integral_nonneg ht hg0
  have hIM : ∫ s in (0:ℝ)..t, g s ≤ M * (1 - Real.exp (-R t)) := by
    rw [← hhint, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht hgi (hhi.const_mul M) hgM
  have hE : Real.exp (-R t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have hEp := Real.exp_pos (-R t)
  have hA : |A| = |v0| * Real.exp (-(η * p 0 ^ 2 / 2)) := by
    simp only [A, abs_mul, abs_of_pos (Real.exp_pos _)]; ring
  set Mx := max (|v0| * Real.exp (-(η * p 0 ^ 2 / 2))) M
  have hB : |A * Real.exp (-R t) + ∫ s in (0:ℝ)..t, g s| ≤ Mx := by
    have h1 : |A| ≤ Mx := hA ▸ le_max_left _ _
    have h2 : M ≤ Mx := le_max_right _ _
    rw [abs_le]
    have hAa := abs_le.mp (le_refl |A|)
    constructor
    · nlinarith [neg_abs_le A, abs_nonneg A]
    · nlinarith [le_abs_self A, abs_nonneg A]
  rw [hsplit, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hpt := hp t ⟨ht, le_rfl⟩
  have hexp : Real.exp (η * p t ^ 2 / 2) ≤ Real.exp (η * CM ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    have : p t ^ 2 ≤ CM ^ 2 := pow_le_pow_left₀ (hCm.le.trans hpt.1) hpt.2 2
    nlinarith
  calc Real.exp (η * p t ^ 2 / 2) * |A * Real.exp (-R t) + ∫ s in (0:ℝ)..t, g s| ≤
      Real.exp (η * CM ^ 2 / 2) * Mx :=
        mul_le_mul hexp hB (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := rfl

end exposure

/-! ### The one-content integrating factor along the reference -/

section referenceExposure

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- On the reference, with the identity response on element b alone, b's value drift is the presence
times b's rate times b's surprise. -/
theorem refDrift_value_element (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N) (b : Fin n)
    (a : T) (hk : ∀ δ : Fin n → ℝ, C.data.toPhysicalNoiseData.data.response δ b = δ b) (t : ℝ) :
    C.refDrift z t (.inr (.inr (.inl (i, b, a)))) =
      C.refPresence z i t * C.data.toPhysicalNoiseData.data.η b * C.refSurprise z a b t := by
  simp only [LearningRun.refDrift, assembledDrift, Sum.elim_inr, Sum.elim_inl, hk]
  rfl

/-- 13.14 (H10), 13.16 (C1), 13.19 (VF4): along the verified continuing reference, with the identity
response, content i's value element b at horizon a is
v(t)=e^{𝓛(t)}[v(0)+η∫_0^te^{−𝓛(s)}c(r_i(s))𝒥(s)ds], 𝓛(t)=η[c(t)²−c(0)²]/2−(η/τ)∫_0^tc², where
𝒥=κ_b+Σ_{j≠i}(ċ_j−c_j/τ)v_jb is the delivery plus the other contents' continuing forecasts. -/
theorem reference_integrating_factor (C : LearningRun Ω N n T Λ J 𝒩)
    (z : Ω) (i : Fin N) (b : Fin n) (a : T)
    (hk : ∀ δ : Fin n → ℝ, C.data.toPhysicalNoiseData.data.response δ b = δ b)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt C.data.toPhysicalNoiseData.data.presence
      (presenceDifferential C.data.toPhysicalNoiseData.data r) {r | 0 ≤ r} r)
    {t : ℝ} (ht : 0 ≤ t) (htH : t ≤ C.horizon) :
    let η := C.data.toPhysicalNoiseData.data.η b
    let τ := C.data.toPhysicalNoiseData.data.τ a
    let p := fun s ↦ C.refPresence z i s
    let Jz := fun s ↦ C.data.toPhysicalNoiseData.data.reward ((C.reference z).input s) b +
      C.refForecast z (Finset.univ.erase i) a b s
    let 𝓛 := fun s ↦ η * (p s ^ 2 - p 0 ^ 2) / 2 - η / τ * ∫ u in (0:ℝ)..s, p u ^ 2
    C.refValue z i b a t = Real.exp (𝓛 t) *
      (C.refValue z i b a 0 + ∫ s in (0:ℝ)..t, Real.exp (-𝓛 s) * (η * p s * Jz s)) := by
  intro η τ p Jz 𝓛
  set pr := fun s ↦ assembledPresenceRate C.data.toPhysicalNoiseData.data (C.refState z s) i
  set v := fun s ↦ C.refValue z i b a s
  have hpc : Continuous p := (learningRun_presence_continuous C z i).1
  have hrc : Continuous pr := (learningRun_presence_continuous C z i).2
  have hvc : Continuous v := ((continuous_apply _).comp
    ((C.reference z).path.IccExtend C.horizon.coe_nonneg).continuous)
  have hsurp : ∀ s, C.refSurprise z a b s = (pr s - p s / τ) * v s + Jz s := by
    intro s
    have hv : ∀ j, C.refValue z j b a s = mindValue (C.refState z s) j b a := fun j ↦ rfl
    simp only [LearningRun.refSurprise, assembledResidual, Jz, LearningRun.refForecast, pr, p, v,
      hv, LearningRun.refPresence]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  set μ := fun s ↦ -(η * p s * (pr s - p s / τ))
  set F := fun s ↦ η * p s * Jz s
  have hμc : Continuous μ := ((continuous_const.mul hpc).mul (hrc.sub (hpc.div_const _))).neg
  have hdrift : ∀ s, C.refDrift z s (.inr (.inr (.inl (i, b, a)))) = F s - μ s * v s := by
    intro s
    rw [refDrift_value_element C z i b a hk, hsurp s]
    simp only [F, μ]
    ring
  have hDint : IntervalIntegrable (fun s ↦ C.refDrift z s (.inr (.inr (.inl (i, b, a)))))
      volume 0 t := by
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (.inr (.inr (.inl (i, b, a))))
    have hall : IntervalIntegrable (fun s ↦ C.refDrift z s (.inr (.inr (.inl (i, b, a)))))
        volume 0 C.horizon :=
      ⟨proj.integrable_comp (C.reference z).integrable.1,
        proj.integrable_comp (C.reference z).integrable.2⟩
    exact hall.mono_set (by
      rw [uIcc_of_le ht, uIcc_of_le C.horizon.coe_nonneg]; exact Icc_subset_Icc le_rfl htH)
  have hFi : IntervalIntegrable F volume 0 t :=
    (hDint.add ((hμc.mul hvc).intervalIntegrable 0 t)).congr fun s _ ↦ by
      simp only [Pi.mul_apply, hdrift s]; ring
  have hw : ∀ s ∈ Icc 0 t,
      v s = v 0 + (∫ u in (0:ℝ)..s, (F u - μ u * v u)) + (fun _ ↦ (0:ℝ)) s := by
    intro s hs
    have hch := learningRun_value_change C z i b a le_rfl hs.1 (hs.2.trans htH)
    simp only [add_zero]
    rw [show (∫ u in (0:ℝ)..s, (F u - μ u * v u)) =
        ∫ u in (0:ℝ)..s, C.refDrift z u (.inr (.inr (.inl (i, b, a)))) from
      intervalIntegral.integral_congr fun u _ ↦ (hdrift u).symm]
    simp only [v] at hch ⊢
    linarith
  have hlv := linear_variation ht v (fun _ ↦ 0) μ F (hμc.intervalIntegrable _ _) hFi hvc
    continuous_const hw
  simp only [mul_zero, sub_zero, intervalIntegral.integral_zero, add_zero] at hlv
  have hexpo : ∀ s : ℝ, 0 ≤ s → s ≤ (C.horizon : ℝ) → (∫ u in (0:ℝ)..s, μ u) = -𝓛 s := by
    intro s hs hsH
    have hsq := learningRun_presence_sq_integral C hc z i le_rfl hs hsH
    have i1 : IntervalIntegrable (fun u ↦ -(η * (p u * pr u))) volume 0 s :=
      (continuous_const.mul (hpc.mul hrc)).neg.intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun u ↦ η / τ * p u ^ 2) volume 0 s :=
      (continuous_const.mul (hpc.pow 2)).intervalIntegrable _ _
    have hc' : (∫ u in (0:ℝ)..s, μ u) =
        ∫ u in (0:ℝ)..s, (-(η * (p u * pr u)) + η / τ * p u ^ 2) :=
      intervalIntegral.integral_congr (fun u _ ↦ by simp only [μ]; field_simp; ring)
    rw [hc', intervalIntegral.integral_add i1 i2, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [p, pr] at hsq ⊢
    rw [hsq]
    simp only [𝓛, p]
    ring
  simp only [v] at hlv
  rw [hlv, hexpo t ht htH, neg_neg]
  congr 2
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  simp only [F]
  rw [hexpo s hs.1 (hs.2.trans htH)]

/-- 13.14 (H10): along the reference, the credit η·c(r_i)·𝒥 with 𝒥 the delivery plus the other
contents' forecasts is interval integrable on [0,t] ⊆ [0,H]. -/
theorem reference_credit_integrable (C : LearningRun Ω N n T Λ J 𝒩)
    (z : Ω) (i : Fin N) (b : Fin n) (a : T)
    (hk : ∀ δ : Fin n → ℝ, C.data.toPhysicalNoiseData.data.response δ b = δ b)
    {t : ℝ} (ht : 0 ≤ t) (htH : t ≤ C.horizon) :
    IntervalIntegrable (fun s ↦ C.data.toPhysicalNoiseData.data.η b * C.refPresence z i s *
      (C.data.toPhysicalNoiseData.data.reward ((C.reference z).input s) b +
        C.refForecast z (Finset.univ.erase i) a b s)) volume 0 t := by
  set pr := fun s ↦ assembledPresenceRate C.data.toPhysicalNoiseData.data (C.refState z s) i
  have hpc : Continuous (fun s ↦ C.refPresence z i s) := (learningRun_presence_continuous C z i).1
  have hrc : Continuous pr := (learningRun_presence_continuous C z i).2
  have hvc : Continuous (fun s ↦ C.refValue z i b a s) := ((continuous_apply _).comp
    ((C.reference z).path.IccExtend C.horizon.coe_nonneg).continuous)
  have hDint : IntervalIntegrable (fun s ↦ C.refDrift z s (.inr (.inr (.inl (i, b, a)))))
      volume 0 t := by
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (.inr (.inr (.inl (i, b, a))))
    have hall : IntervalIntegrable (fun s ↦ C.refDrift z s (.inr (.inr (.inl (i, b, a)))))
        volume 0 C.horizon :=
      ⟨proj.integrable_comp (C.reference z).integrable.1,
        proj.integrable_comp (C.reference z).integrable.2⟩
    exact hall.mono_set (by
      rw [uIcc_of_le ht, uIcc_of_le C.horizon.coe_nonneg]; exact Icc_subset_Icc le_rfl htH)
  have hcorr : Continuous (fun s ↦ C.data.toPhysicalNoiseData.data.η b * C.refPresence z i s *
      ((pr s - C.refPresence z i s / C.data.toPhysicalNoiseData.data.τ a) *
        C.refValue z i b a s)) :=
    (continuous_const.mul hpc).mul ((hrc.sub (hpc.div_const _)).mul hvc)
  refine (hDint.sub (hcorr.intervalIntegrable 0 t)).congr fun s _ ↦ ?_
  have hv : ∀ j, C.refValue z j b a s = mindValue (C.refState z s) j b a := fun j ↦ rfl
  simp only [refDrift_value_element C z i b a hk, LearningRun.refSurprise, assembledResidual,
    LearningRun.refForecast, pr, hv, LearningRun.refPresence]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

/-- Every coordinate's reference drift is integrable on [0,t] ⊆ [0,H]. -/
theorem refDrift_integrable (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω)
    (j : CoordinateIndex (Fin N) n T Λ) {t : ℝ} (ht : 0 ≤ t) (htH : t ≤ C.horizon) :
    IntervalIntegrable (fun s ↦ C.refDrift z s j) volume 0 t := by
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hall : IntervalIntegrable (fun s ↦ C.refDrift z s j) volume 0 C.horizon :=
    ⟨proj.integrable_comp (C.reference z).integrable.1,
      proj.integrable_comp (C.reference z).integrable.2⟩
  exact hall.mono_set (by
    rw [uIcc_of_le ht, uIcc_of_le C.horizon.coe_nonneg]; exact Icc_subset_Icc le_rfl htH)

/-- 13.15 (S1), one content: on the reference the product of a content's presence and value changes
by the integral of ċ_iv_i+c_i·b^v_i, the presence a C¹ path and the value absolutely continuous (the
product rule in integrated form, with no derivative of the input). -/
theorem reference_presence_value_product (C : LearningRun Ω N n T Λ J 𝒩)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt C.data.toPhysicalNoiseData.data.presence
      (presenceDifferential C.data.toPhysicalNoiseData.data r) {r | 0 ≤ r} r)
    (z : Ω) (i : Fin N) (b : Fin n) (a : T) {t : ℝ} (ht : 0 ≤ t) (htH : t ≤ C.horizon) :
    C.refPresence z i t * C.refValue z i b a t - C.refPresence z i 0 * C.refValue z i b a 0 =
      ∫ u in (0:ℝ)..t, (assembledPresenceRate C.data.toPhysicalNoiseData.data (C.refState z u) i *
        C.refValue z i b a u +
          C.refPresence z i u * C.refDrift z u (.inr (.inr (.inl (i, b, a))))) := by
  set p := fun s ↦ C.refPresence z i s
  set pr := fun s ↦ assembledPresenceRate C.data.toPhysicalNoiseData.data (C.refState z s) i
  set v := fun s ↦ C.refValue z i b a s
  set D := fun s ↦ C.refDrift z s (.inr (.inr (.inl (i, b, a))))
  have hpc : Continuous p := (learningRun_presence_continuous C z i).1
  have hrc : Continuous pr := (learningRun_presence_continuous C z i).2
  have hDi : IntervalIntegrable D volume 0 t := refDrift_integrable C z _ ht htH
  set Cf := fun s ↦ p 0 + ∫ u in (0:ℝ)..s, pr u
  set Z := fun s ↦ v 0 + ∫ u in (0:ℝ)..s, D u
  have hCf : ∀ s ∈ Icc 0 t, Cf s = p s := by
    intro s hs
    have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1 hpc.continuousOn
      (fun x hx ↦ (learningRun_presence_hasDerivAt C hc z i hx.1
        (hx.2.trans_le (hs.2.trans htH))).hasDerivWithinAt) (hrc.intervalIntegrable _ _)
    simp only [Cf]; linarith
  have hZ : ∀ s ∈ Icc 0 t, Z s = v s := by
    intro s hs
    have := learningRun_value_change C z i b a le_rfl hs.1 (hs.2.trans htH)
    simp only [Z, D, v]; linarith
  have hconst : ∀ c : ℝ, AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) 0 t := fun c ↦
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have hCfac : AbsolutelyContinuousOnInterval Cf 0 t :=
    (hconst _).add ((hrc.intervalIntegrable 0 t).absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc)
  have hZac : AbsolutelyContinuousOnInterval Z 0 t :=
    (hconst _).add (hDi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hprod := hCfac.integral_deriv_mul_eq_sub hZac
  have hderiv : ∀ᵐ x, x ∈ uIoc (0:ℝ) t →
      deriv Cf x * Z x + Cf x * deriv Z x = pr x * v x + p x * D x := by
    filter_upwards [hDi.ae_hasDerivAt_integral] with x hx hxI
    have hxc : x ∈ uIcc (0:ℝ) t := uIoc_subset_uIcc hxI
    have hdZ : HasDerivAt Z (D x) x := (hx hxc 0 left_mem_uIcc).const_add (v 0)
    have hdC : HasDerivAt Cf (pr x) x :=
      ((hrc.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add (p 0)
    have hxI' : x ∈ Icc 0 t := by
      rw [uIoc_of_le ht] at hxI; exact ⟨hxI.1.le, hxI.2⟩
    rw [hdC.deriv, hdZ.deriv, hZ x hxI', hCf x hxI']
  rw [intervalIntegral.integral_congr_ae hderiv, hCf t ⟨ht, le_rfl⟩, hCf 0 ⟨le_rfl, ht⟩,
    hZ t ⟨ht, le_rfl⟩, hZ 0 ⟨le_rfl, ht⟩] at hprod
  exact hprod.symm

/-- 13.15 (S1): on the reference, with the identity response on element b alone, the forecast
Π=Σ_ic_iv_i of element b at horizon τ satisfies, in integrated form, Π̇=(1+η𝒮)δ−K+Π/τ (𝒮=Σ_ic_i², δ
the surprise, K the delivery), and its discounted course is
e^{−t/τ}Π(t)−Π(0)=∫_0^te^{−s/τ}[(1+η𝒮)δ−K]. -/
theorem reference_forecast_course (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (b : Fin n) (a : T)
    (hk : ∀ δ : Fin n → ℝ, C.data.toPhysicalNoiseData.data.response δ b = δ b)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt C.data.toPhysicalNoiseData.data.presence
      (presenceDifferential C.data.toPhysicalNoiseData.data r) {r | 0 ≤ r} r)
    {t : ℝ} (ht : 0 ≤ t) (htH : t ≤ C.horizon) :
    let η := C.data.toPhysicalNoiseData.data.η b
    let τ := C.data.toPhysicalNoiseData.data.τ a
    let P := fun s ↦ ∑ i, C.refPresence z i s * C.refValue z i b a s
    let K := fun s ↦ C.data.toPhysicalNoiseData.data.reward ((C.reference z).input s) b
    let Sq := fun s ↦ ∑ i, C.refPresence z i s ^ 2
    (∀ s ∈ Icc 0 t, P s = P 0 +
      ∫ u in (0:ℝ)..s, ((1 + η * Sq u) * C.refSurprise z a b u - K u + P u / τ)) ∧
    Real.exp (-t / τ) * P t - P 0 =
      ∫ s in (0:ℝ)..t, Real.exp (-s / τ) * ((1 + η * Sq s) * C.refSurprise z a b s - K s) := by
  intro η τ P K Sq
  set d := C.data.toPhysicalNoiseData.data
  set δ := fun s ↦ C.refSurprise z a b s
  set g := fun i s ↦ assembledPresenceRate d (C.refState z s) i * C.refValue z i b a s +
    C.refPresence z i s * C.refDrift z s (.inr (.inr (.inl (i, b, a))))
  have hpc : ∀ i, Continuous (fun s ↦ C.refPresence z i s) := fun i ↦
    (learningRun_presence_continuous C z i).1
  have hrc : ∀ i, Continuous (fun s ↦ assembledPresenceRate d (C.refState z s) i) := fun i ↦
    (learningRun_presence_continuous C z i).2
  have hvc : ∀ i, Continuous (fun s ↦ C.refValue z i b a s) := fun i ↦ ((continuous_apply _).comp
    ((C.reference z).path.IccExtend C.horizon.coe_nonneg).continuous)
  have hPc : Continuous P := continuous_finsetSum _ fun i _ ↦ (hpc i).mul (hvc i)
  have hgi : ∀ i {s : ℝ}, 0 ≤ s → s ≤ C.horizon → IntervalIntegrable (g i) volume 0 s :=
    fun i s hs hsH ↦ (((hrc i).mul (hvc i)).intervalIntegrable 0 s).add
      ((refDrift_integrable C z _ hs hsH).continuousOn_mul (hpc i).continuousOn)
  have hsurp : ∀ s, δ s = K s + ∑ i, (assembledPresenceRate d (C.refState z s) i -
      C.refPresence z i s / τ) * C.refValue z i b a s := by
    intro s; rfl
  have hsum : ∀ s, ∑ i, g i s = (1 + η * Sq s) * δ s - K s + P s / τ := by
    intro s
    simp only [g, refDrift_value_element C z _ b a hk]
    have e1 : ∑ i, assembledPresenceRate d (C.refState z s) i * C.refValue z i b a s =
        δ s - K s + P s / τ := by
      rw [hsurp s]
      simp only [P, sub_mul, Finset.sum_sub_distrib, Finset.sum_div]
      have : ∀ i, C.refPresence z i s / τ * C.refValue z i b a s =
          C.refPresence z i s * C.refValue z i b a s / τ := fun i ↦ by ring
      simp only [this]; ring
    have e2 : ∑ i, C.refPresence z i s * (C.refPresence z i s * η * δ s) = η * Sq s * δ s := by
      simp only [Sq, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Finset.sum_add_distrib, e1]
    change _ + ∑ i, C.refPresence z i s * (C.refPresence z i s * η * δ s) = _
    rw [e2]; ring
  have hint : ∀ s ∈ Icc 0 t, P s = P 0 +
      ∫ u in (0:ℝ)..s, ((1 + η * Sq u) * δ u - K u + P u / τ) := by
    intro s hs
    have hsH : s ≤ C.horizon := hs.2.trans htH
    have h := fun i ↦ reference_presence_value_product C hc z i b a hs.1 hsH
    have : P s - P 0 = ∑ i, ∫ u in (0:ℝ)..s, g i u := by
      simp only [P, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ h i
    rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ hgi i hs.1 hsH)] at this
    simp only [hsum] at this
    linarith
  refine ⟨hint, ?_⟩
  -- the discounted course from the integrated form
  have hμ : IntervalIntegrable (fun _ : ℝ ↦ -1 / τ) volume 0 t := intervalIntegrable_const
  have hFi : IntervalIntegrable (fun u ↦ (1 + η * Sq u) * δ u - K u) volume 0 t := by
    have := (IntervalIntegrable.sum Finset.univ (fun i _ ↦ hgi i ht htH)).sub
      ((hPc.div_const τ).intervalIntegrable 0 t)
    refine this.congr fun u _ ↦ ?_
    simp only [Finset.sum_apply, hsum]; ring
  have hw : ∀ s ∈ Icc 0 t, P s = P 0 +
      (∫ u in (0:ℝ)..s, (((1 + η * Sq u) * δ u - K u) - -1 / τ * P u)) + (fun _ ↦ (0:ℝ)) s := by
    intro s hs
    rw [hint s hs, add_zero]
    congr 2
    funext u; ring
  have hlv := linear_variation ht P (fun _ ↦ 0) (fun _ ↦ -1 / τ) _ hμ hFi hPc continuous_const hw
  have hexp : ∀ s, (∫ u in (0:ℝ)..s, (-1 / τ : ℝ)) = -s / τ := fun s ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  simp only [hexp, mul_zero, intervalIntegral.integral_zero, sub_zero, add_zero] at hlv
  rw [hlv, neg_div, neg_neg, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  ring

end referenceExposure

/-- An endpoint F_t=e^L(F_0+A) is below, at or above its entering value F_0 exactly as A is below,
at or above (e^{−L}−1)F_0. -/
theorem endpoint_tests {L F0 A Ft : ℝ} (h : Ft = Real.exp L * (F0 + A)) :
    (Ft < F0 ↔ A < (Real.exp (-L) - 1) * F0) ∧ (Ft = F0 ↔ A = (Real.exp (-L) - 1) * F0) ∧
      (F0 < Ft ↔ (Real.exp (-L) - 1) * F0 < A) := by
  have he := Real.exp_pos (-L)
  have key : (Real.exp (-L) - 1) * F0 - A = Real.exp (-L) * (F0 - Ft) := by
    rw [h, mul_sub, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring
  refine ⟨⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩, ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩, ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩⟩
  · have := mul_pos he (sub_pos.mpr h1); linarith
  · have h2 : 0 < Real.exp (-L) * (F0 - Ft) := by linarith
    have := (mul_pos_iff_of_pos_left he).mp h2; linarith
  · rw [h1, sub_self, mul_zero] at key; linarith
  · have h2 : Real.exp (-L) * (F0 - Ft) = 0 := by linarith
    have := (mul_eq_zero.mp h2).resolve_left he.ne'; linarith
  · have := mul_neg_of_pos_of_neg he (sub_neg.mpr h1); linarith
  · have h2 : Real.exp (-L) * (F0 - Ft) < 0 := by linarith
    by_contra hc; push Not at hc
    have := mul_nonneg he.le (sub_nonneg.mpr hc); linarith

/-! ### The integrating factor on the actual run, with its own innovation -/

section actualExposure

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Along a continuous path with nonnegative traces, every content's presence rate is continuous. -/
theorem presenceRate_path_continuous (d : MindDriftData (Fin N) n T Λ)
    (hd : PhysicalCoefficientRegularity d) (x : ℝ → MindState (Fin N) n T Λ) (hx : Continuous x)
    (hxr : ∀ s i, 0 ≤ mindTrace (x s) i) (j : Fin N) :
    Continuous (fun s ↦ assembledPresenceRate d (x s) j) := by
  have hreg := extendMindData_regular d hd
  have heq : (fun s ↦ assembledPresenceRate d (x s) j) =
      fun s ↦ assembledPresenceRate (extendMindData d) (x s) j := by
    funext s
    simp only [assembledPresenceRate, extendMindData, Function.comp_apply,
      positiveVector_properties.2.2.2 _ (hxr s j)]
  rw [heq]
  unfold assembledPresenceRate
  apply continuous_finsetSum
  intro l _
  apply Continuous.mul
  · apply Continuous.mul
    · exact (continuous_apply l).comp (hreg.derivative.continuous.comp
        (continuous_pi fun l ↦ (continuous_apply _).comp hx))
    · exact continuous_const
  · exact ((continuous_apply _).comp hx).sub ((continuous_apply _).comp hx)

/-- 13.19 (VF4): on the actual run of a draw, with the identity response on element b and no
delivery to element b on [0,t], content z's value is
v(t)=e^{𝓛(t)}[v(0)+η∫_0^te^{−𝓛}c𝒥_{−z}+(e^{−𝓛(t)}𝒩(t)−∫_0^te^{−𝓛}μ𝒩)], 𝓛=η[c²−c(0)²]/2−(η/τ)∫c²,
μ=−ηc(ċ−c/τ), 𝒥_{−z}=Σ_{j≠z}(ċ_j−c_j/τ)v_j and 𝒩 the run's own innovation of v_zb(a): the last
bracket is the integration-by-parts value of ∫_0^te^{−𝓛}d𝒩, with an adapted integrand. -/
theorem actual_integrating_factor (G : PhysicalGlobalData N n T Λ)
    (hc : ∀ r : Λ → ℝ, 0 ≤ r → HasFDerivWithinAt G.data.presence
      (presenceDifferential G.data r) {r | 0 ≤ r} r)
    (z : Fin N) (b : Fin n) (a : T) (hk : ∀ δ : Fin n → ℝ, G.data.response δ b = δ b) {t : ℝ}
    (ht : 0 ≤ t)
    (no_delivery : ∀ s ∈ Icc 0 t, G.data.reward (G.input s) b = 0) :
    let η := G.data.η b
    let τ := G.data.τ a
    let p := fun s ↦ G.data.presence (mindTrace (G.state s) z)
    let pr := fun s ↦ assembledPresenceRate G.data (G.state s) z
    let Jo := fun s ↦ ∑ j ∈ Finset.univ.erase z, (assembledPresenceRate G.data (G.state s) j -
      G.data.presence (mindTrace (G.state s) j) / τ) * mindValue (G.state s) j b a
    let 𝓛 := fun s ↦ η * (p s ^ 2 - p 0 ^ 2) / 2 - η / τ * ∫ u in (0:ℝ)..s, p u ^ 2
    let μ := fun s ↦ -(η * p s * (pr s - p s / τ))
    let ξ := fun s : ℝ ↦ G.driver s.toNNReal (.inr (.inr (.inl (z, b, a))))
    mindValue (G.state t) z b a = Real.exp (𝓛 t) * (mindValue (G.state 0) z b a +
      (∫ s in (0:ℝ)..t, Real.exp (-𝓛 s) * (η * p s * Jo s)) +
      (Real.exp (-𝓛 t) * ξ t - ∫ s in (0:ℝ)..t, Real.exp (-𝓛 s) * μ s * ξ s)) := by
  intro η τ p pr Jo 𝓛 μ ξ
  have hd : PhysicalCoefficientRegularity G.data := G.regular
  set y : ℝ → MindState (Fin N) n T Λ := fun s ↦ G.state (max s 0)
  have hfields := physicalGlobal_coordinate_fields G
  have hyc : Continuous y := G.state.continuous.comp (continuous_id.max continuous_const)
  have hyr : ∀ s i, 0 ≤ mindTrace (y s) i := fun s i l ↦
    (hfields.2 (max s 0) (le_max_right _ _)).2 i l
  have hyeq : ∀ s, 0 ≤ s → y s = G.state s := fun s hs ↦ by simp [y, max_eq_left hs]
  -- continuity of presence and rate on [0,∞) through y
  have hpy := presence_path_continuous G.data hd y hyc hyr z
  have hry := presenceRate_path_continuous G.data hd y hyc hyr z
  set py := fun s ↦ G.data.presence (mindTrace (y s) z)
  set ry := fun s ↦ assembledPresenceRate G.data (y s) z
  have hpe : ∀ s, 0 ≤ s → p s = py s := fun s hs ↦ by simp only [p, py, hyeq s hs]
  have hre : ∀ s, 0 ≤ s → pr s = ry s := fun s hs ↦ by simp only [pr, ry, hyeq s hs]
  set μy := fun s ↦ -(η * py s * (ry s - py s / τ))
  have hμy : Continuous μy := by fun_prop
  have hμe : ∀ s, 0 ≤ s → μ s = μy s := fun s hs ↦ by simp only [μ, μy, hpe s hs, hre s hs]
  -- the value as a scalar path and its innovation
  set v := fun s ↦ mindValue (G.state s) z b a
  have hvc : Continuous v := (continuous_apply _).comp G.state.continuous
  have hξc : Continuous ξ := (continuous_apply _).comp (G.driver.continuous.comp
    continuous_real_toNNReal)
  set F := fun s ↦ η * p s * Jo s
  -- the drift on [0,t] is F − μ v
  have hdrift : ∀ s ∈ Icc 0 t, assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
      (.inr (.inr (.inl (z, b, a)))) = F s - μ s * v s := by
    intro s hs
    rw [valueDrift_eq, hk]
    simp only [assembledResidual, no_delivery s hs, zero_add, F, μ, v, Jo, p, pr]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    ring
  have hDint :=
    physicalGlobal_drift_coordinate_integrable G (.inr (.inr (.inl (z, b, a)))) le_rfl ht
  have hμi : IntervalIntegrable μ volume 0 t := (hμy.intervalIntegrable 0 t).congr fun s hs ↦ by
    rw [uIoc_of_le ht] at hs; exact (hμe s hs.1.le).symm
  have hFi : IntervalIntegrable F volume 0 t := by
    have hμv : IntervalIntegrable (fun s ↦ μ s * v s) volume 0 t :=
      ((hμy.mul hvc).intervalIntegrable 0 t).congr fun s hs ↦ by
        rw [uIoc_of_le ht] at hs; simp only [Pi.mul_apply, hμe s hs.1.le]
    exact (hDint.add hμv).congr fun s hs ↦ by
      rw [uIoc_of_le ht] at hs
      simp only [hdrift s ⟨hs.1.le, hs.2⟩]; ring
  have hw : ∀ s ∈ Icc 0 t, v s = v 0 + (∫ u in (0:ℝ)..s, (F u - μ u * v u)) + ξ s := by
    intro s hs
    have e := physicalGlobal_coordinate_equation G s hs.1 (.inr (.inr (.inl (z, b, a))))
    simp only [add_zero] at e
    change v s = v 0 + _ + ξ s
    rw [show v s = G.state s (.inr (.inr (.inl (z, b, a)))) from rfl, e]
    congr 2
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hs.1] at hu
    exact hdrift u ⟨hu.1, hu.2.trans hs.2⟩
  have hlv := linear_variation ht v ξ μ F hμi hFi hvc hξc hw
  -- the exponent: ∫_0^sμ = −𝓛(s)
  have hsq : ∀ s, 0 ≤ s → ∫ u in (0:ℝ)..s, p u * pr u = (p s ^ 2 - p 0 ^ 2) / 2 := by
    intro s hs
    have hint : ∫ u in (0:ℝ)..s, p u * pr u = ∫ u in (0:ℝ)..s, py u * ry u :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le hs] at hu; simp only [hpe u hu.1, hre u hu.1]
    rw [hint, hpe s hs, hpe 0 le_rfl,
      show (py s ^ 2 - py 0 ^ 2) / 2 = py s ^ 2 / 2 - py 0 ^ 2 / 2 by ring]
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs
      ((hpy.pow 2).div_const 2).continuousOn
    · intro x hx
      have hdx := physicalGlobal_presence_derivative G hc x hx.1.le z
      have hdy : HasDerivWithinAt py (ry x) (Ici x) x := by
        have h1 := hdx.mono (Ici_subset_Ici.mpr hx.1.le)
        refine (h1.congr_of_mem (fun u hu ↦ ?_) (Set.mem_Ici.mpr le_rfl)).congr_deriv ?_
        · simp only [py, hyeq u (hx.1.le.trans hu)]
        · simp only [ry, hyeq x hx.1.le]
      have hdy' : HasDerivWithinAt py (ry x) (Ioi x) x := hdy.mono Ioi_subset_Ici_self
      have := (hdy'.pow 2).div_const 2
      convert this using 1
      simp
      ring
    · exact (hpy.mul hry).intervalIntegrable _ _
  have hexpo : ∀ s, 0 ≤ s → (∫ u in (0:ℝ)..s, μ u) = -𝓛 s := by
    intro s hs
    have i1 : IntervalIntegrable (fun u ↦ p u * pr u) volume 0 s :=
      ((hpy.mul hry).intervalIntegrable 0 s).congr fun u hu ↦ by
        rw [uIoc_of_le hs] at hu; simp only [Pi.mul_apply, hpe u hu.1.le, hre u hu.1.le]
    have i2 : IntervalIntegrable (fun u ↦ p u ^ 2) volume 0 s :=
      ((hpy.pow 2).intervalIntegrable 0 s).congr fun u hu ↦ by
        rw [uIoc_of_le hs] at hu; simp only [Pi.pow_apply, hpe u hu.1.le]
    have hc' : (∫ u in (0:ℝ)..s, μ u) =
        ∫ u in (0:ℝ)..s, (-η * (p u * pr u) + η / τ * p u ^ 2) :=
      intervalIntegral.integral_congr (fun u _ ↦ by simp only [μ]; field_simp; ring)
    rw [hc', intervalIntegral.integral_add (i1.const_mul (-η)) (i2.const_mul (η / τ)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hsq s hs]
    simp only [𝓛]
    ring
  have hB : (∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * F s) =
      ∫ s in (0:ℝ)..t, Real.exp (-𝓛 s) * (η * p s * Jo s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; simp only [hexpo s hs.1, F]
  have hC : (∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * μ s * ξ s) =
      ∫ s in (0:ℝ)..t, Real.exp (-𝓛 s) * μ s * ξ s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; simp only [hexpo s hs.1]
  refine hlv.trans ?_
  rw [hexpo t ht, neg_neg, hB, hC]

end actualExposure

end
end MindFormal
