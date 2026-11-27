import MindFormal.Tools.A695LearningValue.FadingValue
import MindFormal.Tools.A695LearningValue.ValueError
import MindFormal.Run.A695LearningValue.DirectActivity
import MindFormal.Chapters.Ch08.DirectValueBounds

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.Direct
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped Topology NNReal BigOperators

variable {N n : ℕ} {T : Type*} [Fintype T]

def activityRadius (nu g H z : ℝ) : ℝ :=
  2 * (nu * (1 - g) * H + z) * Real.exp (2 * nu * H)

def valueLinear (eta lam tau P : ℝ) (m : ℕ) : ℝ :=
  eta * m * (lam + tau⁻¹) * P ^ 2

def valueDefect (eta lam tau H X F Kmax : ℝ) (m : ℕ) : ℝ :=
  eta * X * H * (Kmax + m * (lam + tau⁻¹) * (F + (F + X)) * (eta * F * Kmax * H))

def valueError (eta lam tau H X F Kmax z : ℝ) (m : ℕ) : ℝ :=
  (z + valueDefect eta lam tau H X F Kmax m) *
    Real.exp (valueLinear eta lam tau (F + X) m * H)

def nativeValues (G : SharpPath N n T Unit) (b : Fin n) (a : T) (t : ℝ) : Fin N → ℝ :=
  fun i ↦ mindValue (G.state t) i b a

def nativeGamma (G : SharpPath N n T Unit) (a : T) (t : ℝ) (i : Fin N) : ℝ :=
  G.data.rate () * mindActivity (G.state t) i -
    (G.data.rate () + (G.data.τ a)⁻¹) * mindTrace (G.state t) i ()

theorem native_value_writer (G : SharpPath N n T Unit) (b : Fin n) (a : T)
    (hp : ∀ r : Unit → ℝ, 0 ≤ r → G.data.presence r = r ())
    (hd : ∀ r : Unit → ℝ, 0 ≤ r → G.data.presenceDerivative r () = 1)
    (hr : ∀ z, G.data.response z = z) (t : ℝ) (i : Fin N) :
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inr (.inr (.inl (i, b, a)))) =
      DirectValueBounds.writer (G.data.η b) (G.data.reward (G.input t) b)
        (fun j ↦ mindTrace (G.state t) j ()) (nativeGamma G a t) (nativeValues G b a t) i := by
  have hc (j : Fin N) : G.data.presence (mindTrace (G.state t) j) = mindTrace (G.state t) j () :=
    hp _ ((G.physical t).2 j)
  have hdc (j : Fin N) : assembledPresenceRate G.data (G.state t) j =
      G.data.rate () * (mindActivity (G.state t) j - mindTrace (G.state t) j ()) := by
    simp only [assembledPresenceRate, Fintype.sum_unique, hd _ ((G.physical t).2 j), one_mul]
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, hc, hr, assembledResidual,
    hdc, DirectValueBounds.writer, nativeGamma, nativeValues, div_eq_mul_inv]
  congr 1
  · ring
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The reference bank appearing in (25) has its bound derived from
its explicit positive kernel. F is the entering native trace array. -/
theorem reference_bound {H lam chi eta Fmax Kmax : ℝ} (hH : 0 ≤ H)
    (hlam : 0 ≤ lam) (hchi : 0 ≤ chi) (heta : 0 ≤ eta)
    (hF : 0 ≤ Fmax) (hmax : 0 ≤ Kmax) (F : Fin N → ℝ)
    (hstart : ∀ i, F i ∈ Icc 0 Fmax) (K : ℝ → ℝ)
    (hK : IntervalIntegrable K volume 0 H)
    (hbound : ∀ t ∈ Icc 0 H, |K t| ≤ Kmax) :
    ∀ t ∈ Icc 0 H, ∀ i,
      |fadingBank hH lam chi eta F K hK t i| ≤ eta * Fmax * Kmax * H := by
  intro t ht i
  rw [fadingBank, fadingExtension_on hH lam chi K hK ht, abs_mul,
    abs_of_nonneg (mul_nonneg heta (hstart i).1)]
  have hb := fadingScalar_bound hH hlam hchi hmax hK hbound ht
  have he := mul_le_mul (mul_le_mul_of_nonneg_left (hstart i).2 heta) hb
    (abs_nonneg _) (mul_nonneg heta hF)
  exact he.trans_eq (by ring)

set_option maxHeartbeats 1200000 in
-- The finite-coordinate integral comparison expands the full native writer.
/-- The pathwise direct III estimate. Its premises are the printed
linear-presence/identity-response corner, entering state, primary schedule
and original innovation bounds. The activity/trace/coefficient and
reference bounds are all derived inside this theorem. -/
theorem direct_value_bound (G : SharpPath N n T Unit) (b : Fin n) (a : T)
    {H zx zv Fmax Kmax : ℝ} (hH : 0 ≤ H) (hzx : 0 ≤ zx) (hzv : 0 ≤ zv)
    (hF : 0 ≤ Fmax) (hmax : 0 ≤ Kmax) (hlam : 0 < G.data.rate ())
    (htau : 0 < G.data.τ a) (heta : 0 ≤ G.data.η b)
    (hp : ∀ r : Unit → ℝ, 0 ≤ r → G.data.presence r = r ())
    (hd : ∀ r : Unit → ℝ, 0 ≤ r → G.data.presenceDerivative r () = 1)
    (hr : ∀ z, G.data.response z = z)
    (hx0 : ∀ i, mindActivity (G.state 0) i = 0)
    (hv0 : ∀ i, mindValue (G.state 0) i b a = 0)
    (hr0 : ∀ i, mindTrace (G.state 0) i () ≤ Fmax)
    (K : ℝ → ℝ) (hK : IntervalIntegrable K volume 0 H)
    (hKactual : ∀ t ∈ Icc 0 H, G.data.reward (G.input t) b = K t)
    (hKmax : ∀ t ∈ Icc 0 H, |K t| ≤ Kmax)
    (hnoiseX : ∀ t ∈ Icc 0 H, ∀ i, |G.driver t.toNNReal (.inr (.inl i))| ≤ zx)
    (hnoiseV : ∀ t ∈ Icc 0 H, ∀ i, |G.driver t.toNNReal (.inr (.inr (.inl (i, b, a))))| ≤ zv) :
    let F := fun i ↦ mindTrace (G.state 0) i ()
    let lam := G.data.rate ()
    let eta := G.data.η b
    let chi := eta * (lam + (G.data.τ a)⁻¹) * (∑ i, F i ^ 2) / (2 * lam)
    let X := activityRadius G.data.activity.ν G.data.activity.g H zx
    ∀ t ∈ Icc 0 H, ∀ i,
      |mindValue (G.state t) i b a - eta * F i * fadingScalar lam chi K t| ≤
        valueError eta lam (G.data.τ a) H X Fmax Kmax zv N := by
  intro F lam eta chi X
  let A := lam + (G.data.τ a)⁻¹
  let P := Fmax + X
  let V := eta * Fmax * Kmax * H
  let L := eta * N * A * P ^ 2
  let D := eta * X * (Kmax + N * A * (Fmax + P) * V)
  let vb := fadingBank hH lam chi eta F K hK
  let v := nativeValues G b a
  let f := fun t i ↦ assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
    (.inr (.inr (.inl (i, b, a))))
  let rb := fun t i ↦ F i * Real.exp (-lam * t)
  let gb := fun t i ↦ -A * rb t i
  let fb := fun t i ↦ DirectValueBounds.writer eta (K t) (rb t) (gb t) (vb t) i
  let w := fun (t : ℝ) (i : Fin N) ↦ G.driver t.toNNReal (.inr (.inr (.inl (i, b, a))))
  have hA : 0 ≤ A := add_nonneg hlam.le (inv_pos.mpr htau).le
  have hX : 0 ≤ X := by
    dsimp only [X, activityRadius]
    have hm : 0 ≤ 1 - G.data.activity.g := sub_nonneg.mpr G.data.activity.g_lt_one.le
    exact mul_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (mul_nonneg G.data.activity.ν_pos.le hm) hH) hzx)) (Real.exp_pos _).le
  have hP : 0 ≤ P := add_nonneg hF hX
  have hV : 0 ≤ V := by positivity
  have hL : 0 ≤ L := by positivity
  have hD : 0 ≤ D := by positivity
  have hchi : 0 ≤ chi := by
    dsimp only [chi]
    exact div_nonneg (mul_nonneg (mul_nonneg heta hA) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (F i)))
      (by positivity)
  have hchimul : 2 * lam * chi = eta * A * ∑ j, F j ^ 2 := by
    dsimp only [chi, A]
    have hln : lam ≠ 0 := hlam.ne'
    field_simp [hln]
  have hFstart (i : Fin N) : F i ∈ Icc 0 Fmax := ⟨(G.physical 0).2 i (), hr0 i⟩
  have hvc : Continuous v := by
    change Continuous (fun t i ↦ G.state t (.inr (.inr (.inl (i, b, a)))))
    have hc := G.state.continuous
    fun_prop
  have hvbc : Continuous vb := fadingBank_continuous hH lam chi eta F K hK
  have hfit (i : Fin N) : IntervalIntegrable (fun t ↦ f t i) volume 0 H :=
    G.drift_integrable _ le_rfl hH
  have hf : IntervalIntegrable f volume 0 H := by
    constructor <;> apply Integrable.of_eval <;> intro i
    · exact (hfit i).1
    · exact (hfit i).2
  have hfb : IntervalIntegrable fb volume 0 H := by
    have hsum : Continuous (fun t ↦ ∑ j, gb t j * vb t j) :=
      continuous_finsetSum _ fun j _ ↦
        (show Continuous (fun t ↦ gb t j) by dsimp only [gb, rb]; fun_prop).mul
          ((continuous_apply j).comp hvbc)
    have hbi (i : Fin N) : IntervalIntegrable (fun t ↦ fb t i) volume 0 H :=
      (hK.add (hsum.intervalIntegrable 0 H)).continuousOn_mul
        (by dsimp only [rb]; fun_prop)
    constructor <;> apply Integrable.of_eval <;> intro i
    · exact (hbi i).1
    · exact (hbi i).2
  have hv : ∀ t ∈ Icc 0 H, v t = v 0 + (∫ s in (0 : ℝ)..t, f s) + w t := by
    intro t ht
    have hft := hf.mono_set (show uIcc (0 : ℝ) t ⊆ uIcc 0 H by
      rw [uIcc_of_le ht.1, uIcc_of_le hH]; exact Icc_subset_Icc le_rfl ht.2)
    ext i
    have heval := (ContinuousLinearMap.proj i : (Fin N → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hft
    simp only [ContinuousLinearMap.proj_apply] at heval
    have hi := G.increment (.inr (.inr (.inl (i, b, a)))) rfl le_rfl ht.1
    rw [Real.toNNReal_zero, G.driver_zero, Pi.zero_apply, sub_zero] at hi
    change v t i - v 0 i = (∫ s in (0 : ℝ)..t, f s i) + w t i at hi
    simp only [Pi.add_apply]
    rw [← heval]
    linarith
  have hvb : ∀ t ∈ Icc 0 H, vb t = v 0 + ∫ s in (0 : ℝ)..t, fb s := by
    have hz : v 0 = 0 := funext hv0
    intro t ht
    rw [hz, zero_add]
    exact fadingBank_integral hH F K hK hchimul t ht
  have hxb := native_activity_bound G hH hzx hx0 hnoiseX
  have htb := native_trace_enclosure G () hX hlam hr0 (fun t ht i ↦ (hxb t ht i).2)
  have hvbBound := reference_bound hH hlam.le hchi heta hF hmax F hFstart K hK hKmax
  have he := value_integral_error hH hzv hL hD v vb w f fb hvc hvbc hf hfb hv hvb
    (fun t ht ↦ (pi_norm_le_iff_of_nonneg hzv).mpr (fun i ↦ by
      simpa only [w, Real.norm_eq_abs] using hnoiseV t ht i)) (by
      intro t ht
      apply (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg hL (norm_nonneg _)) hD)).mpr
      intro i
      have htrace (j : Fin N) : rb t j ∈ Icc 0 Fmax ∧
          mindTrace (G.state t) j () ∈ Icc 0 P ∧
          mindTrace (G.state t) j () - rb t j ∈ Icc 0 X := by
        simpa only [rb, F, lam, P, mul_comm] using htb t ht j
      have hg (j : Fin N) : |nativeGamma G a t j| ≤ A * P ∧
          |nativeGamma G a t j - gb t j| ≤ A * X := by
        exact DirectValueBounds.gamma_error (lam := lam) (a := A) (X := X) (P := P)
          hlam.le (le_add_of_nonneg_right (inv_pos.mpr htau).le)
          (le_add_of_nonneg_left hF) (hxb t ht j) (htrace j).2.1 (htrace j).2.2
      have hgb (j : Fin N) : |gb t j| ≤ A * Fmax := by
        dsimp only [gb]
        rw [abs_mul, abs_neg, abs_of_nonneg hA, abs_of_nonneg (htrace j).1.1]
        exact mul_le_mul_of_nonneg_left (htrace j).1.2 hA
      have hdr : |mindTrace (G.state t) i () - rb t i| ≤ X := by
        rw [abs_of_nonneg (htrace i).2.2.1]
        exact (htrace i).2.2.2
      have hwriter := DirectValueBounds.writer_error_bound eta (K t)
        (fun j ↦ mindTrace (G.state t) j ()) (rb t) (nativeGamma G a t) (gb t) (v t) (vb t) i
        heta hP hF hX hA
        (by rw [abs_of_nonneg (G.physical t |>.2 i ())]; exact (htrace i).2.1.2)
        hdr (hKmax t ht) (fun j ↦ (hg j).1) hgb (fun j ↦ (hg j).2) (hvbBound t ht)
      change |assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
        (.inr (.inr (.inl (i, b, a)))) - fb t i| ≤ L * ‖v t - vb t‖ + D
      rw [native_value_writer G b a hp hd hr t i, hKactual t ht]
      simpa only [Fintype.card_fin] using hwriter)
  intro t ht i
  have hei := (norm_le_pi_norm (v t - vb t) i).trans (he t ht)
  have htime : Real.exp (L * t) ≤ Real.exp (L * H) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL)
  have hbound := hei.trans (mul_le_mul_of_nonneg_left htime (add_nonneg hzv (mul_nonneg hD hH)))
  simpa only [v, nativeValues, vb, fadingBank, fadingExtension_on hH lam chi K hK ht,
    Real.norm_eq_abs, Pi.sub_apply, valueError, valueDefect, valueLinear,
    L, D, A, P, V, mul_assoc, mul_left_comm, mul_comm] using hbound

end
end MindFormal.A695LearningValue.Direct
