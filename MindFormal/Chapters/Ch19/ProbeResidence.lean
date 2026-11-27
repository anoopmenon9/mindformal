import MindFormal.Chapters.Ch19.ProbeCertificate
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ProjectedProbe
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
open ProjectedHistory
variable {Ω D J : Type*} [MeasurableSpace Ω] [Fintype D] [Fintype J]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Common occupied time bounds the computed stored bill. The gain floor and
loss dose are supplied by admission and PV20.1.5, not assumed along the run. -/
theorem storedBill_residence (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (b : D → Fin N → ℝ) (allowance α K rem : Fin N → ℝ)
    {a γ o : ℝ} (ha : 0 ≤ a) (ho : 0 ≤ o) (hα : ∀ j, 0 < α j)
    (hγ : ∀ j, γ ≤ E.mind.β * E.mind.gain 0 * α j)
    (hres : ∀ j, o ≤ awarenessResidence (fun s ↦ (E.supportHistory ω).x s j) (α j) a)
    (hK : ∀ j, ‖vector (E.supportHistory ω) j b 0‖ ≤ K j)
    (hrem : ∀ j, forcingBill (loss (E.supportHistory ω) j)
      (vectorForcing (E.supportHistory ω) j b) a + 2 * allowance j ≤ rem j) :
    ∀ j, storedBill E ω b allowance a j ≤ Real.exp (-γ*o)*K j+rem j := by
  intro j
  have hc : 0 ≤ E.mind.β * E.mind.gain 0 * α j :=
    mul_nonneg (mul_nonneg E.admission.binding_positive.le
      (E.admission.gain_positive 0 le_rfl).le) (hα j).le
  have hd := residence_dose_own E ω j ha (hα j)
  have hdo : γ*o ≤ ∫ s in (0:ℝ)..a, loss (E.supportHistory ω) j s :=
    (mul_le_mul_of_nonneg_right (hγ j) ho).trans
      ((mul_le_mul_of_nonneg_left (hres j) hc).trans hd)
  have hret : doseRetention (loss (E.supportHistory ω) j) a ≤ Real.exp (-γ*o) := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_mul] using neg_le_neg hdo
  have hb := mul_le_mul hret (hK j) (norm_nonneg _) (Real.exp_pos _).le
  dsimp only [storedBill]
  linarith [hrem j]

omit [MeasurableSpace Ω] [Fintype D] [Fintype J] [Fintype T] [Fintype Λ] in
/-- PV20.1.10's strict logarithmic test, including zero stored signal and a
negative logarithm. The positive gap already includes initial mismatch and other bills. -/
theorem residence_margin {γ o F stored gap : ℝ} (hγ : 0 < γ) (ho : 0 ≤ o)
    (hF : 0 < F) (hgap : 0 < gap)
    (htest : stored = 0 ∨
      (0 < stored ∧ Real.log (F * stored / gap) / γ < o) ∨
      (0 < stored ∧ Real.log (F * stored / gap) < 0)) :
    F*(Real.exp (-γ*o)*stored) < gap := by
  rcases htest with hz | ⟨hp,ht⟩ | ⟨hp,hl⟩
  · simp only [hz,mul_zero]
    exact hgap
  · by_contra hn
    have hh := retention_survival hγ (mul_pos hF hp) hgap (le_of_not_gt hn)
      (show F*(Real.exp (-γ*o)*stored) ≤ Real.exp (-γ*o)*(F*stored)+0 by ring_nf; exact le_rfl)
    simp only [sub_zero] at hh
    linarith
  · have hh : Real.log (F * stored / gap) / γ < o :=
      (div_neg_of_neg_of_pos hl hγ).trans_le ho
    by_contra hn
    have h := retention_survival hγ (mul_pos hF hp) hgap (le_of_not_gt hn)
      (show F*(Real.exp (-γ*o)*stored) ≤ Real.exp (-γ*o)*(F*stored)+0 by ring_nf; exact le_rfl)
    simp only [sub_zero] at h
    linarith

/-- PV20.1.10 on an actual learning run and two actual probe runs. Initial
projected sizes, forcing/noise remainders, and occupied time are the entry's
holds. The stored matrix bound is derived from PV20.1.3 and PV20.1.5. A common
upper bound on the computed receiver feedback is allowed in the response factor. -/
theorem probe_residence_exclusion (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (G G' : PhysicalGlobalData N n T Λ) (hd : G'.data = G.data)
    (hdata : G.data = (E.supportHistory ω).data)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (b : OrthonormalBasis D ℝ Sᗮ)
    (R : Finset (Fin N)) (allowance other α K rem : Fin N → ℝ)
    {a H Z d₀ γ o L : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) (hd₀ : 0 ≤ d₀)
    (hγ : 0 < γ) (ho : 0 ≤ o) (hα : ∀ j, 0 < α j)
    (hγcap : ∀ j, γ ≤ E.mind.β * E.mind.gain 0 * α j)
    (hres : ∀ j, o ≤ awarenessResidence (fun s ↦ (E.supportHistory ω).x s j) (α j) a)
    (hK : ∀ j, ‖vector (E.supportHistory ω) j (fun d ↦ (b d).val) 0‖ ≤ K j)
    (hrem : ∀ j, forcingBill (loss (E.supportHistory ω) j)
      (vectorForcing (E.supportHistory ω) j (fun d ↦ (b d).val)) a + 2 * allowance j ≤ rem j)
    (hb : ∀ j s, s ∈ Icc 0 a →
      ‖vectorNoise (E.supportHistory ω) j (fun d ↦ (b d).val) s‖ ≤ allowance j)
    (z : HorizonTime H → EuclideanSpace ℝ (Fin N))
    (hz : ∀ s, z s ∈ Sᗮ) (hZ : ∀ s, ‖z s‖ ≤ Z)
    (inputs : Set ℝ) (Lψ : ℝ≥0) (hψ : LipschitzOnWith Lψ E.mind.transform.ψ inputs)
    (hI : ∀ s : HorizonTime H, ∀ j, raw G (a+s) j ∈ inputs ∧ raw G' (a+s) j ∈ inputs)
    (hbill : ∀ s : HorizonTime H, ∀ j,
      |raw G (a+s) j-raw G' (a+s) j-
        inner ℝ (WithLp.toLp 2 ((E.supportHistory ω).W a j)) (z s)-
        ∑ k : R, (E.supportHistory ω).W a j k*(G.x (a+s) k-G'.x (a+s) k)| ≤ other j)
    (hdriver : ∀ s : HorizonTime H, ∀ i : R,
      G.driver (a+s).toNNReal (.inr (.inl i))-G.driver a.toNNReal (.inr (.inl i)) =
        G'.driver (a+s).toNNReal (.inr (.inl i))-G'.driver a.toNNReal (.inr (.inl i)))
    (hstart : ‖fun i : R ↦ G.x a i-G'.x a i‖ ≤ d₀)
    (hfeedback : feedback Lψ E.mind.activity.σ R ((E.supportHistory ω).W a) ≤ L) :
    ∀ s : HorizonTime H,
      let stored := (Lψ/E.mind.activity.σ)*(Z*∑ j, K j)
      let otherBill := offset Lψ E.mind.activity.σ Z rem other
      let F := probeFactor E.mind.activity.ν L s
      let startBill := d₀*Real.exp (E.mind.activity.ν*(L-1)*s)
      ‖fun i : R ↦ G.x (a+s) i-G'.x (a+s) i‖ ≤
        startBill+F*(Real.exp (-γ*o)*stored+otherBill) ∧
      ∀ μ, let gap := 2*μ-startBill-F*otherBill
        0 < (s:ℝ) → 0 < gap →
        (stored = 0 ∨ (0 < stored ∧ Real.log (F * stored / gap) / γ < o) ∨
          (0 < stored ∧ Real.log (F * stored / gap) < 0)) →
        ∀ i : R, ∀ bar, ¬ (bar+μ ≤ G.x (a+s) i ∧ G'.x (a+s) i ≤ bar-μ) := by
  have hstored := projected_stored_bound E ω S b allowance ha hb
  have hresbound := storedBill_residence E ω (fun d ↦ (b d).val) allowance α K rem
    ha ho hα hγcap hres hK hrem
  have hψG : LipschitzOnWith Lψ G.data.transform.ψ inputs := by rw [hdata]; exact hψ
  have hfc : feedback Lψ G.data.activity.σ R ((E.supportHistory ω).W a) ≤ L := by
    rw [hdata]
    exact hfeedback
  have hp := probe_comparison_ceiling G G' hd S R ((E.supportHistory ω).W a)
    (fun j ↦ Real.exp (-γ*o)*K j+rem j) other ha hH hd₀ z hz hZ
    (fun j ↦ (hstored j).trans (hresbound j)) inputs Lψ hψG hI hbill hdriver hstart hfc
  rw [hdata] at hp
  have hoffset : offset Lψ E.mind.activity.σ Z
      (fun j ↦ Real.exp (-γ*o)*K j+rem j) other =
      Real.exp (-γ*o)*((Lψ/E.mind.activity.σ)*(Z*∑ j, K j)) +
        offset Lψ E.mind.activity.σ Z rem other := by
    simp only [offset,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  intro s
  dsimp only
  have hp' := hp s
  change ‖fun i : R ↦ G.x (a+s) i-G'.x (a+s) i‖ ≤
    d₀*Real.exp (E.mind.activity.ν*(L-1)*s)+
      offset Lψ E.mind.activity.σ Z (fun j ↦ Real.exp (-γ*o)*K j+rem j) other *
        probeFactor E.mind.activity.ν L s at hp'
  rw [hoffset,mul_comm (_+_)] at hp'
  refine ⟨hp',fun μ hs hgap htest i bar ↦ ?_⟩
  have hf := residence_margin hγ ho (probeFactor_pos E.mind.activity.ν_pos hs) hgap htest
  apply selective_exclusion (le_trans ?_ hp')
  · linarith
  · simpa only [Real.norm_eq_abs] using
      norm_le_pi_norm (fun i : R ↦ G.x (a+s) i-G'.x (a+s) i) i

end
end MindFormal.ProjectedProbe
