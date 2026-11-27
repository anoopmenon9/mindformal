import MindFormal.Chapters.Ch19.ProbeComparison
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ProjectedProbe
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {Ω D J : Type*} [MeasurableSpace Ω] [Fintype D] [Fintype J]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
open ProjectedHistory

/-- The stored-row ceiling is computed from the learning run's PV20.1.3 bill. -/
def storedBill (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (b : D → Fin N → ℝ) (allowance : Fin N → ℝ) (a : ℝ) (j : Fin N) : ℝ :=
  doseRetention (loss (E.supportHistory ω) j) a * ‖vector (E.supportHistory ω) j b 0‖ +
    forcingBill (loss (E.supportHistory ω) j) (vectorForcing (E.supportHistory ω) j b) a +
    2*allowance j

/-- The learned stored matrix is bounded by its computed bill in every
orthogonal complement, with zero-dimensional complements included. -/
theorem projected_stored_bound (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (b : OrthonormalBasis D ℝ Sᗮ)
    (allowance : Fin N → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ j s, s ∈ Icc 0 a →
      ‖vectorNoise (E.supportHistory ω) j (fun d ↦ (b d).val) s‖ ≤ allowance j) :
    ∀ j, ‖Sᗮ.orthogonalProjectionOnto (WithLp.toLp 2 ((E.supportHistory ω).W a j))‖ ≤
      storedBill E ω (fun d ↦ (b d).val) allowance a j := by
  intro j
  rw [← orthogonal_projection_coordinates S b]
  exact vector_bill_own E ω j (fun d ↦ (b d).val) ha (hb j)

/-- PV20.1.8–9 composed with PV20.1.3 on the actual learning run. The
probe's stored matrix is that run's W(a), and K is its computed bill, never an input. -/
theorem probe_from_learning (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (G G' : PhysicalGlobalData N n T Λ) (hd : G'.data = G.data)
    (hdata : G.data = (E.supportHistory ω).data)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (b : OrthonormalBasis D ℝ Sᗮ)
    (R : Finset (Fin N)) (allowance other : Fin N → ℝ)
    {a H Z d₀ : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H) (hd₀ : 0 ≤ d₀)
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
    (hstart : ‖fun i : R ↦ G.x a i-G'.x a i‖ ≤ d₀) :
    ∀ s : HorizonTime H,
      let L := feedback Lψ E.mind.activity.σ R ((E.supportHistory ω).W a)
      let Δ := offset Lψ E.mind.activity.σ Z
        (storedBill E ω (fun d ↦ (b d).val) allowance a) other
      let bound := d₀*Real.exp (E.mind.activity.ν*(L-1)*s)+Δ*probeFactor E.mind.activity.ν L s
      ‖fun i : R ↦ G.x (a+s) i-G'.x (a+s) i‖ ≤ bound ∧
      ∀ i : R, ∀ α μ, bound < 2*μ → ¬ (α+μ ≤ G.x (a+s) i ∧ G'.x (a+s) i ≤ α-μ) := by
  have hψG : LipschitzOnWith Lψ G.data.transform.ψ inputs := by
    rw [hdata]
    exact hψ
  have hh := probe_comparison G G' hd S R ((E.supportHistory ω).W a)
    (storedBill E ω (fun d ↦ (b d).val) allowance a) other ha hH hd₀ z hz hZ
    (projected_stored_bound E ω S b allowance ha hb) inputs Lψ hψG hI hbill hdriver hstart
  rw [hdata] at hh
  intro s
  dsimp only
  refine ⟨hh s,fun i α μ hmargin ↦ ?_⟩
  apply selective_exclusion _ hmargin
  apply le_trans ?_ (hh s)
  simpa only [Real.norm_eq_abs] using
    norm_le_pi_norm (fun i : R ↦ G.x (a+s) i-G'.x (a+s) i) i

omit [Fintype D] in
/-- Receiver-only deterministic own loadings discharge the probe innovation
hold almost surely, on every window at once. No other coordinate is constrained. -/
theorem matched_receivers_own (E E' : StateExperiment Ω N n T Λ J)
    (hg : E'.ground = E.ground) (hH : E'.horizon = E.horizon) (R : Finset (Fin N))
    (f : R → J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (E.horizon : ℝ))))
    (h0 : ∀ (i : R) j, ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E.ownLoading ω s (.inr (.inl i)) j = f i j (s : ℝ))
    (h1 : ∀ (i : R) j, ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E'.ownLoading ω s (.inr (.inl i)) j = f i j (s : ℝ)) :
    ∀ᵐ ω ∂E.ground.μ, ∀ a t : ℝ≥0, ∀ i : R,
      (E.supportHistory ω).driver t (.inr (.inl i))-
        (E.supportHistory ω).driver a (.inr (.inl i)) =
      (E'.supportHistory ω).driver t (.inr (.inl i))-
        (E'.supportHistory ω).driver a (.inr (.inl i)) := by
  have hgood : ∀ᵐ ω ∂E.ground.μ, E'.own.data.toPhysicalNoiseData.Good ω := by
    rw [← hg]
    exact physicalBrownian_good_ae _
  filter_upwards [ae_all_iff.mpr (fun i : R ↦
    E.ownPath_matched_coordinate E' hg hH (.inr (.inl i)) (f i) (h0 i) (h1 i)),
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,hgood] with ω he hG hG' a t i
  rw [E.own_driver_eq hG, E.own_driver_eq hG, E'.own_driver_eq hG', E'.own_driver_eq hG',
    he i t,he i a]

end
end MindFormal.ProjectedProbe
