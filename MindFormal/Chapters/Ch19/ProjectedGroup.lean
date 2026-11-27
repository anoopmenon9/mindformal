import MindFormal.Run.AdmittedGroup
import MindFormal.Run.AdmittedProjected
import MindFormal.Tools.ConstantRowTail
import MindFormal.Tools.SequentialEvents
import MindFormal.Chapters.Ch19.ProbeResidence
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ProjectedGroup
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
open ProjectedHistory ProjectedProbe
variable {Ω A J : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A] [Fintype J]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

/-- The existing single-mind representation of the actual group member. -/
abbrev memberRun (E : AdmittedGroup Ω A N n T Λ J) (ω : Ω) (a : A) :=
  (E.member a).data.toPhysicalBrownianData.globalData ω

def loading (E : AdmittedGroup Ω A N n T Λ J) (a : A) (i : Fin (N a))
    (b : Fin (N a) → ℝ) (j : J) : ℝ :=
  ∑ k, b k * (E.constant a).matrix (.inl (i,k)) j

def bill (E : AdmittedGroup Ω A N n T Λ J) (ω : Ω) (a : A)
    {D : Type*} [Fintype D] (b : D → Fin (N a) → ℝ)
    (allowance : Fin (N a) → ℝ) (t : ℝ) (i : Fin (N a)) : ℝ :=
  doseRetention (loss (memberRun E ω a) i) t * ‖vector (memberRun E ω a) i b 0‖ +
    forcingBill (loss (memberRun E ω a) i) (vectorForcing (memberRun E ω a) i b) t +
    2 * allowance i

/-- The coordinates in the single-mind representation are exactly those
of the constructed finite member response, simultaneously for every horizon. -/
theorem member_finite_rows (E : AdmittedGroup Ω A N n T Λ J) :
    ∀ᵐ ω ∂E.ground.μ, ∀ a (H : ℝ≥0) i b (t : HorizonTime (H:ℝ)),
      let D := (E.data.globalData ω).toFinite H
      finiteRow (D.single D.history a) (fun c ↦ D.history (a,c)) i b t =
        row (memberRun E ω a) i b t := by
  filter_upwards [admittedGroup_member_identification E] with ω hid a H i b t
  let D := (E.data.globalData ω).toFinite H
  let G := memberRun E ω a
  have hp : G.state t = (D.path a t).val := by
    change (G.path (t:ℝ).toNNReal).val = _
    rw [physicalGlobal_path_eq G H (t:ℝ).toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr t.property.2),← (hid a H).2]
    congr 2
    exact Subtype.ext (Real.coe_toNNReal t t.property.1)
  dsimp only
  unfold finiteRow
  rw [show ((D.single D.history a).response (fun c ↦ D.history (a,c))).IccExtend
    (D.single D.history a).horizon_nonneg (t:ℝ) =
    (D.single D.history a).response (fun c ↦ D.history (a,c)) t from Set.IccExtend_val _ _ t]
  change (∑ j, b j * (D.path a t).val (.inl (i,j))) = ∑ j, b j * G.state t (.inl (i,j))
  rw [hp]

/-- All projected member innovations are their projected constant loading
of the shared sources. Projection occurs before the quadratic price. -/
theorem noise_sources (E : AdmittedGroup Ω A N n T Λ J) :
    ∀ᵐ ω ∂E.ground.μ, ∀ a i b t,
      noise (memberRun E ω a) i b t =
        ∑ j, loading E a i b j * E.ground.brownian j t.toNNReal ω := by
  filter_upwards [ae_all_iff.mpr fun a ↦ physicalBrownian_global_identification
    (E.member a).data.toPhysicalBrownianData] with ω hs a i b t
  unfold noise
  simp_rw [(hs a).1]
  change (∑ k, b k * ∑ j, (E.constant a).matrix (.inl (i,k)) j *
    E.ground.brownian j t.toNNReal ω) = _
  simp only [loading, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- One joint certificate for all members and rows, with arbitrary member
projections and no independence assumption. A common enclosure is charged
once; a zero projected loading pays zero even when its original rows do not. -/
theorem joint_event (E : AdmittedGroup Ω A N n T Λ J)
    (D : A → Type*) [∀ a, Fintype (D a)] (b : ∀ a, D a → Fin (N a) → ℝ)
    (H : ℝ≥0) (allowance σ : ∀ a, Fin (N a) → D a → ℝ)
    (ha : ∀ a i d, 0 < allowance a i d)
    (hrow : ∀ a i d, ∑ j, (loading E a i (b a d) j) ^ 2 ≤ (σ a i d) ^ 2)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
    (he : 1 - ε ≤ E.ground.μ.real enclosure)
    {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂E.ground.μ, Q ω) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ p : (a : A) × (Fin (N a) × D a),
        ItoFiltration.projectedNoisePrice (allowance p.1 p.2.1 p.2.2)
          (σ p.1 p.2.1 p.2.2) H) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, Q ω ∧
        (∀ a K,
          (fun c ↦ ((E.data.globalData ω).toFinite K).history (a,c)) =
            ((memberRun E ω a).toFinite K).coupledHistory ∧
          ((E.data.globalData ω).toFinite K).path a =
            ((memberRun E ω a).toFinite K).coupledPath) ∧
        ∀ a i t, t ∈ Icc 0 (H : ℝ) →
          ‖vectorNoise (memberRun E ω a) i (b a) t‖ ≤
            Real.sqrt (∑ d, allowance a i d ^ 2) ∧
          ‖vector (memberRun E ω a) i (b a) t‖ ≤
            bill E ω a (b a) (fun i ↦ Real.sqrt (∑ d, allowance a i d ^ 2)) t i := by
  classical
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  let bad (p : (a : A) × (Fin (N a) × D a)) : Set Ω :=
    {ω | ∃ t ≤ H, allowance p.1 p.2.1 p.2.2 ≤
      |∑ j, loading E p.1 p.2.1 (b p.1 p.2.2) j * E.ground.brownian j t ω|}
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    ⟨E.ground.isBrownian,E.ground.adapted,E.ground.joint_independent,E.ground.future_independent⟩
  obtain ⟨good,hgm,hge,hg,hprice⟩ := finite_certificate_event E.ground.μ enclosure hm he
    bad (fun p ↦ ItoFiltration.projectedNoisePrice (allowance p.1 p.2.1 p.2.2)
      (σ p.1 p.2.1 p.2.2) H)
    (fun p ↦ ItoFiltration.constant_projected_tail hB _ H
      (ha p.1 p.2.1 p.2.2) (hrow p.1 p.2.1 p.2.2))
    (hQ.and ((admittedGroup_member_identification E).and (noise_sources E)))
  refine ⟨good,hgm,hge,hprice,?_⟩
  intro ω hω
  have hn (a : A) (i : Fin (N a)) (t : ℝ) (ht : t ∈ Icc 0 (H:ℝ)) :
      ‖vectorNoise (memberRun E ω a) i (b a) t‖ ≤ Real.sqrt (∑ d, allowance a i d ^ 2) := by
    apply euclidean_norm_le_allowances
    intro d
    change |noise (memberRun E ω a) i (b a d) t| ≤ _
    rw [(hg ω hω).1.2.2]
    exact le_of_lt (lt_of_not_ge (fun hh ↦ (hg ω hω).2 ⟨a,i,d⟩
      ⟨t.toNNReal,Real.toNNReal_le_iff_le_coe.mpr ht.2,hh⟩))
  refine ⟨(hg ω hω).1.1,(hg ω hω).1.2.1,?_⟩
  intro a i t ht
  exact ⟨hn a i t ht,vector_bill_admitted (E.member a) ω i (b a) ht.1
    (fun s hs ↦ hn a i s ⟨hs.1,hs.2.trans ht.2⟩)⟩

/-- Same-loading protocols on the same ground have identical member driver
increments automatically, even when their encountered group worlds differ. -/
theorem matched_protocols (E E' : AdmittedGroup Ω A N n T Λ J)
    (hg : E'.ground = E.ground)
    (hl : ∀ a, (E'.constant a).matrix = (E.constant a).matrix) :
    ∀ᵐ ω ∂E.ground.μ, ∀ a s t c,
      (memberRun E ω a).driver t c - (memberRun E ω a).driver s c =
        (memberRun E' ω a).driver t c - (memberRun E' ω a).driver s c := by
  have hs' : ∀ᵐ ω ∂E.ground.μ, ∀ a t c,
      (memberRun E' ω a).driver t c =
        ∑ j, (E'.constant a).matrix c j * E'.ground.brownian j t ω := by
    rw [← hg]
    filter_upwards [ae_all_iff.mpr fun a ↦ physicalBrownian_global_identification
      (E'.member a).data.toPhysicalBrownianData] with ω h a t c
    exact congrFun ((h a).1 t) c
  filter_upwards [ae_all_iff.mpr fun a ↦ physicalBrownian_global_identification
    (E.member a).data.toPhysicalBrownianData,hs'] with ω h h' a s t c
  rw [(h a).1,(h a).1,h' a,h' a]
  change (∑ j, (E.constant a).matrix c j * E.ground.brownian j t ω) -
    (∑ j, (E.constant a).matrix c j * E.ground.brownian j s ω) =
    (∑ j, (E'.constant a).matrix c j * E'.ground.brownian j t ω) -
    (∑ j, (E'.constant a).matrix c j * E'.ground.brownian j s ω)
  rw [hl a,hg]

/-- Exactly zero transverse forcing and projected loading give exact
retention, with each member's own, moving gain and receiver activity. -/
theorem zero_transverse_retention (E : AdmittedGroup Ω A N n T Λ J)
    (D : A → Type*) [∀ a, Finite (D a)] (b : ∀ a, D a → Fin (N a) → ℝ)
    (hl : ∀ a i d j, loading E a i (b a d) j = 0) :
    ∀ᵐ ω ∂E.ground.μ, ∀ a i t, 0 ≤ t →
      (∀ s ∈ Icc 0 t, vectorForcing (memberRun E ω a) i (b a) s = 0) →
      vector (memberRun E ω a) i (b a) t =
        doseRetention (loss (memberRun E ω a) i) t • vector (memberRun E ω a) i (b a) 0 := by
  let (a : A) : Fintype (D a) := Fintype.ofFinite (D a)
  filter_upwards [noise_sources E] with ω hn a i t ht hf
  have hz (s : ℝ) : vectorNoise (memberRun E ω a) i (b a) s = 0 := by
    ext d
    change noise (memberRun E ω a) i (b a d) s = 0
    rw [hn]
    simp [hl]
  rw [vector_history _ i (b a) ht, hz]
  have hF : (∫ s in (0:ℝ)..t, doseKernel (loss (memberRun E ω a) i) t s •
      vectorForcing (memberRun E ω a) i (b a) s) = 0 := by
    calc _ = ∫ _s in (0:ℝ)..t, (0 : EuclideanSpace ℝ (D a)) := by
           apply intervalIntegral.integral_congr
           intro s hs
           rw [uIcc_of_le ht] at hs
           dsimp only
           rw [hf s hs,smul_zero]
         _ = 0 := intervalIntegral.integral_zero
  simp only [hF,hz,smul_zero,intervalIntegral.integral_zero,sub_zero,add_zero]

/-- The two-protocol factor is an identity between retained vectors,
including zero entering contrast; it uses no division by that contrast. -/
theorem two_protocol_factor {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u₀ u₁ entering : V) (d₀ d₁ : ℝ)
    (h₀ : u₀ = Real.exp (-d₀) • entering) (h₁ : u₁ = Real.exp (-d₁) • entering) :
    u₁ = Real.exp (-(d₁-d₀)) • u₀ := by
  rw [h₀,h₁,smul_smul,← Real.exp_add]
  congr 2
  ring

/-- The exact protocol factor on the two constructed groups, simultaneously
for all members, with common entering projections and zero transverse input.
Both gains and activities remain native and may differ between protocols. -/
theorem zero_transverse_two_protocols (E E' : AdmittedGroup Ω A N n T Λ J)
    (hg : E'.ground = E.ground) (D : A → Type*) [∀ a, Finite (D a)]
    (b : ∀ a, D a → Fin (N a) → ℝ)
    (hl : ∀ a i d j, loading E a i (b a d) j = 0)
    (hl' : ∀ a i d j, loading E' a i (b a d) j = 0) :
    ∀ᵐ ω ∂E.ground.μ, ∀ a i t, 0 ≤ t →
      (∀ s ∈ Icc 0 t, vectorForcing (memberRun E ω a) i (b a) s = 0) →
      (∀ s ∈ Icc 0 t, vectorForcing (memberRun E' ω a) i (b a) s = 0) →
      vector (memberRun E' ω a) i (b a) 0 = vector (memberRun E ω a) i (b a) 0 →
      vector (memberRun E' ω a) i (b a) t =
        Real.exp (-((∫ s in (0:ℝ)..t, loss (memberRun E' ω a) i s) -
          ∫ s in (0:ℝ)..t, loss (memberRun E ω a) i s)) •
            vector (memberRun E ω a) i (b a) t := by
  have h' := zero_transverse_retention E' D b hl'
  rw [hg] at h'
  filter_upwards [zero_transverse_retention E D b hl,h'] with ω h₀ h₁ a i t ht hf hf' hi
  have hret := h₁ a i t ht hf'
  rw [hi] at hret
  exact two_protocol_factor _ _ _ _ _ (h₀ a i t ht hf) hret

end
end MindFormal.ProjectedGroup
