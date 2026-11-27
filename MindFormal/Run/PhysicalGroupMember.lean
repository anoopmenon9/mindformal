import MindFormal.Run.PhysicalGroupNoise
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

/-- A progressive finite-vector process is jointly measurable on all
nonnegative times. The proof takes the limit of its integer-time clamps. -/
theorem progressive_vector_joint {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
    (F : Filtration ℝ≥0 mΩ) (u : ℝ≥0 → Ω → Fin N → ℝ) (hu : IsProgressive F u) :
    Measurable (fun p : ℝ≥0 × Ω ↦ u p.1 p.2) := by
  have hm (k : ℕ) : Measurable (fun p : ℝ≥0 × Ω ↦ u (min p.1 k) p.2) := by
    have hk := (hu k).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (F.le k))) le_rfl
    have he : Measurable (fun p : ℝ≥0 × Ω ↦
        (⟨min p.1 k, show min p.1 (k : ℝ≥0) ≤ k from min_le_right _ _⟩ :
          Iic (k : ℝ≥0))) :=
      (measurable_fst.min measurable_const).subtype_mk
    exact hk.comp (he.prodMk measurable_snd)
  have hl : Measurable (fun p : ℝ≥0 × Ω ↦
      limUnder atTop (fun k : ℕ ↦ u (min p.1 k) p.2)) :=
    (StronglyMeasurable.limUnder (fun k ↦ (hm k).stronglyMeasurable)).measurable
  convert hl using 1
  funext p
  symm
  apply Tendsto.limUnder_eq
  obtain ⟨k, hk⟩ := exists_nat_ge p.1
  apply tendsto_atTop_of_eventually_const (i₀ := k)
  intro m hm
  rw [min_eq_left (hk.trans (Nat.cast_le.mpr hm))]

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {𝒩 : (a : A) → NoiseCase Ω (CoordinateIndex (Fin (N a)) (n a) (T a) (Λ a)) J}

/-- A member meets the group's actual adapted input process. Supplying
this process as a single-mind world ignores the counterfactual own-record
argument; it does not feed future group acts into a read. -/
def PhysicalGroupNoiseData.memberWorld (S : PhysicalGroupNoiseData Ω A N n T Λ J 𝒩)
    (a : A) : ℝ → FiniteActionHistory (Fin (N a)) → Ω → Fin (N a) → ℝ :=
  fun t _ z ↦ (S.globalData z).input t.toNNReal a

/-- The actual encountered process satisfies the original single-mind
constructor's full causal-world hypothesis, including its single-event
history/horizon bound. Progressiveness and bounds are proved from the group. -/
theorem physicalGroup_memberWorld_causal (S : PhysicalGroupNoiseData Ω A N n T Λ J 𝒩)
    (a : A) : CausalWorldHyp S.μ S.filtration (S.memberWorld a) := by
  have hp := (physicalGroup_adapted_stopping S).2.2.2.2.2 a
  have hj := progressive_vector_joint S.filtration (fun t z ↦ (S.globalData z).input t a) hp
  refine ⟨?_, ?_, ?_⟩
  · change Measurable (fun p :
        (ℝ≥0 × {h : FiniteActionHistory (Fin (N a)) // ChronologicalHistory h}) × Ω ↦
        (S.globalData p.2).input (p.1.1 : ℝ).toNNReal a)
    simp only [Real.toNNReal_coe]
    exact hj.comp (measurable_fst.fst.prodMk measurable_snd)
  · intro H
    have hH := hp H
    let G := S.globalData
    let : MeasurableSpace Ω := S.filtration H
    change Measurable (fun p :
        (Iic H × {h : FiniteActionHistory (Fin (N a)) // ChronologicalHistory h}) × Ω ↦
        (G p.2).input ((p.1.1 : ℝ≥0) : ℝ).toNNReal a)
    simp only [Real.toNNReal_coe]
    exact hH.comp (measurable_fst.fst.prodMk measurable_snd)
  · apply Eventually.of_forall
    intro z h hh H hH
    obtain ⟨U, hU, hb⟩ := (physicalGroupGlobal_input_physical (S.globalData z) a).2 ⟨H, hH⟩
    refine ⟨U, hU, fun t ht ↦ ?_⟩
    exact hb t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2)

/-- The original single-mind physical-noise data for a member on the same
sources, with the input it actually encounters. All fields are computed;
no single-mind run or cross-run equality is supplied. -/
def PhysicalGroupNoiseData.memberData (S : PhysicalGroupNoiseData Ω A N n T Λ J 𝒩)
    (a : A) : PhysicalNoiseData Ω (N a) (n a) (T a) (Λ a) J (𝒩 a) where
  μ := S.μ
  filtration := S.filtration
  complete := S.complete
  data := S.data a
  regular := S.regular a
  rate_nonneg := S.rate_nonneg a
  start := fun z ↦ S.start z a
  start_measurable := S.start_measurable a
  noise := S.noise a
  trace_zero := S.trace_zero a
  world := S.memberWorld a
  causal := physicalGroup_memberWorld_causal S a
  nonnegative := fun z _ _ _ _ ↦ (physicalGroupGlobal_input_physical (S.globalData z) a).1 _
  pause := S.pause a
  pause_pos := S.pause_pos a
  reads := S.reads a

/-- Each constructed group member is the original single-mind run on its
own supplied noise. On one common event all finite member paths and both
complete timed histories agree, for every horizon. Worlds are identified
along the actual path; shared endogenous histories are a conclusion. -/
theorem physicalGroup_member_identification (S : PhysicalGroupNoiseData Ω A N n T Λ J 𝒩) :
    ∀ᵐ z ∂S.μ, ∀ a H,
      (fun c ↦ ((S.globalData z).toFinite H).history (a, c)) =
        (((S.memberData a).globalData z).toFinite H).coupledHistory ∧
      ((S.globalData z).toFinite H).path a =
        (((S.memberData a).globalData z).toFinite H).coupledPath := by
  filter_upwards [physicalGroup_source_identification S,
    ae_all_iff.mpr fun a ↦ physicalBrownian_global_identification (S.memberData a)]
    with z hz hm a H
  let D := (S.globalData z).toFinite H
  let R := ((S.memberData a).globalData z).toFinite H
  let h : ClockHistories (N a) := fun c ↦ D.history (a, c)
  have hx := physical_group_solution D a
  apply physical_coupled_unique R (D.path a) h
  refine ⟨?_, hx.2⟩
  have hi : EqOn ((D.single D.history a).world.input (h false).val)
      (R.world.input (h false).val) (Ico 0 (H : ℝ)) := by
    intro t ht
    rw [physical_group_input]
    change (S.globalData z).read (max t 0) _ a = _
    simp only [PhysicalWorld.input, R, PhysicalGlobalData.toFinite, max_eq_left ht.1]
    rw [(hm a).2.1]
    change (S.globalData z).read t _ a = (S.globalData z).input t.toNNReal a
    have he := physicalGroupGlobal_input_eq (S.globalData z) H t.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr ht.2.le) a
    simpa only [Real.coe_toNNReal t ht.1] using he.symm
  have hd : (D.member a).driver = R.driver := by
    ext t : 1
    exact (hz.1 a ⟨t, t.property.1⟩).trans ((hm a).1 ⟨t, t.property.1⟩).symm
  have he := physicalSolution_data_before_transfer H.property (S.data a)
    ((D.single D.history a).world.input (h false).val)
    (historyPulse (S.pause a true) (h true).val)
    (R.world.input (h false).val) (historyPulse (S.pause a true) (h true).val)
    hi (fun _ _ ↦ rfl) (S.start z a).val (D.member a).driver
    (physicalPathValue (D.path a)) hx.1
  rw [hd] at he
  exact he

/-- The global physical paths also agree simultaneously for every time,
so any single-mind theorem on these source-driven paths applies to the group. -/
theorem physicalGroup_member_path (S : PhysicalGroupNoiseData Ω A N n T Λ J 𝒩) :
    ∀ᵐ z ∂S.μ, ∀ a t,
      (S.globalData z).path a t = ((S.memberData a).globalData z).path t := by
  filter_upwards [physicalGroup_member_identification S] with z hz a t
  rw [physicalGroupGlobal_path_eq (S.globalData z) t t le_rfl a,
    physicalGlobal_path_eq ((S.memberData a).globalData z) t t le_rfl, (hz a t).2]

end
end MindFormal
