import MindFormal.Run.PhysicalGroupAdaptation
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {A : Type*} [Fintype A] [Nonempty A] {N n : A → ℕ} {T Λ : A → Type*}
  [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]

/-- Actual joint action past is independent of which containing finite
horizon was used to construct it. This includes every other member's past. -/
theorem physicalGroupGlobal_history_past (G : PhysicalGroupGlobalData A N n T Λ)
    (H t : ℝ≥0) (ht : t ≤ H) (c : A × Bool) :
    actionPast t ((G.toFinite H).history c).val =
      actionPast t ((G.toFinite t).history c).val := by
  let s : HorizonTime (H : ℝ) := ⟨t, t.property, ht⟩
  have hp := physical_prefix_history_past
    ((G.toFinite H).single (G.toFinite H).history c.1) s ((G.toFinite H).path c.1)
    (fun d ↦ (G.toFinite H).history (c.1, d))
    (physical_group_solution (G.toFinite H) c.1).2 c.2
  change actionPast t ((G.toFinite H).history c).val =
    actionPast t ((G.toFinite H).prefixHistories s (G.toFinite H).path c).val at hp
  rw [(physical_group_horizon (G.toFinite H) s).2] at hp
  exact hp

/-- The input actually met by a member, evaluated on the group's constructed
strict action past at the current time. -/
def PhysicalGroupGlobalData.input (G : PhysicalGroupGlobalData A N n T Λ)
    (t : ℝ≥0) (a : A) : Fin (N a) → ℝ :=
  G.read t (fun b ↦ actionPast t ((G.toFinite t).history (b, false)).val) a

/-- The actual input on [0,H] may be read using one finite constructed
history at H; future actions are removed by the strict-past operator. -/
theorem physicalGroupGlobal_input_eq (G : PhysicalGroupGlobalData A N n T Λ)
    (H t : ℝ≥0) (ht : t ≤ H) (a : A) :
    G.input t a = G.read t
      (fun b ↦ actionPast t ((G.toFinite H).history (b, false)).val) a := by
  unfold PhysicalGroupGlobalData.input
  congr 1
  funext b
  exact (physicalGroupGlobal_history_past G H t ht (b, false)).symm

/-- Nonnegativity and local boundedness of each actual member's input
follow from the primitive world, with the bound evaluated at the constructed
finite joint history. No uniform bound over histories is required. -/
theorem physicalGroupGlobal_input_physical (G : PhysicalGroupGlobalData A N n T Λ) (a : A) :
    (∀ t, 0 ≤ G.input t a) ∧
      ∀ H : ℝ≥0, ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Iic H, ‖G.input t a‖ ≤ U := by
  constructor
  · intro t
    exact G.nonnegative _ (fun b ↦ ((G.toFinite t).history (b, false)).property) a t t.property
  · intro H
    obtain ⟨U, hU, hb⟩ := G.bounded _
      (fun b ↦ ((G.toFinite H).history (b, false)).property) a H H.property
    refine ⟨U, hU, fun t ht ↦ ?_⟩
    rw [physicalGroupGlobal_input_eq G H t ht a]
    exact hb t ⟨t.property, ht⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The world met by every member is progressive. The hypotheses are the
primitive joint-world information condition and finite-record adaptation,
which is supplied by physicalGroupGlobal_finite_adapted. The random record
is substituted only after restricting it to the same information horizon. -/
theorem physicalGroupGlobal_input_progressive (G : Ω → PhysicalGroupGlobalData A N n T Λ)
    (F : Filtration ℝ≥0 mΩ)
    (hh : ∀ H : ℝ≥0, Measurable[F H] (fun z ↦ ((G z).toFinite H).history))
    (hu : ∀ H : ℝ≥0, ∀ a, Measurable[((F H).prod (inferInstance : MeasurableSpace
      (FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)))).prod
      (inferInstance : MeasurableSpace (HorizonTime (H : ℝ)))]
      (fun p : (Ω × FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1)) ×
        HorizonTime (H : ℝ) ↦
        (G p.1.1).read p.2 (fun b ↦ actionPast p.2 (p.1.2 (b, false)).val) a)) (a : A) :
    IsProgressive F (fun t z ↦ (G z).input t a) := by
  intro H
  let : MeasurableSpace Ω := F H
  let embed : Iic H → HorizonTime (H : ℝ) := fun t ↦ ⟨t.val, t.val.property, t.property⟩
  have he : Measurable embed :=
    (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  have hm := (hu H a).comp
    ((measurable_snd.prodMk ((hh H).comp measurable_snd)).prodMk
      (he.comp measurable_fst))
  convert hm using 1
  funext p
  exact physicalGroupGlobal_input_eq (G p.2) H p.1 p.1.property a

end
end MindFormal
