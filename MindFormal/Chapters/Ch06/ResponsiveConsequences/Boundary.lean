import MindFormal.Chapters.Ch06.ResponsiveConsequences.Jumps
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set Filter
open scoped NNReal Topology BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Joint continuity of the raw input from the primitive regularity fields.
All value elements, the residue and the complete recurrent row remain. -/
theorem raw_continuous (d : MindDriftData (Fin N) n T Λ)
    (hd : MindCoefficientRegularity d) (i : Fin N) :
    Continuous (fun z : MindArguments (Fin N) n T Λ ↦
      rawInput (fun j ↦ d.drive (z.1 j) (z.2.1 j) (mindValue z.2.2 j))
        (fun j ↦ d.residue (mindTrace z.2.2 j)) (mindRelation z.2.2)
          (mindActivity z.2.2) i) := by
  have he : Continuous (fun z : MindArguments (Fin N) n T Λ ↦
      d.drive (z.1 i) (z.2.1 i) (mindValue z.2.2 i)) :=
    hd.drive.continuous.comp (show Continuous
      (fun z : MindArguments (Fin N) n T Λ ↦ (z.1 i,z.2.1 i,mindValue z.2.2 i)) by
        unfold mindValue; fun_prop)
  have hr : Continuous (fun z : MindArguments (Fin N) n T Λ ↦
      d.residue (mindTrace z.2.2 i)) :=
    hd.residue.continuous.comp (by unfold mindTrace; fun_prop)
  exact (he.add hr).add (by unfold mindRelation mindActivity; fun_prop)

/-- Any one-sided returned-input limit and held binary focus branch have
raw and transformed limits at the SAME continuous state. This applies to
actual native response/focus boundaries. No D10 one-sided regularity is
invented: the existence of the displayed branch limit is the source hold. -/
theorem native_side (G : PhysicalGlobalData N n T Λ) (τ : ℝ)
    (l : Filter ℝ) [l.NeBot] (hl : l ≤ 𝓝 τ) (u q : Fin N → ℝ)
    (returned : Tendsto G.input l (𝓝 u)) (focus : ∀ᶠ t in l, G.pulse t=q) :
    let raw := fun z v m i ↦ rawInput
      (fun j ↦ G.data.drive (v j) (m j) (mindValue z j))
      (fun j ↦ G.data.residue (mindTrace z j)) (mindRelation z) (mindActivity z) i
    (∀ i, Tendsto (fun t ↦ raw (G.state t) (G.input t) (G.pulse t) i)
      l (𝓝 (raw (G.state τ) u q i))) ∧
    (∀ i, Tendsto (fun t ↦ assembledInputs G.data (G.input t) (G.pulse t) (G.state t) i)
      l (𝓝 (assembledInputs G.data u q (G.state τ) i))) ∧
    Tendsto G.state l (𝓝 (G.state τ)) := by
  intro raw
  have hu : 0 ≤ u := fun i ↦ ge_of_tendsto
    (((continuous_apply i).tendsto u).comp returned)
    (Eventually.of_forall fun t ↦ G.input_nonneg t i)
  have hq : ∀ i, q i ∈ ({0,1} : Set ℝ) := by
    obtain ⟨t,ht⟩ := focus.exists
    rw [← ht]
    exact G.pulse_mem t
  have state := G.state.continuous.tendsto τ |>.mono_left hl
  have mode : Tendsto G.pulse l (𝓝 q) :=
    tendsto_const_nhds.congr' (focus.mono fun _ h ↦ h.symm)
  have args : Tendsto (fun t ↦ (G.input t,G.pulse t,G.state t)) l
      (𝓝 (u,q,G.state τ)) := by
    simpa only [nhds_prod_eq] using returned.prodMk (mode.prodMk state)
  let d := extendMindData G.data
  have hd := extendMindData_regular G.data G.regular
  have eqraw (z : MindState (Fin N) n T Λ) (v m : Fin N → ℝ)
      (hv : 0 ≤ v) (hm : ∀ i, m i ∈ ({0,1} : Set ℝ))
      (hr : ∀ i, 0 ≤ mindTrace z i) (i : Fin N) :
      rawInput (fun j ↦ d.drive (v j) (m j) (mindValue z j))
        (fun j ↦ d.residue (mindTrace z j)) (mindRelation z) (mindActivity z) i=
        raw z v m i := by
    have he j := extendedDrive_eq G.data.drive (hv j) (hm j) (mindValue z j)
    have ht j : positiveVector (mindTrace z j)=mindTrace z j := by
      funext a; exact max_eq_left (hr j a)
    simp only [rawInput,d,extendMindData,Function.comp_apply,he,ht,raw]
  have lim (i) := (raw_continuous d hd i).tendsto (u,q,G.state τ) |>.comp args
  have limits (i) : Tendsto (fun t ↦ raw (G.state t) (G.input t) (G.pulse t) i)
      l (𝓝 (raw (G.state τ) u q i)) := by
    have hh := lim i
    change Tendsto (fun t ↦ rawInput
      (fun j ↦ d.drive (G.input t j) (G.pulse t j) (mindValue (G.state t) j))
      (fun j ↦ d.residue (mindTrace (G.state t) j))
      (mindRelation (G.state t)) (mindActivity (G.state t)) i)
      l (𝓝 (rawInput (fun j ↦ d.drive (u j) (q j) (mindValue (G.state τ) j))
        (fun j ↦ d.residue (mindTrace (G.state τ) j))
        (mindRelation (G.state τ)) (mindActivity (G.state τ)) i)) at hh
    have hrτ : ∀ j, 0 ≤ mindTrace (G.state τ) j := (G.realPath τ).property.2
    rw [eqraw (G.state τ) u q hu hq hrτ i] at hh
    apply hh.congr'
    exact Eventually.of_forall fun t ↦ eqraw _ _ _ (G.input_nonneg t)
      (G.pulse_mem t) (G.realPath t).property.2 i
  refine ⟨limits,fun i ↦ ?_,state⟩
  exact (hd.transform.continuous.tendsto _).comp (limits i)

/-- SR3 at an actual native boundary, with the strict-past value supplied
by G.input itself and the right branch supplied by its limit. Both clipped
shares and positive-branch logarithms are exactly the returned-jump identity. -/
theorem native_boundary {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (G : PhysicalGlobalData N n T Λ)
    (coefficients : G.data=E.mind.drift) (τ : ℝ) (up um qp qm : Fin N → ℝ)
    (returned_left : Tendsto G.input (𝓝[<] τ) (𝓝 um))
    (returned_right : Tendsto G.input (𝓝[>] τ) (𝓝 up))
    (focus_left : ∀ᶠ t in 𝓝[<] τ, G.pulse t=qm)
    (focus_right : ∀ᶠ t in 𝓝[>] τ, G.pulse t=qp)
    (i : Fin N) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) :
    type_of% (native_side G τ (𝓝[<] τ) nhdsWithin_le_nhds um qm
      returned_left focus_left) ∧
    type_of% (native_side G τ (𝓝[>] τ) nhdsWithin_le_nhds up qp
      returned_right focus_right) ∧
    type_of% (returned_jump E (G.state τ) up um qp qm i θ hθ hθ1) ∧
    G.input τ=G.read (max τ 0) (actionPast (max τ 0)
      ((G.toFinite τ.toNNReal).coupledHistory false).val) ∧
    G.data=E.mind.drift :=
  ⟨native_side G τ _ nhdsWithin_le_nhds um qm returned_left focus_left,
    native_side G τ _ nhdsWithin_le_nhds up qp returned_right focus_right,
    returned_jump E (G.state τ) up um qp qm i θ hθ hθ1,rfl,coefficients⟩

end
end MindFormal.ResponsiveConsequences
