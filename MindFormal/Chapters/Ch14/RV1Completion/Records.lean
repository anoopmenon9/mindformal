import MindFormal.Chapters.Ch14.Identification
import MindFormal.Example.ReceptionExtension.OldMaximal
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! RV1.1 over complete causal experiments and their maximal retained
records, with one candidate mind across every permitted protocol. -/
namespace MindFormal.RV1Completion
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]
variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

abbrev MaximalRecord (N : ℕ) (Λ : Type*) (H : ℝ≥0) :=
  (HorizonTime (H:ℝ) → Fin N → ℝ) × (HorizonTime (H:ℝ) → Fin N → ℝ) ×
  (HorizonTime (H:ℝ) → Fin N → Λ → ℝ) × (HorizonTime (H:ℝ) → Fin N → ℝ) ×
  (Bool → ℕ → ActionSlot (Fin N))

def maximalRecord (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (ω : Ω) : MaximalRecord N Λ H :=
  (fun t ↦ (E.supportHistory ω).input t,
   fun t ↦ mindActivity ((E.supportHistory ω).path ⟨t,t.property.1⟩).val,
   fun t ↦ mindTrace ((E.supportHistory ω).path ⟨t,t.property.1⟩).val,
   fun t ↦ (E.supportHistory ω).pulse t,
   fun c k ↦ E.supportRecord H c k ω)

variable {P : Type*} {Y : P → Type*} [∀ p, MeasurableSpace (Y p)]

abbrev Permitted (C : Set (P → StateExperiment Ω N n T Λ J)) (H : P → ℝ≥0) :=
  {e : P → StateExperiment Ω N n T Λ J //
    e ∈ C ∧ RevealedChoice.sameMind e ∧ ∀ p, H p ≤ (e p).horizon}

def protocolLaws (H : P → ℝ≥0)
    (κ : ∀ p, Kernel (MaximalRecord N Λ (H p)) (Y p))
    (e : P → StateExperiment Ω N n T Λ J) : ∀ p, Measure (Y p) :=
  fun p ↦ κ p ∘ₘ (e p).ground.μ.map (maximalRecord (e p) (H p))

def identified (C : Set (P → StateExperiment Ω N n T Λ J)) (H : P → ℝ≥0)
    (κ : ∀ p, Kernel (MaximalRecord N Λ (H p)) (Y p)) (law : ∀ p, Measure (Y p))
    {R : Type*} (read : Permitted C H → R) : Set R :=
  read '' {e | protocolLaws H κ e.val = law}

/-- The complete protocol-family criterion. The subtype retains common
mind, permitted worlds/preparations and each certified original horizon. -/
theorem criterion (C : Set (P → StateExperiment Ω N n T Λ J)) (H : P → ℝ≥0)
    (κ : ∀ p, Kernel (MaximalRecord N Λ (H p)) (Y p))
    {R : Type*} [Nonempty R] (read : Permitted C H → R) :
    (∃ recover : (∀ p, Measure (Y p)) → R,
      ∀ e : Permitted C H, recover (protocolLaws H κ e.val) = read e) ↔
    ∀ e e' : Permitted C H,
      (∀ p, κ p ∘ₘ (e.val p).ground.μ.map (maximalRecord (e.val p) (H p)) =
        κ p ∘ₘ (e'.val p).ground.μ.map (maximalRecord (e'.val p) (H p))) → read e = read e' := by
  rw [identifies_iff_fibers]
  simp only [protocolLaws,funext_iff]

theorem fiber_criterion (C : Set (P → StateExperiment Ω N n T Λ J)) (H : P → ℝ≥0)
    (κ : ∀ p, Kernel (MaximalRecord N Λ (H p)) (Y p))
    {R : Type*} [Nonempty R] (read : Permitted C H → R) :
    (∃ recover : (∀ p, Measure (Y p)) → R,
      ∀ e : Permitted C H, recover (protocolLaws H κ e.val) = read e) ↔
      ∀ law, (identified C H κ law read).Subsingleton := by
  rw [identifies_iff_fibers]
  constructor
  · intro h law r ⟨e,he,hr⟩ r' ⟨e',he',hr'⟩
    exact hr.symm.trans ((h e e' (he.trans he'.symm)).trans hr')
  · intro h e e' he
    exact h (protocolLaws H κ e.val) ⟨e,rfl,rfl⟩ ⟨e',he.symm,rfl⟩

/-- Measurable recovery requires a measurable factorization in addition
to the set-theoretic fiber criterion. The choice proof supplies none. -/
theorem measurable_factorization {A B R : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace R] (observe : A → B) (read : A → R)
    (recover : B → R) (ho : Measurable observe) (hr : Measurable recover)
    (factor : ∀ a, recover (observe a) = read a) : Measurable read := by
  have he : read = recover ∘ observe := funext fun a ↦ (factor a).symm
  rw [he]
  exact hr.comp ho

/-- A common further kernel merges fibers; it cannot split them. -/
theorem coarsening {Z : P → Type*} [∀ p, MeasurableSpace (Z p)]
    (H : P → ℝ≥0) (κ : ∀ p, Kernel (MaximalRecord N Λ (H p)) (Y p))
    (forget : ∀ p, Kernel (Y p) (Z p))
    (e e' : P → StateExperiment Ω N n T Λ J)
    (h : protocolLaws H κ e = protocolLaws H κ e') :
    protocolLaws H (fun p ↦ forget p ∘ₖ κ p) e =
      protocolLaws H (fun p ↦ forget p ∘ₖ κ p) e' := by
  funext p
  simp only [protocolLaws,←Measure.comp_assoc]
  exact congrArg (fun μ ↦ forget p ∘ₘ μ) (congrFun h p)

/-- Specialize to the installed source family, deriving the equality of
the ACTUAL old maximal records before applying an arbitrary common kernel.
There is no supplied equality of an unrelated observation. -/
theorem old_kernel {Z : Type*} [MeasurableSpace Z]
    (ell γ ε h : ℝ) (hell : 0<ell) (hγ : 0≤γ) (hε : 0<ε) (hh : 0<h)
    (G : EquationGround Ω ReceptionExtension.Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (ReceptionExtension.mind 0 ε h) G)
    (X : EquationStart G 2 2 Unit Unit) (hX : MemLp (fun ω ↦ (X.state ω).val) 2 G.μ)
    (H : ℝ≥0)
    (old : ∀ ω hist, ChronologicalHistory hist → ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      strictPastInput W.world t hist ω i≤2)
    (κ : Kernel (MaximalRecord 2 Unit H) Z) :
    let E := ReceptionExtension.experiment γ ε h hγ hε hh G hG W X hX H
    let E0 := ReceptionExtension.experiment 0 ε h (by norm_num) hε hh G hG W X hX H
    let F := UnitTransport.experiment E ell hell
    κ ∘ₘ G.μ.map (maximalRecord F H) = κ ∘ₘ G.μ.map (maximalRecord E0 H) := by
  dsimp only
  have hm := ReceptionExtension.old_maximal_law ell γ ε h hell hγ hε hh G hG W X hX H old id
  exact congrArg (fun μ : Measure (MaximalRecord 2 Unit H) ↦ κ ∘ₘ μ) hm

set_option maxHeartbeats 800000 in
-- Product-path conversion reduces the complete original own experiments in all five fields.
/-- Unit transport at one leaves the original maximal law unchanged.
This uses actual own paths/records, without identifying experiments by
proof fields or hypothesizing their observation laws. -/
theorem unit_maximal_law (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H≤E.horizon) :
    E.ground.μ.map (maximalRecord (UnitTransport.experiment E 1 (by norm_num)) H) =
      E.ground.μ.map (maximalRecord E H) := by
  apply Measure.map_congr
  filter_upwards [UnitTransport.own_state E 1 (by norm_num),
    UnitTransport.own_input_focus E 1 (by norm_num),
    UnitTransport.own_records E 1 (by norm_num)] with ω hs hi hr
  unfold maximalRecord
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · funext t
    exact (hi ⟨t,t.property.1⟩ (t.property.2.trans hH)).1
  · funext t i
    have hx := congrArg (fun s : MindState (Fin N) n T Λ ↦ mindActivity s i)
      (hs ⟨t,t.property.1⟩ (t.property.2.trans hH))
    simpa only [mindActivity,UnitTransport.state,UnitTransport.factor,Sum.elim_inr,
      Sum.elim_inl,one_mul] using hx
  · funext t i l
    have hx := congrArg (fun s : MindState (Fin N) n T Λ ↦ mindTrace s i l)
      (hs ⟨t,t.property.1⟩ (t.property.2.trans hH))
    simpa only [mindTrace,UnitTransport.state,UnitTransport.factor,Sum.elim_inr,
      Sum.elim_inl,one_mul] using hx
  · funext t
    exact (hi ⟨t,t.property.1⟩ (t.property.2.trans hH)).2
  · funext c k
    exact hr H hH c k

theorem unscaled_old_kernel {Z : Type*} [MeasurableSpace Z]
    (γ ε h : ℝ) (hγ : 0≤γ) (hε : 0<ε) (hh : 0<h)
    (G : EquationGround Ω ReceptionExtension.Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (ReceptionExtension.mind 0 ε h) G)
    (X : EquationStart G 2 2 Unit Unit) (hX : MemLp (fun ω ↦ (X.state ω).val) 2 G.μ)
    (H : ℝ≥0)
    (old : ∀ ω hist, ChronologicalHistory hist → ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      strictPastInput W.world t hist ω i≤2)
    (κ : Kernel (MaximalRecord 2 Unit H) Z) :
    let E := ReceptionExtension.experiment γ ε h hγ hε hh G hG W X hX H
    let E0 := ReceptionExtension.experiment 0 ε h (by norm_num) hε hh G hG W X hX H
    κ ∘ₘ G.μ.map (maximalRecord E H) = κ ∘ₘ G.μ.map (maximalRecord E0 H) := by
  dsimp only
  let E := ReceptionExtension.experiment γ ε h hγ hε hh G hG W X hX H
  have hu := unit_maximal_law E H le_rfl
  exact (congrArg (fun μ : Measure (MaximalRecord 2 Unit H) ↦ κ ∘ₘ μ) hu).symm.trans
    (old_kernel 1 γ ε h (by norm_num) hγ hε hh G hG W X hX H old κ)

end
end MindFormal.RV1Completion
