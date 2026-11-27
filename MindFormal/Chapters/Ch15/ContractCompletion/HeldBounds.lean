import MindFormal.Chapters.Ch15.ContractCompletion.Response

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ContractCompletion
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}

/-- Independent, arbitrary-state coefficient tests for the constant-target
reference. The box retains the actual II/III writes and every input/focus
mode; neither a target bound nor a value error on a solution is a field. -/
structure HeldBounds (B : OwnBox E H) where
  (target start d_in d_T : Fin N → ℝ)
  target_nonnegative : ∀ i, 0 ≤ target i
  initial_nonnegative : ∀ i, 0 ≤ d_in i
  target_error_nonnegative : ∀ i, 0 ≤ d_T i
  initial : ∀ s0 ∈ B.starts, ∀ i, |mindActivity s0.val i-start i| ≤ d_in i
  support : ∀ s0 ∈ B.starts, ∀ s : PhysicalState N n T Λ,
    InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val →
    ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ B.inputs → (∀ i, q i ∈ ({0,1}:Set ℝ)) →
    ∀ i, |normalizedTarget E.mind.activity.σ E.mind.activity.g
      (assembledInputs E.mind.drift u q s.val) i-target i| ≤ d_T i
  read : AffineOutput E
  unit : read.activity=1
  (accept refuse : Fin N)
  endpoint_value : Fin N → Fin n → T → ℝ
  d_v : ℝ
  value : ∀ s0 ∈ B.starts, ∀ s : PhysicalState N n T Λ,
    InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val →
    |(read.value (mindValue s.val accept)-read.value (mindValue s.val refuse))-
      (read.value (endpoint_value accept)-read.value (endpoint_value refuse))| ≤ d_v

namespace HeldBounds
variable {B : OwnBox E H} (D : HeldBounds B)

def Eₓ (i : Fin N) : ℝ := D.d_in i+D.d_T i+4*B.allowance (.inr (.inl i))
def reference (t : ℝ) (i : Fin N) : ℝ :=
  referenceActivity E.mind.activity.ν (D.target i) (D.start i) t
def Dbar (t : ℝ) : ℝ := D.reference t D.accept-D.reference t D.refuse+
  (D.read.value (D.endpoint_value D.accept)-D.read.value (D.endpoint_value D.refuse))
def E_D : ℝ := D.Eₓ D.accept+D.Eₓ D.refuse+D.d_v

/-- The printed uniform allowance (1.5) is the specialization of the two
coordinate allowances, rather than an assumption that their errors agree. -/
theorem uniform_bill (d_in d_T b : ℝ)
    (hin : ∀ i, D.d_in i ≤ d_in) (hT : ∀ i, D.d_T i ≤ d_T)
    (hb : ∀ i, B.allowance (.inr (.inl i)) ≤ b) :
    D.E_D ≤ 2*(d_in+d_T+4*b)+D.d_v := by
  dsimp only [E_D,Eₓ]
  linarith [hin D.accept,hin D.refuse,hT D.accept,hT D.refuse,hb D.accept,hb D.refuse]

/-- Match the complete finite-count family to the very reference used in
the moving-state error bound. Starts and endpoint banks are the same named
quantities; only the reference, not the actual learning history, is held. -/
theorem matches_count (F : AffineSupportFamily E) (k : ℕ) (hk : k ≤ F.cap)
    (ha : D.accept=F.accept) (hd : D.refuse=F.refuse)
    (targets : ∀ i, D.target i=F.target k i) (starts : ∀ i, 0 ≤ D.start i)
    (t : ℝ) (ht : 0 ≤ t) :
    D.Dbar t = ContractCount.comparison
      (F.A D.read t (D.start F.accept) (D.start F.refuse)
        (D.endpoint_value F.accept) (D.endpoint_value F.refuse)) (F.B D.read t)
      F.d₀ F.d₁ F.P F.L k := by
  have he := F.reference_difference D.read t (D.start F.accept) (D.start F.refuse)
    ht (starts _) (starts _) (D.endpoint_value F.accept) (D.endpoint_value F.refuse) k hk
  have hnonneg (i : Fin N) : 0 ≤ D.reference t i :=
    reference_nonnegative E.mind.activity.ν_pos.le (D.target_nonnegative i) (starts i) ht
  have hr (i : Fin N) : physicalReadReal E.mind.reads.output (D.reference t i)
      (D.endpoint_value i) = D.reference t i+D.read.value (D.endpoint_value i)+D.read.offset := by
    rw [D.read.formula _ (hnonneg i),D.unit,one_mul]
  calc
    D.Dbar t = physicalReadReal E.mind.reads.output (D.reference t D.accept) (D.endpoint_value D.accept)-
        physicalReadReal E.mind.reads.output (D.reference t D.refuse) (D.endpoint_value D.refuse) := by
      rw [hr,hr]; dsimp only [Dbar]; ring
    _ = _ := by simpa only [ha,hd,reference,targets] using he

/-- Deterministic use of the original coefficient event, shared below with
all the score/release tests so no second exceptional set is charged. -/
theorem path_bounds {ω : Ω} (hstream : ω ∈ B.stream)
    (hgood : E.own.data.toPhysicalNoiseData.Good ω)
    (hbox : ∀ t ∈ Icc (0:ℝ) H,
      InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv ((E.supportHistory ω).state t))
    (hnoise : ∀ t ∈ Icc (0:ℝ) H, ∀ c,
      |(E.supportHistory ω).driver t.toNNReal c| ≤ B.allowance c) :
      (∀ t ∈ Icc (0:ℝ) H, ∀ i,
        |(E.supportHistory ω).x t i-D.reference t i| ≤ D.Eₓ i) ∧
      (∀ t ∈ Icc (0:ℝ) H,
        |((E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) D.accept-
          (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) D.refuse)-
            D.Dbar t| ≤ D.E_D) := by
  let R := E.supportHistory ω
  have hdata : R.data = E.mind.drift := rfl
  have hstart := B.start_mem ω hstream
  have hx : ∀ t ∈ Icc (0:ℝ) H, ∀ i, |R.x t i-D.reference t i| ≤ D.Eₓ i := by
    intro t ht i
    have herr := reflected_error R i (a := 0) (x₀ := D.start i)
      (b := B.allowance (.inr (.inl i))) le_rfl ht.1 (D.target_nonnegative i)
      (D.initial_nonnegative i) (D.target_error_nonnegative i) (B.allowance_pos _).le
      (by rw [physicalGlobal_state_zero]; exact D.initial _ hstart i)
      (by
        intro s hs
        have hsH : s ∈ Icc (0:ℝ) H := ⟨hs.1.le,hs.2.trans ht.2⟩
        exact D.support _ hstart (R.realPath s) (hbox s hsH) _ _
          (R.input_nonneg s) (B.input_mem hgood hstream hsH) (R.pulse_mem s) i)
      (by
        intro s hs
        rw [Real.toNNReal_zero,R.driver_zero,Pi.zero_apply,sub_zero]
        exact hnoise s ⟨hs.1,hs.2.trans ht.2⟩ _)
    rw [hdata] at herr
    simpa only [sub_zero,reference,Eₓ,PhysicalGlobalData.x,EquationInstance.drift] using herr
  refine ⟨hx,?_⟩
  intro t ht
  have hv := D.value _ hstart (R.realPath t) (hbox t ht)
  have read (i : Fin N) : R.reads.scores false (R.realPath t) i =
      R.x t i+D.read.value (R.v t i)+D.read.offset := by
    change E.mind.reads.output (physicalReadState i (R.realPath t)) = _
    rw [← physicalReadReal_eq]
    rw [D.read.formula _ ((R.realPath t).property.1 i),D.unit,one_mul]
    rfl
  rw [read,read]
  have ha := abs_le.mp (hx t ht D.accept)
  have hd := abs_le.mp (hx t ht D.refuse)
  change |(D.read.value (R.v t D.accept)-D.read.value (R.v t D.refuse))-
    (D.read.value (D.endpoint_value D.accept)-D.read.value (D.endpoint_value D.refuse))| ≤ D.d_v at hv
  dsimp only [Dbar,E_D]
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp hv).1,(abs_le.mp hv).2]

theorem event (hH : H ≤ E.horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, (∀ t ∈ Icc (0:ℝ) H, ∀ i,
        |(E.supportHistory ω).x t i-D.reference t i| ≤ D.Eₓ i) ∧
      (∀ t ∈ Icc (0:ℝ) H,
        |((E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) D.accept-
          (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) D.refuse)-
            D.Dbar t| ≤ D.E_D) := by
  obtain ⟨good,hgm,hsub,hmass,hg⟩ := B.event hH
  exact ⟨good,hgm,hsub,hmass,fun ω hω ↦ D.path_bounds (hsub hω) (hg ω hω).1
    (fun t ht ↦ ((hg ω hω).2 t ht).1) (fun t ht c ↦ (((hg ω hω).2 t ht).2 c).le)⟩

/-- Reflection (1.5), complete output enclosures and every earlier-act test
use exactly the same box event and exactly one original failure bill. -/
theorem joint_event {C : LoadComparison B} (R : OutputComparison C) (hH : H ≤ E.horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (∀ t ∈ Icc (0:ℝ) H,
          |((E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) D.accept-
            (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) D.refuse)-
              D.Dbar t| ≤ D.E_D) ∧
        (∀ t ∈ Icc (0:ℝ) H, ∀ i,
          |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i-
            R.score t i| ≤ R.error t i) := by
  obtain ⟨good,hgm,hsub,hmass,hg⟩ := B.event hH
  refine ⟨good,hgm,hsub,hmass,?_⟩
  intro ω hω
  have hbox := fun t ht ↦ ((hg ω hω).2 t ht).1
  have hnoise := fun t ht c ↦ (((hg ω hω).2 t ht).2 c).le
  refine ⟨(D.path_bounds (hsub hω) (hg ω hω).1 hbox hnoise).2,?_⟩
  intro t ht i
  exact R.path_score (hsub hω) ht (hbox t ht) i
    (C.path_error (hg ω hω).1 (hsub hω) hbox hnoise ht i)

end HeldBounds
end
end MindFormal.ContractCompletion
