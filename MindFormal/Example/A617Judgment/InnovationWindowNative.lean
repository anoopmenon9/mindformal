import MindFormal.Example.A617Judgment.InnovationNative
import MindFormal.Example.A617Judgment.EpisodeRandomVectorRestEvent
import MindFormal.Example.A617Judgment.NeutralReadTaylor
import MindFormal.Tools.A617Judgment.GaussianWindow
import MindFormal.Tools.A617Judgment.ObservationWindow
set_option linter.style.header false

namespace MindFormal.A617Judgment.Innovation
noncomputable section
open Set MeasureTheory Matrix Episodes EpisodeFamily NeutralRest
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]

/-- F2 on the actual acquired run. The observation may depend on its past
and is revealed at query onset. Outside the stated interval its physical
drive is clipped; the successful Gaussian window uses the original Y.
The input and cap holds are primitive numerical conditions. -/
theorem native_sufficient_window_event (B : EquationGround Ω (Coord N))
    (hB : CompletedEquationGround B) (H : ℝ≥0)
    (Q : Generator (Fin N)) (hir : Q.Irreducible) (d : Fin N → ℝ)
    (hd : d ᵥ* Q.Q = 0) (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (clock : ClockRealization B q (Q.markLaw q hq hcap))
    (C : TrainingRead Q d) (Kclock : ℕ) (hTK : (C.T : ℝ) < Kclock)
    (hhor : C.T + C.J.Lq + C.J.H ≤ H) (initial : Fin N)
    (u₀ E : Fin N → ℝ) (R Umax : ℝ) (hUmax : 0 ≤ Umax)
    (branch : Branch C.P.activity.σ C.P.activity.g C.G u₀ E R)
    (hinput : ∀ y ∈ Icc (-R) R, ∀ i, 0 ≤ u₀ i + y * E i ∧ u₀ i + y * E i ≤ Umax)
    (hclosed : learnedCeiling C.P Q d C.D.U + C.delta +
      C.P.m * (C.J.Lq + C.J.H) * PageReductions.Query.force (flat (N := N) C.P)
        Umax C.J.X C.J.K1 + C.J.bw < C.J.K1)
    (Y : Ω → ℝ)
    (hYpast : Measurable[OwnNoiseToolkit.realFiltration B.filtration (C.T + C.J.Lq)] Y)
    (window : Set Ω) (hWindow : MeasurableSet window) (windowFailure : ℝ)
    (hWindowMass : 1 - windowFailure ≤ B.μ.real window)
    (hYwindow : ∀ ω ∈ window, Y ω ∈ Icc (-R) R)
    (l : Fin N → ℝ) (c μ_Z gain ε : ℝ)
    (hbudget : |read l c (branch.state 0) - μ_Z| +
      |(∑ i, l i * branch.tangent i) - gain| * R +
      curvature l C.P.activity.σ C.J.M E / 2 * R ^ 2 + readWeight l * nativeError C Umax ≤ ε) :
    let u := queryInput u₀ E R Y
    let hum := queryInput_measurable u₀ E R Y hYpast
    let hu0 := fun ω i ↦ (hinput (observationWindow R (Y ω))
      (observationWindow_mem branch.radius_pos.le _) i).1
    let hu := fun ω i ↦ (hinput (observationWindow R (Y ω))
      (observationWindow_mem branch.radius_pos.le _) i).2
    let W := RandomVectorProgram.world C.P B q (Q.markLaw q hq hcap) clock
      C.D.U_pos.le C.J.Lq (show 0 < (C.T : ℝ) from C.T_pos) hTK
      initial u hum hUmax hu0 hu
    let E_native := experimentWorld C.P B hB H W
    ∃ S : Set Ω, MeasurableSet S ∧
      1-C.price q-windowFailure ≤ B.μ.real S ∧
      ∀ ω ∈ S, E_native.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t ∈ Icc (0 : ℝ) C.T, ∀ i j,
          |mindRelation ((E_native.supportHistory ω).state t) i j-
            learnedMatrix C.P Q d C.D.U t i j| ≤ C.delta) ∧
        (∀ t ∈ Icc (0 : ℝ) (C.T+C.J.Lq+C.J.H), ∀ i,
          0 ≤ mindActivity ((E_native.supportHistory ω).state t) i ∧
            mindActivity ((E_native.supportHistory ω).state t) i ≤ C.J.X) ∧
        |read l c (fun i ↦ mindActivity ((E_native.supportHistory ω).state
          (C.T+C.J.Lq+C.J.H)) i)-(μ_Z+gain*Y ω)| ≤ ε := by
  intro u hum hu0 hu W E_native
  let := B.probability
  obtain ⟨A,hA,hpA,hact⟩ := random_vector_rest_event B hB H Q hir d hd hds hdpos
    q hq hcap clock C Kclock hTK hhor initial u hum hUmax hu0 hu hclosed
  refine ⟨A∩window,hA.inter hWindow,?_,?_⟩
  · have hp := pair_event_mass B.μ A window hA hWindow hpA hWindowMass
    have hm := min_le_right 1 (C.price q+windowFailure)
    linarith
  · intro ω hω
    have hy := hYwindow ω hω.2
    obtain ⟨hg,_,hacq,hcaps,z,hz,_,hr⟩ := hact ω hω.1
    refine ⟨hg,hacq,hcaps,?_⟩
    have hL : ((N : ℝ)+1)/C.P.activity.σ*C.J.M < 1 := by
      simpa only [PageReductions.Query.rate,div_mul_eq_mul_div] using C.J.query_contract
    have hc := VectorQuery.contract C.P.activity.σ_pos C.J.M_nonneg
      C.P.activity.g C.G (u ω) C.J.row_bound C.J.query_contract
    have hrest : VectorQuery.field C.P.activity.σ C.P.activity.g C.G (u ω)
        (branch.state (Y ω))=branch.state (Y ω) := by
      simpa only [u,queryInput,observationWindow_eq hy] using branch.rest (Y ω) hy
    have hz' : z=branch.state (Y ω) :=
      (hc.fixedPoint_unique hz).trans (hc.fixedPoint_unique hrest).symm
    apply branch.sufficient_budget C.P.activity.σ_pos C.J.M_nonneg C.J.row_bound hL
      l c μ_Z gain ε (nativeError C Umax) hbudget (Y ω) hy
    intro i
    have hi := hr C.J.H ⟨C.J.H.coe_nonneg,le_rfl⟩ i
    rw [hz'] at hi
    simpa only [nativeError,NNReal.coe_add] using hi

/-- The full native F2 assertion, including acquisition and cap retention. -/
def NativeSufficiency (Q : Generator (Fin N)) (d : Fin N → ℝ)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (C : TrainingRead Q d) (Umax : ℝ) : Prop :=
  ∀ (B : EquationGround Ω (Coord N))
    (hB : CompletedEquationGround B) (H : ℝ≥0)
    (clock : ClockRealization B q (Q.markLaw q hq hcap))
    (Kclock : ℕ) (hTK : (C.T : ℝ) < Kclock)
    (_hhor : C.T+C.J.Lq+C.J.H ≤ H) (initial : Fin N)
    (u₀ E : Fin N → ℝ) (R : ℝ) (hUmax : 0 ≤ Umax)
    (branch : Branch C.P.activity.σ C.P.activity.g C.G u₀ E R)
    (hinput : ∀ y ∈ Icc (-R) R, ∀ i, 0 ≤ u₀ i+y*E i ∧ u₀ i+y*E i ≤ Umax)
    (Y : Ω → ℝ)
    (hYpast : Measurable[OwnNoiseToolkit.realFiltration B.filtration (C.T+C.J.Lq)] Y)
    (window : Set Ω) (_hWindow : MeasurableSet window) (windowFailure : ℝ)
    (_hWindowMass : 1-windowFailure ≤ B.μ.real window)
    (_hYwindow : ∀ ω ∈ window, Y ω ∈ Icc (-R) R)
    (l : Fin N → ℝ) (c μ_Z gain ε : ℝ)
    (_hbudget : |read l c (branch.state 0)-μ_Z|+
      |(∑ i, l i*branch.tangent i)-gain| * R+
      curvature l C.P.activity.σ C.J.M E/2*R^2+readWeight l*nativeError C Umax ≤ ε),
    let u := queryInput u₀ E R Y
    let hum := queryInput_measurable u₀ E R Y hYpast
    let hu0 := fun ω i ↦ (hinput (observationWindow R (Y ω))
      (observationWindow_mem branch.radius_pos.le _) i).1
    let hu := fun ω i ↦ (hinput (observationWindow R (Y ω))
      (observationWindow_mem branch.radius_pos.le _) i).2
    let W := RandomVectorProgram.world C.P B q (Q.markLaw q hq hcap) clock
      C.D.U_pos.le C.J.Lq (show 0 < (C.T : ℝ) from C.T_pos) hTK
      initial u hum hUmax hu0 hu
    let E_native := experimentWorld C.P B hB H W
    ∃ S : Set Ω, MeasurableSet S ∧
      1-C.price q-windowFailure ≤ B.μ.real S ∧
      ∀ ω ∈ S, E_native.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t ∈ Icc (0 : ℝ) C.T, ∀ i j,
          |mindRelation ((E_native.supportHistory ω).state t) i j-
            learnedMatrix C.P Q d C.D.U t i j| ≤ C.delta) ∧
        (∀ t ∈ Icc (0 : ℝ) (C.T+C.J.Lq+C.J.H), ∀ i,
          0 ≤ mindActivity ((E_native.supportHistory ω).state t) i ∧
            mindActivity ((E_native.supportHistory ω).state t) i ≤ C.J.X) ∧
        |read l c (fun i ↦ mindActivity ((E_native.supportHistory ω).state
          (C.T+C.J.Lq+C.J.H)) i)-(μ_Z+gain*Y ω)| ≤ ε

theorem nativeSufficiency (Q : Generator (Fin N)) (hir : Q.Irreducible)
    (d : Fin N → ℝ) (hd : d ᵥ* Q.Q = 0) (hds : ∑ i, d i = 1)
    (hdpos : ∀ i, 0 < d i) (q : ℝ≥0) (hq : 0 < (q : ℝ))
    (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i) (C : TrainingRead Q d) (Umax : ℝ)
    (hclosed : learnedCeiling C.P Q d C.D.U + C.delta +
      C.P.m * (C.J.Lq + C.J.H) * PageReductions.Query.force (flat (N := N) C.P)
        Umax C.J.X C.J.K1 + C.J.bw < C.J.K1) :
    NativeSufficiency (Ω := Ω) Q d q hq hcap C Umax := by
  intro B hB H clock Kclock hTK hhor initial u₀ E R hUmax branch hinput
    Y hYpast window hWindow windowFailure hWindowMass hYwindow l c μ_Z gain ε hbudget
  exact native_sufficient_window_event B hB H Q hir d hd hds hdpos q hq hcap clock
    C Kclock hTK hhor initial u₀ E R Umax hUmax branch hinput hclosed
    Y hYpast window hWindow windowFailure hWindowMass hYwindow l c μ_Z gain ε hbudget

end
end MindFormal.A617Judgment.Innovation
