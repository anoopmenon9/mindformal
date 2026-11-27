import MindFormal.Run.A695GamesRoles.TradeStitch
import MindFormal.Run.A695GamesRoles.TradeAccounting
import MindFormal.Run.A674GeneralNoise.Geometry
import MindFormal.Tools.SequentialEvents

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A595Trade A678NativeRoles
open CountableScopeRepair.CompleteProjection
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J X Bundle : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [Finite J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : Protocol (Ω := Ω) (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (X := X))

/-- A finite predictable holdings instrument on the actual native record.
These fields specify the traded bundles and their past-measurable times;
they supply no stochastic-integral identity, price, or successful act. A final
unchanged holding may be inserted to assess the account exactly at H. -/
structure NativeTradePlan (a : A) (ell : Bundle → Fin (N a) × Fin (n a) × V a → ℝ)
    (H : ℝ≥0) (m : ℕ) where
  holdings : OfferRecord A N n V Λ Unit → ℕ → Bundle
  cuts : OfferRecord A N n V Λ Unit → ℕ → ℝ≥0
  bounded : ∀ ω j, j ≤ m → cuts (actualRecord E p ω) j ≤ H
  ordered : ∀ ω j, j < m → cuts (actualRecord E p ω) j ≤ cuts (actualRecord E p ω) (j+1)
  endpoint : ∀ ω, cuts (actualRecord E p ω) m = H
  stopping : ∀ j, j ≤ m → IsStoppingTime ℱ (fun ω ↦
    (cuts (actualRecord E p ω) j : WithTop ℝ≥0))
  known : ∀ j, j < m → ∀ c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a),
    KnownAtStop (ℱ := ℱ) (fun ω ↦ (cuts (actualRecord E p ω) j : WithTop ℝ≥0))
      (fun ω ↦ valueCoefficients (ell (holdings (actualRecord E p ω) j)) c -
        valueCoefficients (ell (holdings (actualRecord E p ω) 0)) c)

namespace NativeTradePlan
variable {E p} {a : A} {ell : Bundle → Fin (N a) × Fin (n a) × V a → ℝ}
  {H : ℝ≥0} {m : ℕ} (D : NativeTradePlan E p a ell H m)

def left (i : Fin m × CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (ω : Ω) : ℝ≥0 :=
  D.cuts (actualRecord E p ω) i.1

def right (i : Fin m × CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (ω : Ω) : ℝ≥0 :=
  D.cuts (actualRecord E p ω) (i.1+1)

def coefficient (i : Fin m × CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (ω : Ω) : ℝ :=
  valueCoefficients (ell (D.holdings (actualRecord E p ω) i.1)) i.2 -
    valueCoefficients (ell (D.holdings (actualRecord E p ω) 0)) i.2

def basis (c d : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) : ℝ := if d=c then 1 else 0

def component (i : Fin m × CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) := innovation E a (basis i.2)

def componentLoading (i : Fin m × CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) := loading E a (basis i.2)

omit [Finite J] in
theorem basis_innovation (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (t : ℝ≥0) (ω : Ω) : innovation E a (basis c) t ω = coordinateInnovation E a c t ω := by
  unfold innovation basis
  rw [Finset.sum_eq_single c]
  · rw [ite_eq_left rfl,one_mul]
  · intro d _ hdc
    rw [ite_eq_right hdc,zero_mul]
  · simp

def noise (ω : Ω) : ℝ := tradeRemainder D.left D.right D.coefficient (component (E := E)) ω

/-- The entire original-source bracket, including all cross terms among
kinds and contents. No diagonal replacement or new Gaussian source. -/
def energy (ω : Ω) : ℝ≥0∞ := CountableScopeRepair.OriginalWindows.bracket H
  (tradeLoading D.left D.right D.coefficient (componentLoading (E := E))) ω

def gain (ω : Ω) : ℝ :=
  read E a (valueCoefficients (ell (D.holdings (actualRecord E p ω) m))) H ω -
    read E a (valueCoefficients (ell (D.holdings (actualRecord E p ω) 0))) H ω

def instant (ω : Ω) : ℝ := ∑ j ∈ Finset.range m,
  (read E a (valueCoefficients (ell (D.holdings (actualRecord E p ω) (j+1))))
      (D.cuts (actualRecord E p ω) (j+1)) ω -
    read E a (valueCoefficients (ell (D.holdings (actualRecord E p ω) j)))
      (D.cuts (actualRecord E p ω) (j+1)) ω)

def drift (ω : Ω) : ℝ := ∑ j ∈ Finset.range m,
  ((finitePart E a (valueCoefficients (ell (D.holdings (actualRecord E p ω) j))) H
      (D.cuts (actualRecord E p ω) (j+1)) ω -
    finitePart E a (valueCoefficients (ell (D.holdings (actualRecord E p ω) j))) H
      (D.cuts (actualRecord E p ω) j) ω) -
  (finitePart E a (valueCoefficients (ell (D.holdings (actualRecord E p ω) 0))) H
      (D.cuts (actualRecord E p ω) (j+1)) ω -
    finitePart E a (valueCoefficients (ell (D.holdings (actualRecord E p ω) 0))) H
      (D.cuts (actualRecord E p ω) j) ω))

omit [Finite J] in
theorem noise_expansion (ω : Ω) : D.noise ω = ∑ j ∈ Finset.range m,
  ((innovation E a (valueCoefficients (ell (D.holdings (actualRecord E p ω) j)))
      (D.cuts (actualRecord E p ω) (j+1)) ω -
    innovation E a (valueCoefficients (ell (D.holdings (actualRecord E p ω) j)))
      (D.cuts (actualRecord E p ω) j) ω) -
  (innovation E a (valueCoefficients (ell (D.holdings (actualRecord E p ω) 0)))
      (D.cuts (actualRecord E p ω) (j+1)) ω -
    innovation E a (valueCoefficients (ell (D.holdings (actualRecord E p ω) 0)))
      (D.cuts (actualRecord E p ω) j) ω)) := by
  unfold noise tradeRemainder
  rw [Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp only [left,right,coefficient,component,basis_innovation]
  unfold innovation
  simp_rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  ring

omit [Finite J] in
theorem accounting (ω : Ω) : D.gain ω = D.instant ω + D.drift ω + D.noise ω := by
  rw [D.noise_expansion]
  have h := native_trade_accounting E p a ell D.holdings D.cuts H m ω (D.bounded ω)
  dsimp only at h
  simpa only [gain,instant,drift,D.endpoint ω] using h

theorem tail {b V : ℝ} (hV : 0 ≤ V) (hb : 0 < b) :
    μ.real {ω | b ≤ |D.noise ω| ∧ D.energy ω ≤ ENNReal.ofReal V} ≤ CountableScopeRepair.rowPrice b V := by
  exact tradeRemainder_tail
    (fun i k ↦ window E a (basis i.2) H k)
    (fun i ↦ window_covers E a (basis i.2) H)
    D.left D.right
    (fun i ↦ D.stopping i.1 (Nat.le_of_lt i.1.isLt))
    (fun i ↦ D.stopping (i.1+1) (Nat.succ_le_of_lt i.1.isLt))
    (fun i ω ↦ D.ordered ω i.1 i.1.isLt)
    (fun i ω ↦ D.bounded ω (i.1+1) (Nat.succ_le_of_lt i.1.isLt))
    D.coefficient (fun i ↦ D.known i.1 i.1.isLt i.2) hV hb

end NativeTradePlan

set_option maxHeartbeats 800000 in
-- Expands the finite native instrument and its common probability event.
/-- W1.4's common finite sign certificate on the actual complete native
encounter. The cap contains all supplied simultaneous trade, drift, bracket,
comparison and route conditions. Each failure is paid once. A zero bracket
has price zero. Gain/loss implications use each person's own units. -/
theorem native_trade_signed_bounds {K : Type*} [Fintype K]
    (member : K → A)
    (ell : (k : K) → Bundle → Fin (N (member k)) × Fin (n (member k)) × V (member k) → ℝ)
    (H : ℝ≥0) (m : K → ℕ)
    (D : (k : K) → NativeTradePlan E p (member k) (ell k) H (m k))
    (Γlo Γhi Dlo Dhi b variance : K → ℝ)
    (hb : ∀ k, 0 < b k) (hV : ∀ k, 0 ≤ variance k)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {failure : ℝ}
    (mass : 1-failure ≤ μ.real enclosure)
    (hΓ : ∀ ω ∈ enclosure, ∀ k, Γlo k ≤ (D k).instant ω ∧ (D k).instant ω ≤ Γhi k)
    (hD : ∀ ω ∈ enclosure, ∀ k, Dlo k ≤ (D k).drift ω ∧ (D k).drift ω ≤ Dhi k)
    (energy : ∀ ω ∈ enclosure, ∀ k, (D k).energy ω ≤ ENNReal.ofReal (variance k)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1-min 1 (failure+∑ k, CountableScopeRepair.rowPrice (b k) (variance k)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ k,
        (Γlo k+Dlo k-b k ≤ (D k).gain ω ∧ (D k).gain ω ≤ Γhi k+Dhi k+b k) ∧
        (0 < Γlo k+Dlo k-b k → 0 < (D k).gain ω) ∧
        (Γhi k+Dhi k+b k < 0 → (D k).gain ω < 0) := by
  obtain ⟨good,hgm,hge,hgood,hp⟩ := finite_certificate_event μ enclosure hm mass
    (fun k ↦ {ω | b k ≤ |(D k).noise ω| ∧ (D k).energy ω ≤ ENNReal.ofReal (variance k)})
    (fun k ↦ CountableScopeRepair.rowPrice (b k) (variance k)) (fun k ↦ (D k).tail (hV k) (hb k))
    (Filter.Eventually.of_forall fun _ ↦ True.intro)
  refine ⟨good,hgm,hge,hp,fun ω hω k ↦ ?_⟩
  have hn : |(D k).noise ω| < b k := lt_of_not_ge fun hn ↦
    (hgood ω hω).2 k ⟨hn,energy ω (hge hω) k⟩
  have hlo := (abs_lt.mp hn).1
  have hhi := (abs_lt.mp hn).2
  have hacc := (D k).accounting ω
  have hg := hΓ ω (hge hω) k
  have hd := hD ω (hge hω) k
  constructor
  · constructor <;> linarith
  · constructor <;> intro h <;> linarith

end
end MindFormal.A695GamesRoles
