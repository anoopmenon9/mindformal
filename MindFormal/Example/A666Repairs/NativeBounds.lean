import MindFormal.Example.A666Repairs.NativeReads

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A666Repairs
noncomputable section
open Set MeasureTheory ProbabilityTheory A641Practice A641Practice.Symmetric
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

/-- An enclosure of the actual physical arrays and native records.
There is no cap in the equation. Each original writer keeps its own
innovation; native focus, output, and delayed primary returns are observed. -/
def PhysicalCertificate (P : NativeD13 Ω) (changed : Bool) (ω : Ω) : Prop :=
  (∀ t∈Icc (0:ℝ) duration, ∀ i,
    mindActivity (P.state ω t) i∈Icc (0:ℝ) (1001/1000) ∧
    mindTrace (P.state ω t) i ()∈Icc (0:ℝ) (1001/1000)) ∧
  (∀ t∈Icc (0:ℝ) duration, ∀ i j, |mindRelation (P.state ω t) i j| < 1/1000) ∧
  (∀ t∈Icc (0:ℝ) duration, ∀ i b, |mindValue (P.state ω t) i b ()| < 1/1000) ∧
  (∀ t∈Icc (0:ℝ) duration, ∀ c, |P.driver ω t.toNNReal c| ≤ allowance) ∧
  P.event ω horizon false 0=some (0,3) ∧
  P.event ω horizon true 0=some (0,3) ∧
  P.event ω horizon false 1=some (duration,3) ∧
  (∀ m : ℕ, m ≤ 3 → P.event ω horizon true m=some ((m:ℝ)*(duration/3),3)) ∧
  (changed=true → ∃ t∈Ioo (0:ℝ) (3*duration/4),
    (1/10+duration/100:ℝ) < mindActivity (P.state ω t) 0) ∧
  P.input ω (duration/8)=received changed (Sum.inr ()) ∧
  P.input ω (duration/3)=received changed (Sum.inl 3)

variable (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (noise : ℝ) (hn : 0 < noise) (changed first : Bool)
local notation "E" => experiment B hB noise hn changed Preparation.horizon
local notation "P" => nativePreparation B hB noise hn changed first Preparation.horizon

theorem event_three (ω : Ω) (K : ℝ≥0) (c : Bool) (k : ℕ) (t : ℝ)
    (he : ((((E).supportHistory ω).native K c).search k).event=some (t,3)) :
    (P).event ω K c k=some (t,3) := by
  change semanticEvent first _=some (t,3)
  rw [he]
  cases first <;> norm_num [semanticEvent,encoding,exchange,Equiv.swap_apply_def]

theorem physical_certificate (ω : Ω) (C : RunCertificate ((E).supportHistory ω) noise changed) :
    PhysicalCertificate (P) changed ω := by
  let G := (E).supportHistory ω
  refine ⟨?_,?_,?_,?_,event_three B hB noise hn changed first ω horizon false 0 0 C.2.1,
    event_three B hB noise hn changed first ω horizon true 0 0 C.2.2.1,
    event_three B hB noise hn changed first ω horizon false 1 duration C.2.2.2.1,
    ?_,?_,?_,?_⟩
  · intro t ht i
    exact ⟨C.1.activity t ht (encoding first i),C.1.trace t ht (encoding first i)⟩
  · intro t ht i j
    have hh := norm_le_pi_norm (Preparation.relationBank (G.state t))
      (encoding first i,encoding first j)
    exact (show |mindRelation ((P).state ω t) i j| ≤ ‖Preparation.relationBank (G.state t)‖ from
      hh).trans_lt (C.1.relation t ht)
  · intro t ht i b
    have hh := norm_le_pi_norm (Preparation.valueBank (G.state t)) (encoding first i,b)
    exact (show |mindValue ((P).state ω t) i b ()| ≤ ‖Preparation.valueBank (G.state t)‖ from
      hh).trans_lt (C.1.value t ht)
  · intro t ht c
    exact C.1.noise t ht (Relabel.coordinate (encoding first) c)
  · intro m hm
    exact event_three B hB noise hn changed first ω horizon true m _ (C.2.2.2.2.1 m hm)
  · intro hc
    obtain ⟨t,ht,hh⟩ := C.2.2.2.2.2.1 hc
    refine ⟨t,ht,?_⟩
    cases first <;> simpa [nativePreparation,NativeD13.state,semanticState,
      encoding,exchange,Equiv.swap_apply_def,Relabel.activity] using hh
  · change semanticInput first (G.input (duration/8))=_
    rw [C.2.2.2.2.2.2.1]
    cases first <;> funext i <;> fin_cases i <;>
      simp [semanticInput,encoding,exchange,Equiv.swap_apply_def,received]
  · change semanticInput first (G.input (duration/3))=_
    rw [C.2.2.2.2.2.2.2]
    cases first <;> funext i <;> fin_cases i <;>
      simp [semanticInput,encoding,exchange,Equiv.swap_apply_def,received]

/-- The causal world reads the strict past of its OWN actual action
record, with every branch and the fixed positive return delay retained. -/
def PhysicalReturns (R : NativeD13 Ω) (changed : Bool) (H : ℝ≥0) : Prop :=
  ∀ᵐ ω ∂ R.ground.μ, ∀ t∈Icc (0:ℝ) (H:ℝ), ∃ h : FiniteActionHistory (Fin 6),
    (∀ k, h.val k=R.slot ω H false k) ∧ ChronologicalHistory h ∧
      R.input ω t=returned changed (t,actionPast t h)

theorem physical_returns_at (K : ℝ≥0) :
    PhysicalReturns (nativePreparation B hB noise hn changed first K) changed K := by
  let F := experiment B hB noise hn changed K
  filter_upwards [physicalBrownian_good_ae F.own.data.toPhysicalNoiseData] with ω hg t ht
  exact native_returns B hB noise hn changed first K ω hg ht

theorem physical_returns : PhysicalReturns (P) changed Preparation.horizon :=
  physical_returns_at B hB noise hn changed first Preparation.horizon

/-- Full RD2 finite pair: both physically different admitted D13
preparations, exact baseline law, one fixed physical probe and its
selective changed/control bounds. All native validity is constructed. -/
def PairClaim (upper p : ℝ) : Prop :=
  ∃ noise, ∃ hn : 0 < noise, noise < upper ∧
    (∀ changed first H, (nativePreparation B hB noise hn changed first H).Valid H) ∧
    (∀ changed H, (nativePreparation B hB noise hn changed true H).entering ≠
      (nativePreparation B hB noise hn changed false H).entering) ∧
    (∀ H K ω, (nativePreparation B hB noise hn false true H).baselineAt K ω=
      (nativePreparation B hB noise hn false false H).baselineAt K ω) ∧
    (∀ H K, (nativePreparation B hB noise hn false true H).baselineLaw K=
      (nativePreparation B hB noise hn false false H).baselineLaw K) ∧
    1-p ≤ B.μ.real ((nativePreparation B hB noise hn true true Preparation.horizon).answered
      semanticProbe (1/10) (duration/100) horizon) ∧
    B.μ.real ((nativePreparation B hB noise hn true false Preparation.horizon).understood
      semanticProbe (1/10) (duration/100) horizon) ≤ p ∧
    (∀ first, B.μ.real ((nativePreparation B hB noise hn false first Preparation.horizon).understood
      semanticProbe (1/10) (duration/100) horizon) ≤ p) ∧
    (∀ changed first, PhysicalReturns
      (nativePreparation B hB noise hn changed first Preparation.horizon) changed Preparation.horizon) ∧
    (∀ changed, ∃ good : Set Ω, MeasurableSet good ∧ 1-p ≤ B.μ.real good ∧
      ∀ ω∈good, ∀ first, PhysicalCertificate
        (nativePreparation B hB noise hn changed first Preparation.horizon) changed ω)

theorem finite_native_pair {upper p : ℝ} (hu : 0 < upper) (hp : 0 < p) :
    PairClaim B hB upper p := by
  obtain ⟨noise,hn,hu,_,hhi,hlo,hcontrol,hcert⟩ := finite_pair B hB hu hp
  refine ⟨noise,hn,hu,native_valid B hB noise hn,
    preparations_distinct B hB noise hn,physical_baseline_equal B hB noise hn,
    physical_law_equal B hB noise hn,?_,?_,?_,physical_returns B hB noise hn,?_⟩
  · simpa only [native_answered] using hhi
  · simpa only [native_understood] using hlo
  · intro first
    simpa only [native_understood] using hcontrol first
  · intro changed
    obtain ⟨good,hm,hp,hg⟩ := hcert changed
    exact ⟨good,hm,hp,fun ω hω first ↦ physical_certificate B hB noise hn changed first ω (hg ω hω)⟩

end
end MindFormal.A666Repairs
