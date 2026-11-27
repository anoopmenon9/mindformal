import MindFormal.Run.A617Transaction.SourceWindow
set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A595Trade
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

def sourceValue {K m : ℕ} {T L : Type*} [Fintype T] [Fintype L]
    (ell : Fin m → T → ℝ) (s : MindState (Fin K) m T L) (i : Fin K) : ℝ :=
  ∑ d,∑ τ,ell d τ*mindValue s i d τ

/-- All S4--S6 hypotheses are stated before the report conclusion.
The bias is an ordinary initial relation; I supplies the targets and III
the value read. Qualification and all rivals are checked at the literal
carried release, and every earlier nonempty native record precedes entry. -/
structure SourceReadControl
    (r : ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : ℝ≥0) (a : Fin N) (index : ℕ) (seen imagined : Fin (M a))
    (entry deadline ell ν P Z δ d0 dT bx dR : ℝ) (θ : Ω → ℝ) (bad : Set Ω) where
  native : Ω → PhysicalGlobalData (M a) (n a) (V a) (Λ a)
  queryStart : ℝ
  queryStart_nonnegative : 0 ≤ queryStart
  state : ∀ ω, ω ∉ bad → ∀ t ∈ Icc 0 (queryStart+ell),
    (native ω).state t=r.path a t.toNNReal ω
  biasReceiver : Fin (M a)
  biasContext : Fin (M a)
  bias : ∀ ω, θ ω=mindRelation (r.path a 0 ω) biasReceiver biasContext
  weights : Fin (n a) → V a → ℝ
  distinct : seen≠imagined
  rate : ∀ ω, (native ω).data.activity.ν=ν
  rate_pos : 0 < ν
  elapsed : 0 < ell
  pool : 0 < P
  noise_nonneg : 0 ≤ bx
  J0 : ℝ
  KS : ℝ
  KI : ℝ
  wS : ℝ
  wI : ℝ
  others : ℝ
  σ : ℝ
  seen_gain : 0 < KS
  imagined_gain : 0 < KI
  referenceContrast : Z=KS*wS-KI*wI
  referencePool : P=σ+2*J0+KS*wS+KI*wI+others
  positiveS : ∀ ω, ω ∉ bad → 0 < J0+KS*wS-θ ω/2
  positiveI : ∀ ω, ω ∉ bad → 0 < J0+KI*wI+θ ω/2
  initial : ∀ ω, ω ∉ bad →
    |mindActivity ((native ω).state queryStart) seen-mindActivity ((native ω).state queryStart) imagined| ≤ d0
  targets : ∀ ω, ω ∉ bad → ∀ t ∈ Icc 0 ell,
    |(native ω).target seen (queryStart+t)-((J0+KS*wS-θ ω/2)/P-(native ω).data.activity.g)| ≤ dT ∧
    |(native ω).target imagined (queryStart+t)-((J0+KI*wI+θ ω/2)/P-(native ω).data.activity.g)| ≤ dT
  innovations : ∀ ω, ω ∉ bad → ∀ t ∈ Icc 0 (queryStart+ell),
    |(native ω).driver t.toNNReal (.inr (.inl seen))| ≤ bx ∧
    |(native ω).driver t.toNNReal (.inr (.inl imagined))| ≤ bx
  values : ∀ ω, ω ∉ bad →
    |sourceValue weights ((native ω).state (queryStart+ell)) seen-sourceValue weights ((native ω).state (queryStart+ell)) imagined| ≤ dR
  budget : Real.exp (-ν*ell)*d0+2*dT*(1-Real.exp (-ν*ell))+8*bx+dR ≤
    ((1-Real.exp (-ν*ell))/P)*δ
  release : ∀ ω, ω ∉ bad → r.nativeRelease H ω a false index=queryStart+ell
  enters : entry ≤ queryStart+ell
  exits : queryStart+ell ≤ deadline
  horizon : queryStart+ell ≤ H
  qualifies : ∀ ω, ω ∉ bad →
    0 ≤ r.nativeGuard H ω a false (queryStart+ell) seen ∧ 0 ≤ r.nativeGuard H ω a false (queryStart+ell) imagined
  rivals : ∀ ω, ω ∉ bad → ∀ i, i≠seen → i≠imagined → r.nativeGuard H ω a false (queryStart+ell) i < 0
  score : ∀ ω, ω ∉ bad → ∀ i,
    r.nativeScore H ω a false (queryStart+ell) i=mindActivity ((native ω).state (queryStart+ell)) i+
      sourceValue weights ((native ω).state (queryStart+ell)) i
  earlier : ∀ ω, ω ∉ bad → ∀ k, k < index → ((r.records H ω a false).val.val k).2 ≠ Sum.inr () →
    ((r.records H ω a false).val.val k).1 < entry

omit [IsProbabilityMeasure μ] in
theorem SourceReadControl.coupling
    {r : ObservedContinuation μ ℱ (Fin N) M n V Λ J}
    {H : ℝ≥0} {a : Fin N} {index : ℕ} {seen imagined : Fin (M a)}
    {entry deadline ell ν P Z δ d0 dT bx dR : ℝ} {θ : Ω → ℝ} {bad : Set Ω}
    (C : SourceReadControl r H a index seen imagined entry deadline ell ν P Z δ d0 dT bx dR θ bad)
    {ω : Ω} (hω : ω ∉ bad) :
    BinaryReleaseCoupling r H a index seen imagined entry deadline
      (((1-Real.exp (-ν*ell))/P)*δ) (fun ω ↦ ((1-Real.exp (-ν*ell))/P)*(Z-θ ω)) ω := by
  have he := source_native_window_error (S := C.queryStart) (P := P) (Z := Z) (θ := θ ω)
    (C.native ω) seen imagined C.queryStart_nonnegative C.elapsed.le C.noise_nonneg
    (C.initial ω hω) ((C.J0+C.KS*C.wS-θ ω/2)/P-(C.native ω).data.activity.g)
    ((C.J0+C.KI*C.wI+θ ω/2)/P-(C.native ω).data.activity.g)
    (by simp only [C.referenceContrast]; ring) (C.targets ω hω) (C.innovations ω hω)
    (sourceValue C.weights ((C.native ω).state (C.queryStart+ell)) seen)
    (sourceValue C.weights ((C.native ω).state (C.queryStart+ell)) imagined) (C.values ω hω)
  rw [C.rate] at he
  refine ⟨C.distinct,?_,?_,?_,?_,?_,?_,?_,C.earlier ω hω⟩
  all_goals rw [C.release ω hω]
  · exact C.enters
  · exact C.exits
  · exact C.horizon
  · exact (C.qualifies ω hω).1
  · exact (C.qualifies ω hω).2
  · exact C.rivals ω hω
  · simpa only [C.score ω hω] using he.trans C.budget

end
end MindFormal.A617Transaction
