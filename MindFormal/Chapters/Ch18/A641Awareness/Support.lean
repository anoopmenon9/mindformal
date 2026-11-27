import MindTag
import MindFormal.Run.A641Awareness.SupportAlgebra
import MindFormal.Run.A641Awareness.Directions

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {C : Type*} [Fintype C]

/-- P: any complete nonnegative transformed support vector and the
admitted activity parameters. H: a positive awareness bar. C: AS1.3's
exact rival-load ratio below the cap and impossibility at or above it. -/
@[clause "23.6" 42]
theorem result_23_6_42_L645 (P : ActivityParameters) (J : C → ℝ)
    (hJ : ∀ i,0 ≤ J i) {bar : ℝ} (hb : 0 < bar) (i : C) :
    (bar < 1-P.g → (bar ≤ normalizedTarget P.σ P.g J i ↔
      ((bar+P.g)/(1-bar-P.g))*(pool P.σ J-J i) ≤ J i)) ∧
    (1-P.g ≤ bar → ¬bar ≤ normalizedTarget P.σ P.g J i) :=
  rival_price P J hJ hb i

/-- P: the complete transformed pool at an actual state. H: positive
bar and admitted signs. C: AS1.5's exact integer target-count ceiling,
including the empty set and high-bar cases; it concerns target support. -/
@[clause "23.6" 50]
theorem result_23_6_50_L645 (P : ActivityParameters) (J : C → ℝ)
    (hJ : ∀ i,0 ≤ J i) {bar : ℝ} (hb : 0 < bar) :
    (Finset.univ.filter (fun i ↦ bar ≤ normalizedTarget P.σ P.g J i)).card ≤
      min (Fintype.card C) (Nat.ceil (1/(bar+P.g))-1) :=
  target_count P J hJ hb

/-- P: a full raw input with all incoming links. H: only the declared
receiver/sender link is perturbed. C: its exact signed raw-input change. -/
@[clause "23.6" 65]
theorem result_23_6_65_L645 [DecidableEq C] (e R x : C → ℝ)
    (W : C → C → ℝ) (i j : C) (δ : ℝ) :
    rawInput e R (fun a b ↦ W a b+if a=i ∧ b=j then δ else 0) x i-
      rawInput e R W x i=x j*δ := relation_raw_change e R x W i j δ

/-- P: every complete receiver row. H: a single sender activity changes.
C: each receiver pays its own signed link times the activity increment. -/
@[clause "23.6" 66]
theorem result_23_6_66_L645 [DecidableEq C] (e R x : C → ℝ)
    (W : C → C → ℝ) (j : C) (δ : ℝ) :
    ∀ i,rawInput e R W (fun a ↦ x a+if a=j then δ else 0) i-
      rawInput e R W x i=W i j*δ := sender_raw_change e R x W j δ

/-- P: matched complete supports and background. H: only the offset
increases. C: every target weakly decreases through both clipped branches. -/
@[clause "23.6" 67]
theorem result_23_6_67_L645 (σ : ℝ) (J : C → ℝ) {g g' : ℝ}
    (hg : g ≤ g') (i : C) :
    normalizedTarget σ g' J i ≤ normalizedTarget σ g J i :=
  offset_target_antitone σ J hg i

/-- P: the two declared zero-innovation activity references. H: common
positive rate, ordered entering activities and integrable ordered complete
targets throughout the interval. C: the activities have the same order. -/
@[clause "23.6" 68]
theorem result_23_6_68_L645 {ν x x' t : ℝ} {T T' : ℝ → ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) (hx : x ≤ x')
    (hT : IntervalIntegrable T volume 0 t) (hT' : IntervalIntegrable T' volume 0 t)
    (hle : ∀ s ∈ Icc 0 t,T s ≤ T' s) : expConv ν x T t ≤ expConv ν x' T' t :=
  target_history_order hν ht hx hT hT' hle

/-- P: the complete current pool at a positive awareness bar.
H: admitted activity signs and nonnegative transformed support. C: all
three drift signs are exactly the signs of AS1.1's full support excess. -/
@[clause "23.6" 69]
theorem result_23_6_69_L645 (P : ActivityParameters) (J : C → ℝ)
    (hJ : ∀ i,0 ≤ J i) {bar : ℝ} (hb : 0 < bar) (i : C) :
    (0 < P.ν*(normalizedTarget P.σ P.g J i-bar) ↔
      0 < SupportRead.excess P.σ P.g J bar i) ∧
    (P.ν*(normalizedTarget P.σ P.g J i-bar)=0 ↔
      SupportRead.excess P.σ P.g J bar i=0) ∧
    (P.ν*(normalizedTarget P.σ P.g J i-bar)<0 ↔
      SupportRead.excess P.σ P.g J bar i<0) := support_drift_sign P J hJ hb i

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]
  (I : EquationInstance N n T Λ J) (H : InstanceAdmission I)

include H

/-- P: any admitted primitive and its complete state, returned input and
binary focus. H: a same-state increase only of the own sensed input.
C: own drive and full-pool target weakly increase, with every rival retained. -/
@[clause "23.6" 43]
theorem result_23_6_43_L645 (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (hu : 0 ≤ u) (hq : ∀ j,q j ∈ ({0,1}:Set ℝ)) (i : Fin N)
    {u' : ℝ} (hinc : u i ≤ u') :
    I.drive (u i) (q i) (mindValue s i) ≤ I.drive u' (q i) (mindValue s i) ∧
    normalizedTarget I.activity.σ I.activity.g (assembledInputs I.drift u q s) i ≤
      normalizedTarget I.activity.σ I.activity.g
        (assembledInputs I.drift (Function.update u i u') q s) i :=
  input_target_direction I H u q s hu hq i hinc

/-- P: every value element at every horizon of an admitted primitive.
H: fixed nonnegative input, binary focus and coordinatewise larger value
magnitudes. C: drive weakly increases and remains zero at zero input/focus. -/
@[clause "23.6" 44]
theorem result_23_6_44_L645 {u q : ℝ} (hu : 0 ≤ u)
    (hq : q ∈ ({0,1}:Set ℝ)) (v w : Fin n → T → ℝ)
    (hmag : ∀ b t,|v b t| ≤ |w b t|) :
    I.drive u q v ≤ I.drive u q w ∧ I.drive 0 0 w=0 :=
  ⟨value_magnitude_direction I H hu hq v w hmag,H.drive_zero w⟩

/-- P: the original signed II bracket, at fixed other arguments.
H: all residual magnitudes weakly increase. C: gain weakly increases;
the full signed writer change retains the original bracket's sign. -/
@[clause "23.6" 45]
theorem result_23_6_45_L645 (z z' : T → Fin n → ℝ)
    (hz : ∀ a b,|z a b| ≤ |z' a b|) (factor : ℝ) :
    I.gain (fun a b ↦ |z a b|) ≤ I.gain (fun a b ↦ |z' a b|) ∧
    (I.gain (fun a b ↦ |z' a b|)*factor-I.gain (fun a b ↦ |z a b|)*factor =
      (I.gain (fun a b ↦ |z' a b|)-I.gain (fun a b ↦ |z a b|))*factor) :=
  gain_magnitude_direction I H z z' hz factor

omit H

omit [Fintype T] [Fintype J] in
/-- P: the full nonlinear vector III writer with every kind and horizon.
H: only the element rates change at a matched state. C: the exact signed
rate scaling retains presence, delivery and the entire residual vector. -/
@[clause "23.6" 46]
theorem result_23_6_46_L645 (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (rates : Fin n → ℝ) (i : Fin N) (b : Fin n) (a : T) :
    assembledDrift {I.drift with η:=rates} u q s (.inr (.inr (.inl (i,b,a))))-
      assembledDrift I.drift u q s (.inr (.inr (.inl (i,b,a))))=
      (rates b-I.η b)*I.presence (mindTrace s i)*
        I.response (assembledResidual I.drift u s a) b :=
  value_rate_direction I u q s rates i b a

omit [Fintype T] [Fintype J] in
/-- P: both original II writers and the complete self-including relation
row. H: only beta changes at the same state. C: its signed direction is
the printed prediction-versus-binding bracket, with gain retained. -/
@[clause "23.6" 47]
theorem result_23_6_47_L645 (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (β' : ℝ) (i j : Fin N) :
    assembledDrift {I.drift with β:=β'} u q s (.inl (i,j))-
      assembledDrift I.drift u q s (.inl (i,j))=
      (β'-I.β)*(mindActivity s i*(I.presence (mindTrace s j)-mindRelation s i j)-
        I.presence (mindTrace s j)*(I.drive (u i) (q i) (mindValue s i)-
          ∑ l,mindRelation s i l*mindActivity s l))*
        I.gain (fun a b ↦ |assembledResidual I.drift u s a b|) :=
  beta_direction I u q s β' i j

end
end MindFormal.A641Awareness
