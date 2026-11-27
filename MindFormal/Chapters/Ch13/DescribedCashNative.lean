import MindFormal.Chapters.Ch13.DescribedApplications
import MindFormal.Chapters.Ch13.DescribedMaximal
import MindFormal.Chapters.Ch13.DescribedGrid
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.DescribedChoice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

variable (E : StateExperiment Ω N n T Λ J) (M : ℕ)
    (endTime : ℝ≥0) (hend : endTime ≤ E.horizon)
    (H : Fin M → ℝ≥0) (cap : ℕ → ℝ≥0) (hcap0 : cap 0=0)
    (hcap : ∀ k : Fin M, cap k+H k ≤ endTime)
    (hstep : ∀ k : Fin M, cap k+H k ≤ cap (k+1))
    (R : ∀ k, Ω → FrozenReference E.mind.drift (H k))
    (A : Fin M → Set Ω) (hA : ∀ k, MeasurableSet (A k))
    (ε : Fin M → ℝ) (hε : ∀ k, 1-ε k ≤ E.ground.μ.real (A k))
    (d0 b L residual inputBill room : Fin M → ℝ)
    (range : Fin M → ℝ≥0) (hrange : ∀ k, 0 < range k)
    (hd0 : ∀ k, 0 ≤ d0 k) (hb : ∀ k, 0 < b k) (hL : ∀ k, 0 ≤ L k)
    (hresidual : ∀ k, 0 ≤ residual k) (hinputBill : ∀ k, 0 ≤ inputBill k)
    (hinitial : ∀ h : 0 < M, ∀ ω ∈ A ⟨0,h⟩,
      ‖(E.supportHistory ω).state 0-(R ⟨0,h⟩ ω).start.val‖ ≤ d0 ⟨0,h⟩)
    (hcarry : ∀ k : Fin M, ∀ hk : k.val+1 < M, ∀ ω ∈ A ⟨k.val+1,hk⟩,
      ∀ t : HorizonTime (H k),
      (queryCutValue E (k.val+1) ω : ℝ)=(queryCutValue E k ω : ℝ)+t →
      ∀ x : PhysicalState N n T Λ,
      ‖x.val-(R k ω).path t‖ ≤ errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
      ‖x.val-(R ⟨k.val+1,hk⟩ ω).start.val‖ ≤ d0 ⟨k.val+1,hk⟩)
    (m : Fin M → Ω → ℝ → ℝ)
    (hm : ∀ k, ∀ ω ∈ A k, IntervalIntegrable (m k ω) volume 0 (H k : ℝ))
    (hbudget : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      (∫ s in (0 : ℝ)..(t : ℝ),m k ω s) ≤ residual k+inputBill k)
    (hlocal : ∀ k, ∀ ω ∈ A k, ∀ hist, ChronologicalHistory hist →
      ∀ t : HorizonTime (H k), ∀ x : PhysicalState N n T Λ,
      ‖x.val-(R k ω).path t‖ ≤ room k → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) →
      ‖assembledDrift E.mind.drift
        (strictPastInput E.world.world ((queryCutValue E k ω : ℝ)+t) hist ω) q x.val-
        frozenForcing E.mind.drift (H k).coe_nonneg (R k ω).input (R k ω).mode (R k ω).path t‖ ≤
        L k*‖x.val-(R k ω).path t‖+m k ω t)
    (hgeometry : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      room k+‖(R k ω).path t-(R k ω).start.val‖+d0 k < range k)
    (G : Fin M → innovationIndex N n T → ℝ)
    (hV : ∀ k i, 0 < G k i)
    (hloading : ∀ k, ∀ ω ∈ A k,
      ∀ s0 : PhysicalState N n T Λ, ‖s0.val-(R k ω).start.val‖ ≤ d0 k →
      ∀ x : ℝ≥0 → PhysicalState N n T Λ,
      ∀ hist : ℝ≥0 → FiniteActionHistory (Fin N), (∀ s, ChronologicalHistory (hist s)) →
      ∀ q : ℝ≥0 → Fin N → ℝ, (∀ s i, q s i ∈ ({0,1} : Set ℝ)) → ∀ i,
      (∫⁻ s in Ioc 0 E.horizon,
        if (queryCutValue E k ω : WithTop ℝ≥0) < s ∧
          (s : WithTop ℝ≥0) ≤ (queryCutValue E k ω : WithTop ℝ≥0)+H k ∧
          ‖(x s).val-s0.val‖ ≤ range k
        then ∑ j, ‖E.mind.amplitude
          ((x s).val,strictPastInput E.world.world s (hist s) ω,q s) (innovationRow i) j‖ₑ^2
        else 0 ∂timeMeasure) ≤ ENNReal.ofReal (G k i))
    (hroom : ∀ k, errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) < room k)
    (LO : Fin M → ℝ) (hLO : ∀ k, 0 ≤ LO k)
    (hread : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k), ∀ x : PhysicalState N n T Λ,
      ‖x.val-(R k ω).path t‖ ≤ room k → ∀ i,
      |E.mind.reads.scores false x i-referenceScore E (R k ω) t i| ≤
        LO k*‖x.val-(R k ω).path t‖)

local notation "Es" k:max => errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)
local notation "Err" k:max => LO k * Es k
local notation "Qstage" k:max => min 1 (ε k+excursionBill (b k) (G k) (H k))

include E M endTime hend H cap hcap0 hcap hstep R A hA ε hε d0 b L residual inputBill room
  range hrange hd0 hb hL hresidual hinputBill hinitial hcarry m hm hbudget hlocal hgeometry G hV
  hloading hroom LO hLO hread

/- Every finite, possibly adaptive, catalogue is answered by the original
native race. Only answers outside the complete comparator's error band are
forced; answers within the band may take either binary value. -/
variable {C : Type*}
    (port : Fin M → Fin 2 ↪ Fin N) (cell : Fin M → C)
    (amount : Fin M → Ω → ℝ) (F : C → Ω → ℝ → ℝ) (Q : C → Ω → ℝ)
    (e : C → ℝ) (χ : Fin M → Ω → ℝ)
    (hχ : ∀ k ω, 0 < χ k ω)
    (hports : ∀ k i, E.mind.reads.outputs (port k i)=true)
    (hcontrast : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      referenceScore E (R k ω) t (port k 0)-referenceScore E (R k ω) t (port k 1)=
        χ k ω*(Q (cell k) ω-F (cell k) ω (amount k ω)))
    (hband : ∀ k, ∀ ω ∈ A k, 2*(LO k * errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)) ≤ χ k ω*e (cell k))
    (hdeadline : ∀ k, ∀ ω ∈ A k, E.mind.reads.actionBar ≤
      max (referenceScore E (R k ω) ⟨H k,by positivity,le_rfl⟩ (port k 0))
        (referenceScore E (R k ω) ⟨H k,by positivity,le_rfl⟩ (port k 1))-(LO k * errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)))
    (hoffmenu : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      ∀ i, i ≠ port k 0 → i ≠ port k 1 → E.mind.reads.outputs i=true →
        referenceScore E (R k ω) t i+(LO k * errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)) < E.mind.reads.actionBar)
    (heligible : ∀ k : Fin M, queryPause E k ≤ (H k : ℝ))

include port cell amount F Q e χ hχ hports hcontrast hband hdeadline hoffmenu heligible

theorem cash_binary_native :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (∑ k,Qstage k) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ k : Fin M, ω ∈ A k ∧
        (∀ t : HorizonTime (H k),
          ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ ≤ Es k ∧
          ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ < room k) ∧
        (∃ t ∈ Icc (queryCutValue E k ω : ℝ) ((queryCutValue E k ω : ℝ)+H k),
          ∃ j : Fin 2, E.supportRecord endTime false k ω=(t,Sum.inl (port k j))) ∧
        (F (cell k) ω (amount k ω) < Q (cell k) ω-e (cell k) →
          (E.supportRecord endTime false k ω).2=Sum.inl (port k 0)) ∧
        (Q (cell k) ω+e (cell k) < F (cell k) ω (amount k ω) →
          (E.supportRecord endTime false k ω).2=Sum.inl (port k 1)) := by
  classical
  let qual (k : Fin M) (ω : Ω) : Fin N :=
    if referenceScore E (R k ω) ⟨H k,by positivity,le_rfl⟩ (port k 0) ≤
      referenceScore E (R k ω) ⟨H k,by positivity,le_rfl⟩ (port k 1)
    then port k 1 else port k 0
  obtain ⟨good,hgm,hprob,hg⟩ := native_sequence E M endTime hend H cap hcap0 hcap hstep R A hA ε hε
    d0 b L residual inputBill room range hrange hd0 hb hL hresidual hinputBill hinitial hcarry
    m hm hbudget hlocal hgeometry G hV hloading hroom LO hLO hread
    (fun _ _ ↦ 0) (fun k _ ↦ H k) (fun _ _ ↦ le_rfl) (fun k _ ↦ (H k).coe_nonneg)
    (fun _ _ ↦ le_rfl) (fun k _ ↦ heligible k)
    (fun k _ ↦ Set.range (port k)) qual
    (by intro k ω _; dsimp [qual]; split_ifs <;> apply hports)
    (by intro k ω _ t _ ht; exact (not_lt_of_ge t.property.1 ht).elim)
    (by
      intro k ω ha
      dsimp [qual]
      split_ifs with hh
      · simpa only [max_eq_right hh] using hdeadline k ω ha
      · simpa only [max_eq_left (le_of_not_ge hh)] using hdeadline k ω ha)
    (by
      intro k ω ha t _ i hi ho hqi
      have hi0 : i ≠ port k 0 := fun hh ↦ hi ⟨0,hh.symm⟩
      have hi1 : i ≠ port k 1 := fun hh ↦ hi ⟨1,hh.symm⟩
      exact ((not_lt_of_ge hqi) (hoffmenu k ω ha t i hi0 hi1 ho)).elim)
  refine ⟨good,hgm,hprob,?_⟩
  intro ω hω k
  obtain ⟨ha,hpath,t,ht,w,⟨j,hj⟩,hev⟩ := hg ω hω k
  subst w
  have ht' : t ∈ Icc (queryCutValue E k ω : ℝ) ((queryCutValue E k ω : ℝ)+H k) := by
    simpa only [add_zero] using ht
  let u : HorizonTime (H k) := ⟨t-queryCutValue E k ω,by constructor <;> linarith [ht'.1,ht'.2]⟩
  have htime : (queryCutValue E k ω : ℝ)+(u : ℝ)=t := by dsimp [u]; ring
  have he' : E.supportRecord endTime false k ω=
      ((queryCutValue E k ω : ℝ)+u,Sum.inl (port k j)) := by rw [htime]; exact hev
  have herr := phase_score_error E (R k ω) (queryCutValue E k ω) ω (hLO k) hpath (hread k ω ha)
  have hgap (i : Fin 2) := native_reference_gap E endTime (H k) (queryCutValue E k ω) k ω
    (R k ω) ((LO k * errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k))) u (port k j) (port k i) he' (hports k i) (herr u)
  refine ⟨ha,hpath,⟨t,ht',j,hev⟩,?_,?_⟩
  · intro hl
    have hj0 : j=0 := by
      by_contra hn
      have hj1 : j=1 := by omega
      have hh := hgap 0
      rw [hj1,hcontrast k ω ha u] at hh
      have hmul := mul_lt_mul_of_pos_left (show e (cell k) < Q (cell k) ω-F (cell k) ω (amount k ω) by linarith) (hχ k ω)
      linarith [hband k ω ha]
    simpa only [hj0] using congrArg Prod.snd hev
  · intro hr
    have hj1 : j=1 := by
      by_contra hn
      have hj0 : j=0 := by omega
      have hh := hgap 1
      rw [hj0] at hh
      have hc := hcontrast k ω ha u
      have hmul := mul_lt_mul_of_pos_left (show e (cell k) < F (cell k) ω (amount k ω)-Q (cell k) ω by linarith) (hχ k ω)
      nlinarith [hband k ω ha]
    simpa only [hj1] using congrArg Prod.snd hev

end
end MindFormal.DescribedChoice
