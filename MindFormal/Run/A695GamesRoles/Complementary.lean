import MindFormal.Run.A695GamesRoles.RoleTimes
import MindFormal.Run.A695GamesRoles.Transfer
import MindFormal.Tools.A695GamesRoles.Complementary

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair CountableScopeRepair
open A641Awareness A674GeneralNoise ItoFiltration
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

omit [Finite J] in
theorem activity_enclosure_on {K : Type*} [Finite K]
    (E : K → CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (member : K → A) (content : (k : K) → Fin (N (member k)))
    (H : ℝ≥0) (D : ActivityFamilyBounds E member content H)
    (good : Set Ω) (enclosure : good ⊆ D.enclosure)
    (noise : ∀ ω ∈ good, ∀ k, ∀ t ≤ H,
      |CompleteProjection.coordinateInnovation (E k) (member k)
        (.inr (.inl (content k))) t ω| < D.allowance k/2) :
    ∀ᵐ ω ∂μ, ω ∈ good → ∀ k, ∀ t ≤ H,
      D.lo ω t k ≤ mindActivity ((E k).observed.path (member k) t ω) (content k) ∧
        mindActivity ((E k).observed.path (member k) t ω) (content k) ≤ D.hi ω t k := by
  classical
  let c (k : K) : CoordinateIndex (Fin (N (member k))) (n (member k))
      (V (member k)) (Λ (member k)) := .inr (.inl (content k))
  have hQ := ae_all_iff.mpr (fun k : K ↦ native_activity (E k) (member k) H (content k) (D.floor k) (D.uncapped k))
  filter_upwards [hQ] with ω hactual hω
  intro k t ht
  have hen := enclosure hω
  obtain ⟨x,w,f,hx,hw,hf,hd,hwzero⟩ := hactual k
  let ν := ((E k).observed.member (member k)).activity.ν
  have hν : 0 < ν := ((E k).observed.member (member k)).activity.ν_pos
  obtain ⟨ml,hml,hdl⟩ := reference_dynamics H.coe_nonneg hν (D.initial ω hen k).1
    (D.lower k ω) (D.integrable ω hen k).1 (by
      intro s hs
      simpa only [Real.coe_toNNReal _ hs.1] using
        (D.target ω hen k s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)).1)
  have hsthi : 0 ≤ D.startHi k ω := (D.initial ω hen k).1.trans
    ((D.initial ω hen k).2.1.trans (D.initial ω hen k).2.2)
  obtain ⟨mu,hmu,hdu⟩ := reference_dynamics H.coe_nonneg hν hsthi
    (D.upper k ω) (D.integrable ω hen k).2 (by
      intro s hs
      have hh := D.target ω hen k s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)
      simpa only [Real.coe_toNNReal _ hs.1] using hh.1.trans (hh.2.1.trans hh.2.2))
  have hnoise (s : ℝ≥0) (hs : s ≤ H) :
      |CompleteProjection.coordinateInnovation (E k) (member k) (c k) s ω| < D.allowance k/2 :=
    noise ω hω k s hs
  have hbnd := ordered_scalar_enclosure H.coe_nonneg hν.le x ml mu w f
    (fun s ↦ ν*(D.lower k ω s-expConv ν (D.startLo k ω) (D.lower k ω) s))
    (fun s ↦ ν*(D.upper k ω s-expConv ν (D.startHi k ω) (D.upper k ω) s))
    (fun s ↦ GivenCompleteHistory.target (E k).observed (member k) s.toNNReal ω (content k))
    (D.lower k ω) (D.upper k ω) hd hdl hdu (by
      intro s
      have hs : (s:ℝ).toNNReal=(⟨s,s.property.1⟩:ℝ≥0) := by
        ext; exact Real.coe_toNNReal _ s.property.1
      simpa only [hs] using hf s)
    (fun s ↦ by rw [hml]) (fun s ↦ by rw [hmu]) (by
      rw [hml,hmu,expConv_zero,expConv_zero,hx]
      exact (D.initial ω hen k).2) (half_pos (D.positive k)).le
    ⟨t,t.coe_nonneg,by exact_mod_cast ht⟩ (by
      intro s _
      have hh := D.target ω hen k ⟨s,s.property.1⟩ s.property.2
      have hs : (s:ℝ).toNNReal=(⟨s,s.property.1⟩:ℝ≥0) := by
        ext; exact Real.coe_toNNReal _ s.property.1
      rw [hs]
      exact hh.2) (by
      intro s _
      rw [hwzero,sub_zero,hw]
      exact (hnoise ⟨s,s.property.1⟩ s.property.2).le)
  have hxT : x ⟨t,t.coe_nonneg,by exact_mod_cast ht⟩=
      mindActivity ((E k).observed.path (member k) t ω) (content k) := by rw [hx]; rfl
  simpa only [ActivityFamilyBounds.lo,ActivityFamilyBounds.hi,hxT,hml,hmu,ν,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] using hbnd

/-- CO5's role read-off, conditional on its complete source transmission,
acquisition and four-pattern enclosure. The enclosure bounds ACTUAL full
native targets on the same delivered-history world. The fresh-pattern
independence applies to the primitive innovation event, not to recipient
absences. Nothing here asserts a new acquired message bank or attractor. -/
theorem complementary_native_roles [Nonempty A]
    (E : Pair (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
    (floor : ∀ side, FloorOnly (E side))
    (required : (a : A) → Finset (Fin (N a))) (H : ℝ≥0)
    (D : Bounds E required H)
    (cue : (a : A) → required a) (meaning : (a : A) → Finset (required a))
    (good complementary : Set Ω) (hm : MeasurableSet good)
    (hf : MeasurableSet complementary) (independent : IndepSet good complementary μ)
    (q : ℝ) (mass : 1-q ≤ μ.real good) (enclosure : good ⊆ D.enclosure)
    (noise : ∀ ω ∈ good, ∀ k : ReadCoordinate required, ∀ t ≤ H,
      |CompleteProjection.coordinateInnovation (E k.1) k.2.1
        (.inr (.inl k.2.2.val)) t ω| < D.allowance k/2)
    (received_lower : ∀ ω ∈ good, ω ∈ complementary →
      lowerTest D true .meaning cue meaning H ω)
    (isolated_upper : ∀ ω ∈ good, isolatedAbsence D .meaning cue meaning H ω)
    (noncomplementary_upper : ∀ ω ∈ good, ω ∉ complementary →
      ∀ t ≤ H, ∀ a, margin .meaning (cue a) (meaning a)
        (upperMargin D false ω t a) < (0 : WithBot ℝ)) :
    A678NativeEncounter.NativeAcquisition (E false) ∧
    A678NativeEncounter.NativeAcquisition (E true) ∧
    let C := success E required true .meaning cue meaning H
    (∀ᵐ ω ∂μ, ω ∈ good → (ω ∈ C ↔ ω ∈ complementary)) ∧
    μ.real C = μ.real complementary - μ.real (complementary \ C) +
      μ.real (C \ complementary) ∧
    μ.real (complementary \ C) ≤ μ.real complementary*q ∧
    μ.real (C \ complementary) ≤ (1-μ.real complementary)*q ∧
    μ.real complementary*(1-q) ≤ μ.real C ∧
    μ.real C ≤ μ.real complementary+(1-μ.real complementary)*q ∧
    |μ.real C-μ.real complementary| ≤ q ∧
    (0 < μ.real complementary → 1-q ≤ μ.real (C ∩ complementary)/μ.real complementary) := by
  classical
  have hbounds := activity_enclosure_on
    (fun k : ReadCoordinate required ↦ E k.1) (fun k ↦ k.2.1)
    (fun k ↦ k.2.2.val) H D good enclosure noise
  have hagree : ∀ᵐ ω ∂μ, ω ∈ good →
      (ω ∈ success E required true .meaning cue meaning H ↔ ω ∈ complementary) := by
    filter_upwards [hbounds] with ω hb hω
    have hg : ∀ side (t : ℝ≥0), t ≤ H → ∀ a i,
        lowerMargin D side ω t a i ≤ readMargin E required side t ω a i ∧
          readMargin E required side t ω a i ≤ upperMargin D side ω t a i := by
      intro side t ht a i
      have hh := hb hω (side, ⟨a,i⟩) t ht
      exact ⟨sub_le_sub_right hh.1 _, sub_le_sub_right hh.2 _⟩
    constructor
    · intro hs
      by_contra hn
      obtain ⟨t, ht, ha⟩ := (role_first_le_iff false true .meaning cue meaning ω H).mp hs.1
      let a : A := Classical.ofNonempty
      have hu := margin_mono .meaning (cue a) (meaning a)
        (fun i ↦ (hg false t ht a i).2)
      exact (not_lt_of_ge ((ha a).trans hu)) (noncomplementary_upper ω hω hn t ht a)
    · intro hfω
      exact fixed_transfer D {ω} (by
        intro ω' hω' side t ht a i
        have hh : ω' = ω := Set.mem_singleton_iff.mp hω'
        subst ω'
        exact hg side t ht a i) ω (by simp) true .meaning cue meaning H le_rfl
          (isolated_upper ω hω) (received_lower ω hω hfω)
  refine ⟨A678NativeEncounter.native_acquisition (E false) (floor false),
    A678NativeEncounter.native_acquisition (E true) (floor true), hagree, ?_⟩
  exact complementary_probability μ good (success E required true .meaning cue meaning H)
    complementary hm (success_measurable E required true .meaning cue meaning H) hf
    independent mass hagree

end
end MindFormal.A695GamesRoles
