import MindFormal.Chapters.Ch16.A705SupportChoices.Groups
import MindFormal.Chapters.Ch16.A705SupportChoices.Comparison
import MindFormal.Run.A678NativeEncounter.Events
import MindFormal.Chapters.Ch06.SymmetricPhaseLine
import MindFormal.Chapters.Ch06.ViewFlip
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16 (supporting, ORDER L749): the three clauses S748 returned, restated.
19.16.2 asks no certificate of the dissenter; 19.16.11 carries 11.14's separation
conditions for the one-mind system; 19.16.12 transfers the comparison on the
actual group run, to the native recruitment or rejection acts, with the whole bill. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration Filter Topology
open CountableContinuationRepair CountableScopeRepair A617Choice A678NativeEncounter
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB} {H : ℝ≥0}

/-- The DW4.3 events of any finite family of minds hold together, bills summed. -/
theorem index_closed {ι : Type*} [Fintype ι] (mind : ι → A) (D : (k : ι) → Box E (mind k) H)
    (cap : (k : ι) → CoordinateIndex (Fin (N (mind k))) (n (mind k)) (V (mind k)) (Λ (mind k)) → ℝ)
    (hcap : ∀ k c, 0 ≤ cap k c)
    (hbracket : ∀ k, ∀ ω ∈ (D k).received ∩ (D k).prepared, ∀ c,
      CompleteProjection.stoppedBracket E (mind k) (coordinateWeight c) H (D k).parameters.stop ω ≤
        ENNReal.ofReal (cap k c)) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ k, (D k).bill (cap k)) ≤ μ.real good ∧ ∀ ω ∈ good, ∀ k, (D k).Closed ω := by
  choose g hm _ hp he using fun k ↦ (D k).closed_event (cap k) (hcap k) (hbracket k)
  obtain ⟨hmeas, hmass⟩ := JudgmentMargins.intersection_mass μ g (fun k ↦ (D k).bill (cap k)) hm hp
  exact ⟨⋂ k, g k, hmeas, hmass, fun ω hω k ↦ he k ω ((mem_iInter.mp hω) k)⟩

/-- 19.16.2; ORDER L749. The specified complete group comparison resists one
dissenter `d`, asking nothing of `d`. For every OTHER mind only: its box, supports,
local scores and race margins; its received envelope contains whatever the
dissenter returns (its changed pool and returned stream); a lower enclosure of its
old content's target at least `x^need_old + 2b` and an upper enclosure of the
alternative's at most `x^need_alt - 2b`, entering on the same sides; race margins
naming its old act. Then on one event of probability at least
`1 - min(1, Σ_{a≠d} bill_a)`, through `H` every other mind keeps its old content above
and the alternative below their requirements, and acts the old act. The dissenter
need not act again by `H`, nor have any certifiable act. -/
@[clause "19.16" 2]
theorem result_19_16_2_L749 (dissenter : A)
    (D : (a : A) → a ≠ dissenter → Box E a H) (S : (a : A) → (h : a ≠ dissenter) → Supports (D a h))
    (P : (a : A) → (h : a ≠ dissenter) → Scores (S a h))
    (R : (a : A) → (h : a ≠ dissenter) → RaceCert (P a h))
    (cap : (a : A) → a ≠ dissenter → CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (hcap : ∀ a h c, 0 ≤ cap a h c)
    (hbracket : ∀ a h, ∀ ω ∈ (D a h).received ∩ (D a h).prepared, ∀ c,
      CompleteProjection.stoppedBracket E a (coordinateWeight c) H (D a h).parameters.stop ω ≤
        ENNReal.ofReal (cap a h c))
    (old alt : (a : A) → Fin (N a)) (needOld needAlt low up : A → ℝ)
    (oldSupport : ∀ a h, LowerSupport (D a h) (old a) (low a))
    (altSupport : ∀ a h, UpperSupport (D a h) (alt a) (up a))
    (oldMargin : ∀ a h, needOld a + 2 * (D a h).allowance (.inr (.inl (old a))) ≤ low a)
    (altMargin : ∀ a h, up a ≤ needAlt a - 2 * (D a h).allowance (.inr (.inl (alt a))))
    (oldStart : ∀ a h, ∀ ω ∈ (D a h).prepared,
      needOld a + 2 * (D a h).allowance (.inr (.inl (old a))) ≤ mindActivity (E.observed.path a 0 ω) (old a))
    (altStart : ∀ a h, ∀ ω ∈ (D a h).prepared,
      mindActivity (E.observed.path a 0 ω) (alt a) ≤ needAlt a - 2 * (D a h).allowance (.inr (.inl (alt a)))) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ k : {a // a ≠ dissenter}, (D k.1 k.2).bill (cap k.1 k.2)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ a (h : a ≠ dissenter),
        (∀ t ∈ Icc 0 (H : ℝ), needOld a ≤ mindActivity (E.observed.path a t.toNNReal ω) (old a) ∧
          mindActivity (E.observed.path a t.toNNReal ω) (alt a) ≤ needAlt a) ∧
        ∃ t ∈ Icc 0 (H : ℝ),
          (E.observed.records H ω a false).val.val (R a h).slot = (t, Sum.inl (R a h).w) := by
  obtain ⟨good, hm, hp, he⟩ := index_closed (fun k : {a // a ≠ dissenter} ↦ k.1)
    (fun k ↦ D k.1 k.2) (fun k ↦ cap k.1 k.2) (fun k c ↦ hcap k.1 k.2 c)
    (fun k ↦ hbracket k.1 k.2)
  refine ⟨good, hm, hp, fun ω hω a h ↦ ?_⟩
  have hc : (D a h).Closed ω := he ω hω ⟨a, h⟩
  refine ⟨fun t ht ↦ ⟨?_, ?_⟩, (R a h).act hc⟩
  · exact Box.maintain hc ht (old a)
      (fun s hs ↦ Box.target_lower hc (oldSupport a h) ⟨hs.1, hs.2.trans ht.2⟩)
      (oldMargin a h) (oldStart a h ω hc.stream.2)
  · exact Box.hold_below hc ht (alt a)
      (fun s hs ↦ Box.target_upper hc (altSupport a h) ⟨hs.1, hs.2.trans ht.2⟩)
      (altMargin a h) (altStart a h ω hc.stream.2)

omit [Fintype A] [Finite J] in
/-- 19.16.11; ORDER L749. The one-mind, multiple-content specialization, with its own
complete pool and 11.14's separation conditions. With `M` alternative contents, equal
held internal relations `W > 0`, fixed common cue `I ≥ 0`, its own external load
`ℋ > 0`, `ϑ = g + x^need` and `Mϑ < 1`: the common target at `m` alternatives on the
requirement exceeds it exactly when `m > R = [ϑℋ/(1-Mϑ)-I]/(W x^need)` (FM1.1), and
11.14's strictly rounded count `m* = min(M+1, max(0,1+⌊R⌋))` (zero and unavailable
conventions) is at most `m` exactly when `R < m`. This alone is immediate recruitment
support. Return needs 11.14's separation: under SF3's signs (`D₀ > 0`, `D₁ < 0`,
`D₁² > 4M²W D₀`) the mean equation has roots `0 < x̄₋ < x̄₊`, a start below `x̄₋`
returns to zero, at it stays, above it rises to `x̄₊`; and for every `1 ≤ m* ≤ M`,
SF4's root separation `(m*-1)x^need/M < x̄₋ < m* x^need/M`, `x^need < x̄₊` holds exactly
when every launch of fewer than `m*` returns all minds' contents to zero and every
launch of at least `m*` eventually holds all of them above the requirement. It is
not the substitution `𝔫 = 1` into the peer calendar, which never recruits. -/
@[clause "19.16" 11]
theorem result_19_16_11_L749 :
    (∀ (I W Hx g need : ℝ) (M : ℕ) (m : ℝ), 0 < W → 0 < need → 0 < Hx → 0 ≤ I → 0 ≤ m →
      (M : ℝ) * (g + need) < 1 →
      (need < symTarget M I W Hx g (m * need) ↔
        ((g + need) * Hx / (1 - M * (g + need)) - I) / (W * need) < m)) ∧
    (∀ (M m : ℕ) (Rc : ℝ), m ≤ M → (criticalCount M Rc ≤ m ↔ Rc < m)) ∧
    (∀ {ν I W Hx g : ℝ} {Mr : ℝ}, 0 < ν → 1 ≤ Mr → 0 ≤ I → 0 < W → 0 < Hx →
      0 < symD0 Mr I Hx g → symD1 Mr I W Hx g < 0 →
      4 * (Mr ^ 2 * W) * symD0 Mr I Hx g < symD1 Mr I W Hx g ^ 2 →
      ∀ {y : ℝ → ℝ}, ScalarSolution (symDrift ν Mr I W Hx g) y → 0 ≤ y 0 →
      0 < symRootLow Mr I W Hx g ∧ symRootLow Mr I W Hx g < symRootHigh Mr I W Hx g ∧
      (y 0 < symRootLow Mr I W Hx g → Tendsto y atTop (𝓝 0)) ∧
      (y 0 = symRootLow Mr I W Hx g → ∀ t, 0 ≤ t → y t = symRootLow Mr I W Hx g) ∧
      (symRootLow Mr I W Hx g < y 0 → Tendsto y atTop (𝓝 (symRootHigh Mr I W Hx g)))) ∧
    (∀ {ν I W Hx g need : ℝ} {M mstar : ℕ}, 0 < ν → 1 ≤ M → 0 ≤ I → 0 < W → 0 < Hx → 0 < need →
      0 < symD0 M I Hx g → symD1 M I W Hx g < 0 →
      4 * ((M : ℝ) ^ 2 * W) * symD0 M I Hx g < symD1 M I W Hx g ^ 2 →
      1 ≤ mstar → mstar ≤ M →
      (∀ S : Finset (Fin M), ∃ x : Fin M → ℝ → ℝ, SymSystemSolution ν I W Hx g x ∧
        ∀ j, x j 0 = sparseLaunch S need j) ∧
      ((((mstar : ℝ) - 1) * need / M < symRootLow M I W Hx g ∧
        symRootLow M I W Hx g < mstar * need / M ∧ need < symRootHigh M I W Hx g) ↔
      ((∀ m : ℕ, 1 ≤ m → m < mstar → ∀ S : Finset (Fin M), S.card = m →
          ∀ x : Fin M → ℝ → ℝ, SymSystemSolution ν I W Hx g x →
            (∀ j, x j 0 = sparseLaunch S need j) → ∀ j, Tendsto (x j) atTop (𝓝 0)) ∧
       (∀ m : ℕ, mstar ≤ m → m ≤ M → ∀ S : Finset (Fin M), S.card = m →
          ∀ x : Fin M → ℝ → ℝ, SymSystemSolution ν I W Hx g x →
            (∀ j, x j 0 = sparseLaunch S need j) → ∃ T, ∀ t, T ≤ t → ∀ j, need < x j t)))) ∧
    (∀ (γ c ρ b d : ℝ), 0 < γ → 0 ≤ c → 0 < d → 0 < ρ → ρ < 1 → 0 < b → ∀ l, 1 ≤ l →
      ∀ (S : Finset Unit) (i : Unit), i ∉ S →
        ¬ 0 < retained ρ b (contrast (fun _ _ ↦ γ) (fun _ ↦ c) S i) (-d) l) := by
  refine ⟨fun I W Hx g need M m hW hn hH hI hm hN ↦ ?_, fun M m Rc hm ↦ critical_count_iff hm,
    fun hν hM hI hW hH hD0 hD1 hdisc y hy h0 ↦
      ⟨(sym_roots hν hM hI hW hH hD0 hD1 hdisc).1, (sym_roots hν hM hI hW hH hD0 hD1 hdisc).2.1,
        sym_phase_line hν hM hI hW hH hD0 hD1 hdisc hy h0⟩,
    fun hν hM hI hW hH hn hD0 hD1 hdisc hm1 hmM ↦
      sym_launch_characterization hν hM hI hW hH hn hD0 hD1 hdisc hm1 hmM,
    fun γ c ρ b d hγ hc hd h0 h1 hb l hl ↦ (result_19_16_11_L708.2.2 γ c ρ b d hγ hc hd h0 h1 hb l hl).2⟩
  have h := (result_19_16_11_L708.1 I W Hx g need M m hW hn hH hI hm hN)
  unfold symTarget
  have he : I + W * (m * need) = I + W * m * need := by ring
  rw [he]
  exact h

/-- The actual run's new-minus-old value contrast of mind `a` at its read. -/
def runContrast (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (read : A → HorizonTime H) (new old : (a : A) → Fin (N a)) (kind : (a : A) → Fin (n a))
    (hor : (a : A) → V a) (a : A) (ω : Ω) : ℝ :=
  mindValue (E.observed.path a ⟨(read a : ℝ), (read a).property.1⟩ ω) (new a) (kind a) (hor a) -
    mindValue (E.observed.path a ⟨(read a : ℝ), (read a).property.1⟩ ω) (old a) (kind a) (hor a)

/-- The checked reference's contrast for the same coordinates. -/
def refContrast (R : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H)
    (read : A → HorizonTime H) (new old : (a : A) → Fin (N a)) (kind : (a : A) → Fin (n a))
    (hor : (a : A) → V a) (a : A) (ω : Ω) : ℝ :=
  R.path ω (read a) ⟨a, .inr (.inr (.inl (new a, kind a, hor a)))⟩ -
    R.path ω (read a) ⟨a, .inr (.inr (.inl (old a, kind a, hor a)))⟩

/-- §5's transfer on the actual group run. -/
theorem run_transfer (floor : A674GeneralNoise.FloorOnly E)
    (R : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    {d0 b L Δ radius ε0 : ℝ} (hd0 : 0 ≤ d0) (hb : 0 < b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (cap : GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ) → ℝ) (hc : ∀ c, 0 ≤ cap c)
    (prep : Set Ω) (hprep : MeasurableSet prep) (hpm : 1 - ε0 ≤ μ.real prep)
    (read : A → HorizonTime H) (new old : (a : A) → Fin (N a)) (kind : (a : A) → Fin (n a))
    (hor : (a : A) → V a) (sgn m : A → ℝ) (hsgn : ∀ a, |sgn a| = 1)
    (hRef : ∀ a, Measurable (refContrast R read new old kind hor a))
    (budget : ∀ ω ∈ prep ∩ ⋂ a, {ω | m a < sgn a * refContrast R read new old kind hor a ω},
      TransferBudget E R τ ω d0 b L Δ radius cap)
    (close : 2 * (d0 + b + Δ) * Real.exp (2 * L * H) < radius)
    (count : A → Bool → ℕ)
    (margins : ∀ ω ∈ prep ∩ ⋂ a, {ω | m a < sgn a * refContrast R read new old kind hor a ω},
      ∀ a c, EventMargins E R ω a c (count a c) (2 * (d0 + b + Δ) * Real.exp (2 * L * H)))
    (hmargin : ∀ a, 2 * (2 * (d0 + b + Δ) * Real.exp (2 * L * H)) ≤ m a) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (ε0 + ∑ a, μ.real {ω | sgn a * refContrast R read new old kind hor a ω ≤ m a} +
        ∑ c, rowPrice b (cap c)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∃ henc : ω ∈ prep ∩ ⋂ a, {ω | m a < sgn a * refContrast R read new old kind hor a ω},
        (∀ a, 0 < sgn a * runContrast E read new old kind hor a ω) ∧
        (∀ a c k, k < count a c → ∃ t ∈ Icc ((margins ω henc a c).L k) ((margins ω henc a c).U k),
          (E.observed.records H ω a c).val.val k = (t, Sum.inl ((margins ω henc a c).label k)) ∧
          E.observed.nativeRelease H ω a c (k + 1) = t + (E.observed.member a).pause c) ∧
        (∀ (f : (GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ) → ℝ) → ℝ) (Lf : ℝ≥0),
          LipschitzWith Lf f → ∀ t : HorizonTime H,
            |f (groupPath E H ω t) - f (R.path ω t)| ≤ Lf * (2 * (d0 + b + Δ) * Real.exp (2 * L * H))) := by
  let enc := prep ∩ ⋂ a, {ω | m a < sgn a * refContrast R read new old kind hor a ω}
  have hencm : MeasurableSet enc :=
    hprep.inter (MeasurableSet.iInter fun a ↦ measurableSet_lt measurable_const
      ((hRef a).const_mul _))
  have hencmass : 1 - (ε0 + ∑ a, μ.real {ω | sgn a * refContrast R read new old kind hor a ω ≤ m a}) ≤
      μ.real enc := by
    have hcompl : encᶜ ⊆ prepᶜ ∪ ⋃ a, {ω | sgn a * refContrast R read new old kind hor a ω ≤ m a} := by
      intro ω hω
      simp only [enc, mem_compl_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq, not_and,
        not_forall, not_lt] at hω
      by_cases hp : ω ∈ prep
      · obtain ⟨a, ha⟩ := hω hp
        exact Or.inr (mem_iUnion.mpr ⟨a, ha⟩)
      · exact Or.inl hp
    have h1 := measureReal_mono (μ := μ) hcompl
    have h2 := measureReal_union_le (μ := μ) prepᶜ
      (⋃ a, {ω | sgn a * refContrast R read new old kind hor a ω ≤ m a})
    have h3 := measureReal_iUnion_fintype_le (μ := μ)
      fun a ↦ {ω | sgn a * refContrast R read new old kind hor a ω ≤ m a}
    rw [probReal_compl_eq_one_sub hencm] at h1
    rw [probReal_compl_eq_one_sub hprep] at h2
    linarith
  obtain ⟨good, hgm, hge, hmass, htube⟩ := complete_transfer E R floor τ hτ hd0 hb hL hΔ cap hc
    enc hencm hencmass budget close
  refine ⟨good, hgm, by simpa only [add_assoc] using hmass, fun ω hω ↦ ⟨hge hω, ?_, ?_, ?_⟩⟩
  · intro a
    have ht := (htube ω hω (read a)).1
    have hcoord (c : GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ)) :
        |groupPath E H ω (read a) c - R.path ω (read a) c| ≤ 2 * (d0 + b + Δ) * Real.exp (2 * L * H) :=
      (norm_le_pi_norm (groupPath E H ω (read a) - R.path ω (read a)) c).trans ht
    have h1 := hcoord ⟨a, .inr (.inr (.inl (new a, kind a, hor a)))⟩
    have h2 := hcoord ⟨a, .inr (.inr (.inl (old a, kind a, hor a)))⟩
    have hrun : runContrast E read new old kind hor a ω =
        groupPath E H ω (read a) ⟨a, .inr (.inr (.inl (new a, kind a, hor a)))⟩ -
          groupPath E H ω (read a) ⟨a, .inr (.inr (.inl (old a, kind a, hor a)))⟩ := rfl
    have hdiff : |runContrast E read new old kind hor a ω - refContrast R read new old kind hor a ω| ≤
        2 * (2 * (d0 + b + Δ) * Real.exp (2 * L * H)) := by
      rw [hrun]; unfold refContrast
      have := abs_sub_le_iff.mp h1
      have := abs_sub_le_iff.mp h2
      rw [abs_le]; constructor <;> linarith
    have hs : |sgn a * (runContrast E read new old kind hor a ω - refContrast R read new old kind hor a ω)| ≤
        2 * (2 * (d0 + b + Δ) * Real.exp (2 * L * H)) := by
      rw [abs_mul, hsgn a, one_mul]; exact hdiff
    have hr := (mem_iInter.mp (hge hω).2) a
    simp only [mem_ofPred_eq] at hr
    have := (abs_le.mp hs).1
    linarith [hmargin a]
  · intro a c k hk
    exact EventMargins.native_labels E R (margins ω (hge hω) a c) (fun t ↦ (htube ω hω t).1) k hk
  · intro f Lf hf t
    have hd := hf.dist_le_mul (groupPath E H ω t) (R.path ω t)
    rw [Real.dist_eq, dist_eq_norm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (htube ω hω t).1 Lf.coe_nonneg)

omit [Fintype A] [Finite J] in
/-- A Gaussian reference contrast falls at or below `m` with probability
`1 - Φ((m₀-m)/√w)`. -/
theorem prob_not_exceeds {X : Ω → ℝ} {m0 : ℝ} {w : ℝ≥0} (hw : 0 < w)
    (hX : HasLaw X (gaussianReal m0 w) μ) (m : ℝ) :
    μ.real {ω | X ω ≤ m} = 1 - cdf (gaussianReal 0 1) ((m0 - m) / Real.sqrt w) := by
  have hset : {ω | X ω ≤ m} = {ω | m < X ω}ᶜ := by ext ω; simp
  have hnm : NullMeasurableSet {ω | m < X ω} μ :=
    nullMeasurableSet_lt aemeasurable_const hX.aemeasurable
  rw [hset, probReal_compl_eq_one_sub₀ hnm, prob_exceeds X m0 w hw hX m]

/-- 19.16.12, §5; ORDER L749. FM1.7 in the scalar comparison (deterministic
preparation, retained independent centered Gaussian increments of variance `ς²`):
the law after `ℓ` blocks is Gaussian with FM1.3's mean and `ς²Σ_{k<ℓ}ϱ^{2k}
= ς²(1-ϱ^{2ℓ})/(1-ϱ²)`, it exceeds `m` with probability `Φ((EV-m)/s)` and falls at
or below with `1-Φ`, and `Cov(V(ℓ),V(l)) = ϱ^{|ℓ-l|}s²(min)`; independent reads
multiply for one common read. On the actual group run of any supplied admitted
complete encounter (zero activity floor only): with the full moving checked
reference whose value contrasts are these comparisons, OM1.8's finite bill on a
preparation of failure `ε₀`, and IG1.5's complete event margins (V and IV races,
awareness, refractory releases, return timing) declared on the event where every
reference contrast clears its margin `m_a ≥ 2E_H` in its direction, one event of
probability at least `1 - min(1, ε₀ + Σ_a P(wrong reference sign) + Σ_c rowPrice)`
has every mind's actual new-minus-old value contrast with the reference's sign
(each difference of two value coordinates costs `2E_H`), every mind's actual native
acts the declared recruitment or rejection acts in their windows with the carried
release, and every Lipschitz read (a support surplus) within its constant times
`E_H` of the reference's. -/
@[clause "19.16" 12]
theorem result_19_16_12_L749 (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (floor : A674GeneralNoise.FloorOnly E)
    (R : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    {d0 b L Δ radius ε0 : ℝ} (hd0 : 0 ≤ d0) (hb : 0 < b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (cap : GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ) → ℝ) (hc : ∀ c, 0 ≤ cap c)
    (prep : Set Ω) (hprep : MeasurableSet prep) (hpm : 1 - ε0 ≤ μ.real prep)
    (read : A → HorizonTime H) (new old : (a : A) → Fin (N a)) (kind : (a : A) → Fin (n a))
    (hor : (a : A) → V a) (sgn m : A → ℝ) (hsgn : ∀ a, |sgn a| = 1)
    (hRef : ∀ a, Measurable (refContrast R read new old kind hor a))
    (budget : ∀ ω ∈ prep ∩ ⋂ a, {ω | m a < sgn a * refContrast R read new old kind hor a ω},
      TransferBudget E R τ ω d0 b L Δ radius cap)
    (close : 2 * (d0 + b + Δ) * Real.exp (2 * L * H) < radius)
    (count : A → Bool → ℕ)
    (margins : ∀ ω ∈ prep ∩ ⋂ a, {ω | m a < sgn a * refContrast R read new old kind hor a ω},
      ∀ a c, EventMargins E R ω a c (count a c) (2 * (d0 + b + Δ) * Real.exp (2 * L * H)))
    (hmargin : ∀ a, 2 * (2 * (d0 + b + Δ) * Real.exp (2 * L * H)) ≤ m a) :
    (∀ {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
      (ρ b' Δ' V0 : ℝ) (ξ : ℕ → Ω' → ℝ) (v : ℝ≥0),
      (∀ k, HasLaw (ξ k) (gaussianReal 0 v) μ') → iIndepFun ξ μ' →
      (∀ l, HasLaw (noisyRetained ρ b' Δ' V0 ξ l)
        (gaussianReal (retained ρ b' Δ' V0 l) (∑ k ∈ Finset.range l, sqNN (ρ ^ (l - 1 - k)) * v)) μ') ∧
      (ρ ^ 2 ≠ 1 → ∀ l, ∑ k ∈ Finset.range l, (ρ ^ (l - 1 - k)) ^ 2 * (v : ℝ) =
        v * (1 - ρ ^ (2 * l)) / (1 - ρ ^ 2)) ∧
      (∀ l (m' : ℝ), 0 < ∑ k ∈ Finset.range l, sqNN (ρ ^ (l - 1 - k)) * v →
        μ'.real {ω | m' < noisyRetained ρ b' Δ' V0 ξ l ω} =
          cdf (gaussianReal 0 1) ((retained ρ b' Δ' V0 l - m') /
            Real.sqrt ((∑ k ∈ Finset.range l, sqNN (ρ ^ (l - 1 - k)) * v : ℝ≥0) : ℝ))) ∧
      (∀ l l', covariance (noisyRetained ρ b' Δ' V0 ξ l) (noisyRetained ρ b' Δ' V0 ξ l') μ' =
        ρ ^ (max l l' - min l l') *
          ∑ k ∈ Finset.range (min l l'), (ρ ^ (min l l' - 1 - k)) ^ 2 * (v : ℝ))) ∧
    (∀ {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
      {I : Type} [Fintype I] (Vr : I → Ω' → ℝ) (m' : I → ℝ),
      (∀ i, Measurable (Vr i)) → iIndepFun Vr μ' →
      μ' (⋂ i ∈ (Finset.univ : Finset I), Vr i ⁻¹' Set.Ioi (m' i)) = ∏ i, μ' (Vr i ⁻¹' Set.Ioi (m' i))) ∧
    (∀ a (m0 : ℝ) (w : ℝ≥0), 0 < w →
      HasLaw (fun ω ↦ sgn a * refContrast R read new old kind hor a ω) (gaussianReal m0 w) μ →
      μ.real {ω | sgn a * refContrast R read new old kind hor a ω ≤ m a} =
        1 - cdf (gaussianReal 0 1) ((m0 - m a) / Real.sqrt w)) ∧
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (ε0 + ∑ a, μ.real {ω | sgn a * refContrast R read new old kind hor a ω ≤ m a} +
        ∑ c, rowPrice b (cap c)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∃ henc : ω ∈ prep ∩ ⋂ a, {ω | m a < sgn a * refContrast R read new old kind hor a ω},
        (∀ a, 0 < sgn a * runContrast E read new old kind hor a ω) ∧
        (∀ a c k, k < count a c → ∃ t ∈ Icc ((margins ω henc a c).L k) ((margins ω henc a c).U k),
          (E.observed.records H ω a c).val.val k = (t, Sum.inl ((margins ω henc a c).label k)) ∧
          E.observed.nativeRelease H ω a c (k + 1) = t + (E.observed.member a).pause c) ∧
        (∀ (f : (GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ) → ℝ) → ℝ) (Lf : ℝ≥0),
          LipschitzWith Lf f → ∀ t : HorizonTime H,
            |f (groupPath E H ω t) - f (R.path ω t)| ≤ Lf * (2 * (d0 + b + Δ) * Real.exp (2 * L * H))) :=
  ⟨result_19_16_12_L708.1, result_19_16_12_L708.2.1,
    fun a _ _ hw hX ↦ prob_not_exceeds hw hX (m a),
    run_transfer floor R τ hτ hd0 hb hL hΔ cap hc prep hprep hpm read new old kind hor sgn m hsgn hRef
      budget close count margins hmargin⟩

end
end MindFormal.A705SupportChoices
