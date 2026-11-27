import MindFormal.Chapters.Ch11.RoleGuarantee
set_option linter.style.header false

/-! Without teaching, neither native command is emitted during the query. -/
namespace MindFormal.PageRole
noncomputable section
open Set MeasureTheory Page PageFamily Filter
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] (π : Equiv.Perm (Fin 11))
  (B : EquationGround Ω (Coord 11)) (hB : CompletedEquationGround B)

local notation "P" => parameters π
local notation "W" => world π none B
local notation "E" => experimentWorld P B hB allEnd W
local notation "D" => acquisitionError π
local notation "J" => queryChange π

/-- The same eleven-content mind, word schedule, returns, value paths,
loading and query, with only its demonstrations deleted. Both learned
command rows are bounded by Δ and no native role request occurs through
the deadline, on a derived event of the same probability. -/
theorem no_demo_guarantee :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - 264 * Real.exp (-125000) ≤ B.μ.real good ∧
      ∀ ω ∈ good,
        (∀ i, (P).outputs i = true → ∀ j,
          |mindRelation (((E).supportHistory ω).state acquisitionEnd) i j| ≤ D) ∧
        (∀ n τ i, τ ∈ Icc (acquisitionEnd : ℝ) (acquisitionEnd + queryLength : ℝ≥0) →
          (E).supportRecord allEnd false n ω ≠ (τ, Sum.inl i)) := by
  have hD : 0 ≤ D := (role_budgets_nonneg P (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num [relationCap]) (by norm_num : (0 : ℝ) ≤ 20)
    (by norm_num [noiseLevel]) (by norm_num [noiseLevel]) acquisitionEnd.coe_nonneg).2.2.1
  have hJ : 0 ≤ J := by
    unfold queryChange roleQueryChange
    exact add_nonneg (mul_nonneg (roleQueryRate_nonneg P (by norm_num)
      (by norm_num [queryCap])) queryLength.coe_nonneg) (by norm_num [noiseLevel])
  have hclose : roleDoseBound P 1 1 acquisitionEnd +
      roleLinkError P 1 1 relationCap (jumpVariation cut (targetJump π none) acquisitionEnd)
        noiseLevel noiseLevel acquisitionEnd < relationCap :=
    (add_le_add le_rfl (acquisition_error_le π none)).trans_lt
      ((acquisition_numbers π).2.2.1.trans (acquisition_numbers π).2.2.2.1)
  have hp := role_prefix_certificate P B hB allEnd W acquisitionEnd cut
    (inputJump π none) (targetJump π none) cut_nonneg rfl (by norm_num)
    (by norm_num [noiseLevel]) (by norm_num [relationCap]) (acquisition_numbers π).2.2.2.2
    (fun s _ i ↦ display_bounds π none s i) (fun s _ i ↦ congrFun (display_model π none s) i)
    (Eventually.of_forall fun ω ↦ Eventually.of_forall fun s hs hist _ i ↦
      world_acquisition π none B s hs.2 hist ω i) hclose
  have := B.probability
  have hcert := certified_event B.μ ((E).ownExcursion billedRow (fun _ ↦ noiseLevel)
    (fun _ ↦ 0) allEnd) Set.univ
    (fun ω ↦ (∀ i, (P).outputs i = true → ∀ j,
      |mindRelation (((E).supportHistory ω).state acquisitionEnd) i j| ≤ D) ∧
      (∀ n τ i, τ ∈ Icc (acquisitionEnd : ℝ) (acquisitionEnd + queryLength : ℝ≥0) →
        (E).supportRecord allEnd false n ω ≠ (τ, Sum.inl i)))
    (noise_price π B hB W) (show B.μ.real (Set.univ : Set Ω)ᶜ ≤ 0 by simp)
  simp only [sub_zero] at hcert
  apply hcert
  filter_upwards [hp, noise_driver π B hB W,
    physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData] with ω hp hn hgood hbad _
  let G := (E).supportHistory ω
  let hist := ((G.toFinite allEnd).coupledHistory false).val
  have htime : (acquisitionEnd : ℝ) + queryLength ≤ allEnd := by
    norm_num [acquisitionEnd, allEnd, queryLength]
  have hT : (acquisitionEnd : ℝ) ≤ allEnd := by norm_num [acquisitionEnd, allEnd, queryLength]
  have ha : (blankStart : ℝ) ∈ Icc (0 : ℝ) allEnd := by
    norm_num [blankStart, acquisitionEnd, allEnd, queryLength]
  have hx s (hs : s ∈ Icc (0 : ℝ) allEnd) i :
      |G.driver s.toNNReal (.inr (.inl i))| ≤ noiseLevel := hn hbad s hs (.inr i)
  have hw s (hs : s ∈ Icc (0 : ℝ) allEnd) i j :
      |G.driver s.toNNReal (.inl (i,j))| ≤ noiseLevel := hn hbad s hs (.inl (i,j))
  have hxr a (ha : a ∈ Icc (0 : ℝ) allEnd) s (hs : s ∈ Icc (0 : ℝ) allEnd) i :
      |G.driver s.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤
        2 * noiseLevel := restart_bound (fun t ht ↦ hx t ht i) ha hs
  have hwr a (ha : a ∈ Icc (0 : ℝ) allEnd) s (hs : s ∈ Icc (0 : ℝ) allEnd) i j :
      |G.driver s.toNNReal (.inl (i,j)) - G.driver a.toNNReal (.inl (i,j))| ≤
        2 * noiseLevel := restart_bound (fun t ht ↦ hw t ht i j) ha hs
  have hp' := hp (fun s hs i ↦ hx s ⟨hs.1,hs.2.trans hT⟩ i)
    (fun s hs i j ↦ hw s ⟨hs.1,hs.2.trans hT⟩ i j)
  have hi {s : ℝ} (hs : s ∈ Icc (0 : ℝ) allEnd) :
      G.input s = strictPastInput (W).world s hist ω :=
    input_from_native_history P B hB allEnd W ω hgood allEnd s hs
  have hrow : ∀ i, (P).outputs i = true → ∀ j,
      |mindRelation (G.state acquisitionEnd) i j| ≤ D := by
    intro i hi j
    have he := (hp' acquisitionEnd ⟨acquisitionEnd.coe_nonneg,le_rfl⟩).2.2 i j
    rw [role_dose_absent P B hB allEnd W ω cut (inputJump π none) (targetJump π none)
      acquisitionEnd.coe_nonneg (fun s _ j ↦ congrFun (display_model π none s) j) i j
      (fun s _ ↦ no_demo_role_absent π i hi s), sub_zero] at he
    exact he.trans (acquisition_error_le π none)
  refine ⟨hrow, ?_⟩
  have hblank : ∀ i, mindActivity (G.state acquisitionEnd) i ≤
      roleBlankBound P 1 relationCap (2 * noiseLevel)
        ((acquisitionEnd : ℝ) - blankStart) := by
    apply role_blank_bound P B hB allEnd W ω blankStart.coe_nonneg
      (by norm_num [blankStart, acquisitionEnd]) (by norm_num [relationCap])
      (by norm_num [noiseLevel]) (by norm_num [noiseLevel]) (acquisition_numbers π).2.2.2.2.le
      (by norm_num [parameters, relationCap])
    · exact fun s hs i ↦ hx s ⟨hs.1,hs.2.trans hT⟩ i
    · intro s hs i
      exact hxr blankStart ha s ⟨blankStart.coe_nonneg.trans hs.1,hs.2.trans hT⟩ i
    · exact fun s hs i j ↦ (hp' s ⟨blankStart.coe_nonneg.trans hs.1.le,hs.2⟩).1 i j |>.le
    · intro s hs i
      rw [hi ⟨blankStart.coe_nonneg.trans hs.1.le,hs.2.trans hT⟩]
      exact world_blank π none B hs hist ω i
  have hqclose : relationCap + J < queryCap := by
    have hh := (query_numbers π).1
    norm_num [relationCap,queryCap] at hh ⊢
    linarith
  have hcap := role_query_cap P B hB allEnd W ω acquisitionEnd queryLength rfl
    (by norm_num [queryCap]) (by norm_num [noiseLevel]) (by norm_num [noiseLevel])
    (acquisition_numbers π).2.2.2.2.le
    (fun s hs i ↦ hx s ⟨hs.1,hs.2.trans htime⟩ i)
    (fun s hs i j ↦ by
      simpa only [Real.toNNReal_coe] using hwr acquisitionEnd
        ⟨acquisitionEnd.coe_nonneg,hT⟩ s
        ⟨acquisitionEnd.coe_nonneg.trans hs.1,hs.2.trans htime⟩ i j)
    (fun s hs i ↦ by
      rw [hi ⟨acquisitionEnd.coe_nonneg.trans hs.1.le,hs.2.trans htime⟩]
      exact world_post_bound π none B hs.1 hist ω i)
    (fun i j ↦ (hp' acquisitionEnd ⟨acquisitionEnd.coe_nonneg,le_rfl⟩).1 i j |>.le) hqclose
  have hchange : ∀ s ∈ Icc (acquisitionEnd : ℝ) (acquisitionEnd + queryLength : ℝ≥0),
      ∀ i j, |mindRelation (G.state s) i j - mindRelation (G.state acquisitionEnd) i j| ≤ J := by
    intro s hs i j
    apply (hcap s hs i j).2.trans
    unfold queryChange roleQueryChange
    apply add_le_add _ le_rfl
    have hs' : s ≤ (acquisitionEnd : ℝ) + queryLength := hs.2
    exact mul_le_mul_of_nonneg_left (by linarith)
      (roleQueryRate_nonneg P (by norm_num) (by norm_num [queryCap]))
  have hnone := native_no_event_prefix (G.native allEnd false)
    (a := (acquisitionEnd : ℝ)) (d := (acquisitionEnd + queryLength : ℝ≥0)) (by
      intro t ht hfirst i
      change (if (P).outputs i then
        G.reads.output (physicalReadState i (G.realPath t)) - (P).action else -1) < 0
      split_ifs with hout
      · have hne : i ≠ π 2 := by
          have hh : i = π 3 ∨ i = π 4 := by simpa [parameters] using hout
          rcases hh with rfl | rfl <;> simp [π.injective.eq_iff]
        have hinput : ∀ s ∈ Ioc (acquisitionEnd : ℝ) t, ∀ j,
            |G.input s j - roleCueInput P (π 2) j| ≤ (P).a := by
          intro s hs j
          rw [hi ⟨acquisitionEnd.coe_nonneg.trans hs.1.le,(hs.2.trans ht.2).trans htime⟩]
          apply world_query π none B hs.1 hist ω _ j
          intro n τ k he hτ
          have he' := ((E).support_record_event_iff allEnd false n ω τ k).mp he
          exact hs.2.trans (hfirst n τ k he' hτ)
        have hscore := role_query_left_prefix P B hB allEnd W ω i (π 2) hne
          acquisitionEnd.coe_nonneg ht (by norm_num [noiseLevel]) (by norm_num [noiseLevel])
          hD hJ (acquisition_numbers π).2.2.2.2.le
          (fun s hs j ↦ hx s ⟨hs.1,hs.2.trans htime⟩ j)
          (fun s hs j ↦ hxr acquisitionEnd ⟨acquisitionEnd.coe_nonneg,hT⟩ s
            ⟨acquisitionEnd.coe_nonneg.trans hs.1,hs.2.trans htime⟩ j)
          hchange (hrow i hout) (hblank i) hinput
        have hmargin := (read_numbers_of_error π (δ := queryError π) le_rfl).2.1
        change roleLeftScore P 1 (D + J) _ _ < (P).action at hmargin
        linarith
      · norm_num)
  intro n τ i hτ he
  exact hnone n τ i hτ (((E).support_record_event_iff allEnd false n ω τ i).mp he)

end
end MindFormal.PageRole
