import MindFormal.Chapters.Ch11.ConditionalRoutes.Continuation

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

/-! Full-window nonendorsement and a late persistent endorsement, with the
displayed conclusion, NOT, every value and every pool term still moving. -/
namespace MindFormal.ConditionalRoutes.Acquired
noncomputable section
open Set MeasureTheory PageFamily Page
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (B : EquationGround Ω (Coord 11)) (hB : CompletedEquationGround B)
  (negative task : Bool) (ω : Ω)

local notation "E" => experimentWorld parameters B hB horizon (world B negative task)
local notation "G" => StateExperiment.supportHistory (experimentWorld parameters B hB horizon (world B negative task)) ω

set_option maxHeartbeats 500000 in
-- The nested full-run target and two restarted activity comparisons share one proof.
theorem query_scores
    (hi : ∀ t ∈ Icc (0 : ℝ) horizon, (G).input t = strictPastInput (world B negative task).world t
      ((((G).toFinite horizon).coupledHistory false).val) ω)
    (hxnoise : ∀ s ∈ Icc (0 : ℝ) horizon, ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i))| ≤ noiseLevel)
    (hrows : ∀ t ∈ Icc (ready : ℝ) deadline, QueryAt negative ((G).state t))
    (hstart : ∀ i, mindActivity ((G).state ready) i ≤ 1/100000000000000)
    (hoff : ∀ t ∈ Icc (ready : ℝ) deadline, ∀ i, i ∉ queryMask task →
      mindActivity ((G).state t) i ≤ 1/1000000) :
    ∀ t ∈ Icc (ready : ℝ) deadline,
      (G).reads.output (physicalReadState decline ((G).realPath t)) < parameters.action ∧
      (negative ≠ task → (G).reads.output (physicalReadState endorse ((G).realPath t)) < parameters.action) ∧
      (negative = task → answerStart ≤ t →
        parameters.action < (G).reads.output (physicalReadState endorse ((G).realPath t))) := by
  have hDH : (deadline : ℝ) ≤ horizon := by norm_num [deadline,ready,queryLength,horizon]
  have hRH : (ready : ℝ) ≤ horizon := by norm_num [ready,horizon]
  have hcaps := role_activity_trace_caps parameters B hB horizon (world B negative task) ω
    (by norm_num [noiseLevel] : 0 ≤ noiseLevel) acquisition_numbers.2.2.1.le
    (fun s (hs : s ∈ Icc (0 : ℝ) deadline) ↦ hxnoise s ⟨hs.1,hs.2.trans hDH⟩)
  have hn {a s : ℝ} (ha : a ∈ Icc (0 : ℝ) horizon) (hs : s ∈ Icc (0 : ℝ) horizon) i :
      |(G).driver s.toNNReal (.inr (.inl i))-(G).driver a.toNNReal (.inr (.inl i))| ≤ 2*noiseLevel :=
    (abs_sub _ _).trans ((add_le_add (hxnoise s hs i) (hxnoise a ha i)).trans_eq (by ring))
  have hinput {s : ℝ} (hs : s ∈ Ioc (ready : ℝ) deadline) : (G).input s = queryVector task := by
    rw [hi s ⟨ready.coe_nonneg.trans hs.1.le,hs.2.trans hDH⟩]
    exact world_query B negative task hs _ ω
  have hdecline : decline ∉ queryMask task := by
    cases task <;> decide
  have hendorse : endorse ∉ queryMask task := by
    cases task <;> decide
  have hzero (role : Content) (hr : role ∉ queryMask task)
      (hsmall : ∀ s ∈ Icc (ready : ℝ) deadline, ∀ j ∈ queryMask task,
        |mindRelation ((G).state s) role j| ≤ readError) :
      ∀ s ∈ Ioc (ready : ℝ) deadline, (G).target role s = 0 := by
    intro s hs
    have hs0 : s ∈ Icc (0 : ℝ) deadline := ⟨ready.coe_nonneg.trans hs.1.le,hs.2⟩
    change normalizedTarget parameters.activity.σ parameters.activity.g
      (assembledInputs (canonicalPresenceData (mind parameters).drift) ((G).input s) ((G).pulse s) ((G).state s)) role = 0
    rw [hinput hs]
    exact untaught_target ((G).state s) ((G).pulse s) ((G).realPath s).property
      (fun j ↦ (hcaps s hs0 j).1.2) (fun j ↦ (hcaps s hs0 j).2.2)
      (fun i j ↦ ((hrows s ⟨hs.1.le,hs.2⟩).1 i j).le) ((G).pulse_mem s)
      task role hr (hsmall s ⟨hs.1.le,hs.2⟩) (hoff s ⟨hs.1.le,hs.2⟩)
  have hlowScore (role : Content) (hz : ∀ s ∈ Ioc (ready : ℝ) deadline, (G).target role s = 0)
      (t : ℝ) (ht : t ∈ Icc (ready : ℝ) deadline) :
      (G).reads.output (physicalReadState role ((G).realPath t)) < parameters.action := by
    have hx := activity_upper B hB negative task ω role ready.coe_nonneg ht.1
      (L := 0) le_rfl (by norm_num [noiseLevel] : 0 ≤ 2*noiseLevel) (hstart role)
      (fun s hs ↦ (hz s ⟨hs.1,hs.2.trans ht.2⟩).le)
      (fun s hs ↦ hn ⟨ready.coe_nonneg,hRH⟩ ⟨ready.coe_nonneg.trans hs.1,hs.2.trans (ht.2.trans hDH)⟩ role)
    have he := (abs_lt.mp (output_error B hB negative task ω role t)).2
    norm_num [parameters,PageRole.parameters,noiseLevel] at hx he ⊢
    linarith
  have hzN := hzero decline hdecline (fun s hs j _ ↦ (hrows s hs).2.2.2.2 j)
  intro t ht
  refine ⟨hlowScore decline hzN t ht,?_,?_⟩
  · intro hne
    have htask : task = !negative := by cases negative <;> cases task <;> simp_all
    have hzY := hzero endorse hendorse (by
      intro s hs j hj
      apply (hrows s hs).2.2.2.1 j
      simpa only [htask] using hj)
    exact hlowScore endorse hzY t ht
  · intro heq hlate
    have hcueEq : premise negative = premise task := congrArg premise heq
    have hcue : premise task ∈ queryMask task := by
      cases task <;> decide
    have hcueActivity : ∀ s ∈ Icc ((ready : ℝ)+1/10000000) deadline,
        1/10 ≤ mindActivity ((G).state s) (premise task) := by
      intro s hs
      have hact := activity_lower B hB negative task ω (premise task) ready.coe_nonneg hs.1
        (by norm_num : (0 : ℝ) ≤ 16/100) (by norm_num [noiseLevel] : 0 ≤ 2*noiseLevel)
        (by
          intro r hr
          have hr0 : r ∈ Icc (0 : ℝ) deadline := ⟨ready.coe_nonneg.trans hr.1.le,hr.2.trans hs.2⟩
          change _ ≤ normalizedTarget parameters.activity.σ parameters.activity.g
            (assembledInputs (canonicalPresenceData (mind parameters).drift) ((G).input r) ((G).pulse r) ((G).state r)) _
          rw [hinput ⟨hr.1,hr.2.trans hs.2⟩]
          exact displayed_target ((G).state r) ((G).pulse r) ((G).realPath r).property
            (fun j ↦ (hcaps r hr0 j).1.2) (fun j ↦ (hcaps r hr0 j).2.2)
            (fun i j ↦ ((hrows r ⟨hr.1.le,hr.2.trans hs.2⟩).1 i j).le)
            ((G).pulse_mem r) task (premise task) hcue)
        (fun r hr ↦ hn ⟨ready.coe_nonneg,hRH⟩ ⟨ready.coe_nonneg.trans hr.1,hr.2.trans (hs.2.trans hDH)⟩ (premise task))
      exact le_trans (by norm_num [noiseLevel]) hact
    have htarget : ∀ s ∈ Ioc ((ready : ℝ)+1/10000000) t,
        17/1000000000000 ≤ (G).target endorse s := by
      intro s hs
      have hsR : (ready : ℝ) ≤ s := by linarith [hs.1]
      have hs0 : s ∈ Icc (0 : ℝ) deadline := ⟨ready.coe_nonneg.trans hsR,hs.2.trans ht.2⟩
      change _ ≤ normalizedTarget parameters.activity.σ parameters.activity.g
        (assembledInputs (canonicalPresenceData (mind parameters).drift) ((G).input s) ((G).pulse s) ((G).state s)) endorse
      rw [hinput ⟨by linarith [hs.1],hs.2.trans ht.2⟩]
      apply learned_target ((G).state s) ((G).pulse s) ((G).realPath s).property
        (fun j ↦ (hcaps s hs0 j).1.2) (fun j ↦ (hcaps s hs0 j).2.2)
        (fun i j ↦ ((hrows s ⟨hsR,hs0.2⟩).1 i j).le) ((G).pulse_mem s) task (premise task)
      · simpa only [hcueEq] using (hrows s ⟨hsR,hs0.2⟩).2.2.1
      · exact fun j _ ↦ (hrows s ⟨hsR,hs0.2⟩).2.1 endorse j
      · exact hcueActivity s ⟨hs.1.le,hs0.2⟩
    have hact := activity_lower B hB negative task ω endorse
      (a := (ready : ℝ)+1/10000000) (t := t)
      (by linarith [ready.coe_nonneg])
      (by norm_num [answerStart,queryLength] at hlate; linarith)
      (by norm_num : (0 : ℝ) ≤ 17/1000000000000)
      (by norm_num [noiseLevel] : 0 ≤ 2*noiseLevel) htarget
      (fun s hs ↦ hn ⟨by linarith [ready.coe_nonneg],by norm_num [ready,horizon]⟩
        ⟨by linarith [ready.coe_nonneg,hs.1],hs.2.trans (ht.2.trans hDH)⟩ endorse)
    have he := (abs_lt.mp (output_error B hB negative task ω endorse t)).1
    norm_num [parameters,PageRole.parameters,noiseLevel] at hact he ⊢
    linarith

end
end MindFormal.ConditionalRoutes.Acquired
