import MindTag
import MindFormal.Chapters.Ch18.A641Awareness.Director
import MindFormal.Chapters.Ch18.A641Awareness.MessageDirections
import MindFormal.Chapters.Ch18.A641Awareness.WordWrites
import MindFormal.Run.A641Awareness.DirectorComparison

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory DirectorComparison
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

omit [Finite J] in
/-- IC1.1 and IC1.3 are read on each actual complete history. Both
endpoints use the full transformed pool and rectify their own target.
The complete coordinate identities include both II writers, all III
kinds and horizons, original innovations, D4 and the physical floor. -/
@[clause "21.13" 1]
theorem result_21_13_1_accounting_L645
    (control hidden : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (listener : A) (same : hidden.observed.member listener=control.observed.member listener)
    (ω : Ω) (t : ℝ≥0) (i : Fin (N listener)) :
    let I := control.observed.member listener
    let zc := support control.observed listener t ω
    let zh := support hidden.observed listener t ω
    let pc := pool I.activity.σ zc
    let ph := pool I.activity.σ zh
    zh i/ph-zc i/pc=(pc*(zh i-zc i)-zc i*(ph-pc))/(pc*ph) ∧
      target hidden.observed listener t ω i-target control.observed listener t ω i=
        max (zh i/ph-I.activity.g) 0-max (zc i/pc-I.activity.g) 0 := by
  dsimp only
  have hpc : 0< pool (control.observed.member listener).activity.σ
      (support control.observed listener t ω) :=
    pool_pos _ _ (control.observed.member listener).activity.σ_pos
      (fun _ ↦ (control.observed.member listener).transform.nonneg _)
  have hph : 0< pool (control.observed.member listener).activity.σ
      (support hidden.observed listener t ω) := by
    have h := pool_pos _ (support hidden.observed listener t ω)
      (hidden.observed.member listener).activity.σ_pos
      (fun _ ↦ (hidden.observed.member listener).transform.nonneg _)
    simpa only [same] using h
  constructor
  · field_simp [hpc.ne',hph.ne']
    ring
  · simp only [target,normalizedTarget,same]

omit [Finite J] in
/-- The director-task histories retain the complete IC1.1 accounting,
including signed II writes, every III coordinate and actual innovations. -/
@[clause "21.13" 1]
theorem result_21_13_1_writers_L645
    (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB) :
    (∀ a ω (t : ℝ) (i j : Fin (N a)),
      writer E a ω t.toNNReal (.inl (i,j))=
        meanForce E a ω i t*meanPresence E a ω j t-
          loss E a ω i t*meanWeight E a ω i j t) ∧
    (∀ᵐ ω ∂μ,∀ H : ℝ≥0,∃ k : ℕ,H ≤ (E.equations.window k).time ω ∧
      ∀ a (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)),
        IntervalIntegrable (fun t : ℝ ↦ writer E a ω t.toNNReal c) volume 0 H ∧
        ∀ t : ℝ≥0,t ≤ H → (E.observed.path a t ω c)=
          E.observed.path a 0 ω c+
          (∫ s in (0:ℝ)..(t:ℝ),writer E a ω s.toNNReal c)+
          innovation E k a c ω t+E.observed.push a t ω c) :=
  result_21_11_1_L645 E

/-- IC1.4--5 and the actual native IC1.6 comparison on one paid joint
event. Complete-target convolution gives the reference deficit; primitive
read moduli subtract the entire moving value-bank difference and both
original-noise errors. Earlier correct-score exclusions are derived from
these computed expressions. All-rival and release tests then identify the
actual hidden look and the two first correct-selection times. -/
@[clause "21.13" 2]
theorem result_21_13_2_native_L645
    (E : Bool → CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (H : ℝ≥0) (listener : A) (correct motor : Fin (N listener))
    (D : ActivityFamilyBounds E (fun _ ↦ listener) (fun _ ↦ correct) H)
    (M : DirectorComparison.Moduli D)
    (hc hr hp : Fin 1 → ℝ) (ic ir ip : Fin 2 → ℝ)
    (tc : ∀ ω ∈ D.enclosure,GivenHistoryRecords.WindowTests (E false).observed H listener ω
      (fun _ : Fin 1 ↦ correct) hc hr hp)
    (ti : ∀ ω ∈ D.enclosure,GivenHistoryRecords.WindowTests (E true).observed H listener ω
      (fun q : Fin 2 ↦ if q=0 then motor else correct) ic ir ip)
    (ctlower : 0 ≤ hc 0-hr 0) (hilower : 0 ≤ ic 1-ir 1)
    (clearControl : ∀ ω ∈ D.enclosure,∀ t : ℝ≥0,t ≤ H → t< hc 0-hr 0 →
      M.controlCeiling ω t<((E false).observed.member listener).reads.actionBar)
    (clearHidden : ∀ ω ∈ D.enclosure,∀ t : ℝ≥0,t ≤ H → t< ic 1-ir 1 →
      M.controlCeiling ω t-M.gap ω t<((E false).observed.member listener).reads.actionBar)
    (separation : hc 0+hr 0< ic 1-ir 1) :
    ∃ good : Set Ω,MeasurableSet good ∧ 1-D.price ≤ μ.real good ∧
      ∀ ω ∈ good,
        (∀ t : ℝ≥0,t ≤ H →
          deficit (E:=E) (listener:=listener) M.d ω t ≤ lower D false ω t-upper D true ω t ∧
          M.gap ω t ≤ GivenHistoryRecords.score (E false).observed H listener ω t correct-
            GivenHistoryRecords.score (E true).observed H listener ω t correct) ∧
        (∃ t,(GivenHistoryRecords.search (E true).observed H listener ω 0).event=some (t,motor) ∧
          |t-ic 0| ≤ ir 0) ∧
        (hc 0-hr 0 ≤ identification (E false) listener correct ω ∧
          identification (E false) listener correct ω ≤ hc 0+hr 0) ∧
        (ic 1-ir 1 ≤ identification (E true) listener correct ω ∧
          identification (E true) listener correct ω ≤ ic 1+ir 1) ∧
        identification (E false) listener correct ω< identification (E true) listener correct ω ∧
        ∀ b t,(E b).observed.input t ω=(E b).receipts.emit t
          (fun a ↦ actionPast t ((E b).observed.records ⌈t⌉₊ ω a false).val) ω := by
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨good,hgm,hsub,hprob,hbound⟩ := D.certificate
  refine ⟨good,hgm,hprob,?_⟩
  intro ω hω
  have hen := hsub hω
  have comparison (t : ℝ≥0) (ht : t ≤ H) := M.pointwise ω hen t ht
    (fun b ↦ hbound ω hω b t ht)
  obtain ⟨ct,hce,hcr,hct⟩ := GivenHistoryRecords.windows_of_tests (E false).observed H listener ω
    (fun _ : Fin 1 ↦ correct) hc hr hp (tc ω hen) 0
  obtain ⟨it,hie,hir,hit⟩ := GivenHistoryRecords.windows_of_tests (E true).observed H listener ω
    (fun q : Fin 2 ↦ if q=0 then motor else correct) ic ir ip (ti ω hen) 1
  have hic : (GivenHistoryRecords.search (E true).observed H listener ω 1).event=some (it,correct) := by
    simpa using hie
  have hctb := abs_le.mp hct
  have hitb := abs_le.mp hit
  have cbr := identification_bracket (E false) H listener ω correct ctlower ((tc ω hen).hH 0)
    ⟨ct,⟨by linarith,by linarith⟩,0,hce⟩ (by
      intro t ht
      have htH : t ≤ H := ht.2.le.trans (by linarith [(tc ω hen).hH 0,(tc ω hen).radius_nonnegative 0])
      have hh := (comparison ⟨t,ht.1⟩ htH).2.2
      exact hh.trans_lt (clearControl ω hen ⟨t,ht.1⟩ htH ht.2))
  have ibr := identification_bracket (E true) H listener ω correct hilower ((ti ω hen).hH 1)
    ⟨it,⟨by linarith,by linarith⟩,1,hic⟩ (by
      intro t ht
      have htH : t ≤ H := ht.2.le.trans (by linarith [(ti ω hen).hH 1,(ti ω hen).radius_nonnegative 1])
      have hh := comparison ⟨t,ht.1⟩ htH
      have hc := clearHidden ω hen ⟨t,ht.1⟩ htH ht.2
      have hg : M.gap ω ⟨t,ht.1⟩ ≤
          GivenHistoryRecords.score (E false).observed H listener ω t correct-
            GivenHistoryRecords.score (E true).observed H listener ω t correct := hh.2.1
      have hu : GivenHistoryRecords.score (E false).observed H listener ω t correct ≤
          M.controlCeiling ω ⟨t,ht.1⟩ := hh.2.2
      rw [M.same]
      linarith only [hg,hu,hc])
  obtain ⟨gt,hge,hgr,hgt⟩ := GivenHistoryRecords.windows_of_tests (E true).observed H listener ω
    (fun q : Fin 2 ↦ if q=0 then motor else correct) ic ir ip (ti ω hen) 0
  refine ⟨fun t ht ↦ ⟨(comparison t ht).1,(comparison t ht).2.1⟩,
    ⟨gt,by simpa using hge,hgt⟩,cbr,ibr,?_,fun b t ↦ (E b).receipts.actual t ω⟩
  linarith [cbr.2,ibr.1]

end
end MindFormal.A641Awareness
