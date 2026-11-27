import MindFormal.Run.A595Carried.Certificate
import MindFormal.Run.GivenHistoryRecords.Native
import MindFormal.Run.A595Carried.ReleaseLattice

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB}
  {a : A} {H : ℝ≥0}

def completeAct (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (a : A) (H : ℝ≥0) (i : Fin (N a)) : Set Ω :=
  {ω | ∃ k,((E.observed.records H ω a false).val.val k).2=Sum.inl i}

/-- Whole-interval exclusion includes continuations with other acts.
The original-row event is produced from C, rather than assumed. -/
theorem complete_act_exclusion [Countable J] (C : CorridorControl E a H)
    (R : ∀ ω,C.ReadBounds ω false) (i : Fin (N a))
    (quiet : ∀ ω∈C.enclosure,∀ t∈Icc 0 (H:ℝ),
      C.referenceGuard ω false t i< -(R ω).guardL i*C.error) :
    μ.real (completeAct E a H i)≤ C.failure := by
  obtain ⟨good,hm,he,hp,ht⟩ := C.certificate
  have hs : completeAct E a H i⊆goodᶜ := by
    rintro ω ⟨k,hk⟩ hg
    exact (ht ω hg).native_absent false (R ω) i (quiet ω (he hg)) k hk
  have hc := probReal_add_probReal_compl (μ:=μ) hm
  exact (measureReal_mono hs).trans (by linarith)

/-- The actual first native event has the endpoint threshold band under
one joint full-state/read/release certificate. The target's strict dominance
is over every represented output and the whole eligible interval. -/
theorem first_endpoint_band (C : CorridorControl E a H) {ω : Ω}
    (htube : C.Tube ω) (R : C.ReadBounds ω false) (i : Fin (N a))
    (hout : (E.observed.member a).reads.outputs i=true)
    {d e : ℝ} (hd : d≤ (E.observed.release a ω false:ℝ))
    (hH : (E.observed.release a ω false:ℝ)≤ H)
    (herr : R.scoreL i*C.error≤ e)
    (mono : MonotoneOn (fun t ↦ C.referenceScore ω false t i) (Icc d (H:ℝ)))
    (rivals : ∀ t∈Icc d (H:ℝ),∀ j,j≠i → (E.observed.member a).reads.outputs j=true →
      (R.scoreL i+R.scoreL j)*C.error<
        C.referenceScore ω false t i-C.referenceScore ω false t j) :
    ((E.observed.member a).reads.actionBar≤ C.referenceScore ω false H i-e →
      ((E.observed.records H ω a false).val.val 0).2=Sum.inl i) ∧
    (((E.observed.records H ω a false).val.val 0).2=Sum.inl i →
      (E.observed.member a).reads.actionBar≤ C.referenceScore ω false H i+e) := by
  let r := E.observed
  let S := r.nativeSearch H ω a false 0
  have hrel : r.nativeRelease H ω a false 0=(r.release a ω false:ℝ) := by
    rw [ObservedContinuation.nativeRelease,(r.nativeSchedule H ω a false).initial_release,
      max_eq_right (r.release a ω false).coe_nonneg]
  have hg (t : ℝ) (j : Fin (N a)) : r.nativeGuard H ω a false t j=
      if (r.member a).reads.outputs j then
        r.nativeScore H ω a false t j-(r.member a).reads.actionBar else -1 := by
    simp only [ObservedContinuation.nativeGuard,ObservedContinuation.nativeScore,
      PhysicalNativeReads.guards,PhysicalNativeReads.scores,ContinuousMap.coe_mk,
      Bool.false_eq_true,ite_false]
  have winner {t : ℝ} {j : Fin (N a)} (he : S.event=some (t,j)) : j=i := by
    have ha := S.attained t j he
    have ht0 : 0≤ t := (r.release a ω false).coe_nonneg.trans (hrel ▸ ha.1)
    have htH : t∈Icc 0 (H:ℝ) := ⟨ht0,ha.2.1⟩
    have htd : t∈Icc d (H:ℝ) := ⟨hd.trans (hrel ▸ ha.1),ha.2.1⟩
    have hoj : (r.member a).reads.outputs j=true := by
      by_contra hn
      have h := ha.2.2
      rw [hg,ite_eq_right hn] at h
      norm_num at h
    have hjbar : (r.member a).reads.actionBar≤ r.nativeScore H ω a false t j := by
      have h := ha.2.2
      rw [hg,ite_eq_left hoj] at h
      linarith
    by_contra hji
    have hgap := rivals t htd j hji hoj
    have hsi := abs_le.mp (htube.score false R htH i)
    have hsj := abs_le.mp (htube.score false R htH j)
    have hlt : r.nativeScore H ω a false t j<r.nativeScore H ω a false t i := by
      linarith [hsi.1,hsj.2]
    have hiqual : 0≤ r.nativeGuard H ω a false t i := by
      rw [hg,ite_eq_left hout]
      linarith
    exact (not_le_of_gt hlt) (S.maximal t j he i hiqual)
  constructor
  · intro hl
    have hs' := (abs_le.mp (htube.score false R ⟨H.coe_nonneg,le_rfl⟩ i)).1
    have hq : 0≤ r.nativeGuard H ω a false H i := by
      rw [hg,ite_eq_left hout]
      linarith
    obtain ⟨t,j,he,_⟩ := native_qualified_by S ⟨by rw [hrel]; exact hH,le_rfl⟩ i hq
    have hj := winner he
    subst j
    rw [r.native_record_slot]
    change (match S.event with | none => emptyActionSlot _ | some p => (p.1,Sum.inl p.2)).2=Sum.inl i
    rw [he]
  · intro he
    rw [r.native_record_slot] at he
    change (match S.event with | none => emptyActionSlot _ | some p => (p.1,Sum.inl p.2)).2=Sum.inl i at he
    cases hs : S.event with
    | none => simp [hs,emptyActionSlot] at he
    | some p =>
      have hp : p.2=i := by
        simpa only [hs,Sum.inl.injEq] using he
      have ha := S.attained p.1 p.2 hs
      have ht0 := (r.release a ω false).coe_nonneg.trans (hrel ▸ ha.1)
      have hts := abs_le.mp (htube.score false R ⟨ht0,ha.2.1⟩ i)
      have hqual := ha.2.2
      rw [hp,hg,ite_eq_left hout] at hqual
      have hm := mono ⟨hd.trans (hrel ▸ ha.1),ha.2.1⟩ ⟨hd.trans hH,le_rfl⟩ ha.2.1
      linarith [hts.2]

omit [IsProbabilityMeasure μ] in
/-- Inherited releases, subsequent native pauses and literal timed records
are carried through this induction. The premise is support of the complete
actual run, including each returned delivery, at its successive releases. -/
theorem actual_habit (r : ObservedContinuation μ ℱ A N n V Λ J)
    (a : A) (H : ℝ≥0) (ω : Ω) (k : ℕ) (d : ℝ)
    (hd : r.nativeRelease H ω a false k=d) (i : Fin (N a))
    (qualifies : ∀ t∈Icc d (H:ℝ),0≤ r.nativeGuard H ω a false t i)
    (dominates : ∀ t∈Icc d (H:ℝ),∀ j,j≠i → 0≤ r.nativeGuard H ω a false t j →
      r.nativeScore H ω a false t j<r.nativeScore H ω a false t i) :
    ∀ m : ℕ,d+(m:ℝ)*(r.member a).pause false≤ H →
      (r.records H ω a false).val.val (k+m)=
        (d+(m:ℝ)*(r.member a).pause false,Sum.inl i) := by
  have next {l : ℕ} {t : ℝ} {j : Fin (N a)}
      (he : (r.nativeSearch H ω a false l).event=some (t,j)) :
      r.nativeRelease H ω a false (l+1)=t+(r.member a).pause false := by
    have ht := (r.nativeSearch H ω a false l).attained t j he
    unfold ObservedContinuation.nativeRelease
    rw [(r.nativeSchedule H ω a false).next_release l t j he]
    have hd : (r.release a ω false:ℝ)≤ t := (le_max_right _ _).trans ht.1
    exact max_eq_left (by linarith [r.pause_positive a false])
  have mark (l : ℕ) {t : ℝ} (hl : r.nativeRelease H ω a false l=t)
      (ht : t∈Icc d (H:ℝ)) :
      (r.nativeSearch H ω a false l).event=some (t,i) :=
    RetellingSeparation.event_at_release (r.nativeSearch H ω a false l) hl ht.2 i
      (qualifies t ht) (dominates t ht)
  have events : ∀ m : ℕ,d+(m:ℝ)*(r.member a).pause false≤ H →
      (r.nativeSearch H ω a false (k+m)).event=
        some (d+(m:ℝ)*(r.member a).pause false,i) := by
    intro m
    induction m with
    | zero =>
      intro ht
      simpa only [Nat.add_zero,Nat.cast_zero,zero_mul,add_zero] using
        mark k hd ⟨le_rfl,by simpa using ht⟩
    | succ m ih =>
      intro ht
      have hprev : d+(m:ℝ)*(r.member a).pause false≤ H := by
        push_cast at ht
        nlinarith [r.pause_positive a false]
      have hrel : r.nativeRelease H ω a false (k+(m+1))=
          d+((m+1:ℕ):ℝ)*(r.member a).pause false := by
        rw [show k+(m+1)=(k+m)+1 by omega,next (ih hprev)]
        push_cast
        ring
      exact mark _ hrel ⟨le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (r.pause_positive a false).le),ht⟩
  intro m hm
  rw [r.native_record_slot,events m hm]

omit [IsProbabilityMeasure μ] in
/-- Exact record version, including deferral after the last eligible
release and every later slot. No unlisted target act can increase the count. -/
theorem actual_habit_complete (r : ObservedContinuation μ ℱ A N n V Λ J)
    (a : A) (H : ℝ≥0) (ω : Ω) (k : ℕ) (d : ℝ)
    (hd : r.nativeRelease H ω a false k=d) (i : Fin (N a))
    (qualifies : ∀ t∈Icc d (H:ℝ),0≤ r.nativeGuard H ω a false t i)
    (dominates : ∀ t∈Icc d (H:ℝ),∀ j,j≠i → 0≤ r.nativeGuard H ω a false t j →
      r.nativeScore H ω a false t j<r.nativeScore H ω a false t i) :
    ∀ m : ℕ,(r.records H ω a false).val.val (k+m)=
      if d+(m:ℝ)*(r.member a).pause false≤ H then
        (d+(m:ℝ)*(r.member a).pause false,Sum.inl i) else emptyActionSlot _ := by
  classical
  let θ := (r.member a).pause false
  have hp : 0<θ := r.pause_positive a false
  have next {l : ℕ} {t : ℝ}
      (he : (r.nativeSearch H ω a false l).event=some (t,i)) :
      r.nativeRelease H ω a false (l+1)=t+θ := by
    have ht := (r.nativeSearch H ω a false l).attained t i he
    unfold ObservedContinuation.nativeRelease
    rw [(r.nativeSchedule H ω a false).next_release l t i he]
    have hdt : (r.release a ω false:ℝ)≤ t := (le_max_right _ _).trans ht.1
    exact max_eq_left (by linarith)
  have late (l : ℕ) (hl : (H:ℝ)<r.nativeRelease H ω a false l) :
      (r.nativeSearch H ω a false l).event=none := by
    cases he : (r.nativeSearch H ω a false l).event with
    | none => rfl
    | some p =>
      have ht := (r.nativeSearch H ω a false l).attained p.1 p.2 he
      linarith [ht.1,ht.2.1]
  have mark (l : ℕ) (t : ℝ) (hl : r.nativeRelease H ω a false l=t)
      (ht : t∈Icc d (H:ℝ)) : (r.nativeSearch H ω a false l).event=some (t,i) :=
    RetellingSeparation.event_at_release _ hl ht.2 i (qualifies t ht) (dominates t ht)
  have events : ∀ m : ℕ,(r.nativeSearch H ω a false (k+m)).event=
      if d+(m:ℝ)*θ≤ H then some (d+(m:ℝ)*θ,i) else none := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero,Nat.cast_zero,zero_mul,add_zero]
      split_ifs with hH
      · exact mark k d hd ⟨le_rfl,hH⟩
      · exact late k (by rw [hd]; exact lt_of_not_ge hH)
    | succ m ih =>
      have hnat : k+(m+1)=(k+m)+1 := by omega
      by_cases hprev : d+(m:ℝ)*θ≤ H
      · have he : (r.nativeSearch H ω a false (k+m)).event=some (d+(m:ℝ)*θ,i) := by
          simpa only [ite_eq_left hprev] using ih
        have hrel : r.nativeRelease H ω a false (k+(m+1))=d+((m+1:ℕ):ℝ)*θ := by
          rw [hnat,next he]
          push_cast
          ring
        split_ifs with hH
        · exact mark _ _ hrel ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp.le),hH⟩
        · exact late _ (by rw [hrel]; exact lt_of_not_ge hH)
      · have hcur : ¬d+((m+1:ℕ):ℝ)*θ≤ H := by
          push_cast
          nlinarith
        rw [ite_eq_right hcur,hnat]
        exact (r.nativeSchedule H ω a false).terminal (k+m)
          (by simpa only [ObservedContinuation.nativeSearch,NativeSearch.fromResidual,
            ite_eq_right hprev] using ih)
  intro m
  rw [r.native_record_slot,events m]
  split_ifs <;> rfl

omit [IsProbabilityMeasure μ] in
/-- Exact inclusive count on the actual record, not just existence of
a displayed subsequence. -/
theorem actual_habit_count (r : ObservedContinuation μ ℱ A N n V Λ J)
    (a : A) (H : ℝ≥0) (ω : Ω) (k : ℕ) (d : ℝ)
    (hd : r.nativeRelease H ω a false k=d) (hdH : d≤ H) (i : Fin (N a))
    (qualifies : ∀ t∈Icc d (H:ℝ),0≤ r.nativeGuard H ω a false t i)
    (dominates : ∀ t∈Icc d (H:ℝ),∀ j,j≠i → 0≤ r.nativeGuard H ω a false t j →
      r.nativeScore H ω a false t j<r.nativeScore H ω a false t i) :
    {m : ℕ | ((r.records H ω a false).val.val (k+m)).2=Sum.inl i}=
      Set.Iio (1+⌊((H:ℝ)-d)/(r.member a).pause false⌋₊) := by
  rw [← release_lattice_count (r.pause_positive a false) hdH]
  ext m
  rw [Set.mem_ofPred_eq,Set.mem_ofPred_eq,
    actual_habit_complete r a H ω k d hd i qualifies dominates m]
  split_ifs <;> simp_all [emptyActionSlot]

/-- The full original-innovation certificate supplies one good event for
all releases. The support tests are reference inequalities, with the whole
moving input and return discrepancy already paid in C. -/
theorem complete_habit [Countable J] (C : CorridorControl E a H)
    (R : ∀ ω,C.ReadBounds ω false) (k : ℕ) (d : ℝ) (i : Fin (N a))
    (release : ∀ ω∈C.enclosure,E.observed.nativeRelease H ω a false k=d)
    (qualifies : ∀ ω∈C.enclosure,∀ t∈Icc d (H:ℝ),
      (R ω).guardL i*C.error≤ C.referenceGuard ω false t i)
    (rivals : ∀ ω∈C.enclosure,∀ t∈Icc d (H:ℝ),∀ j,j≠i →
      -(R ω).guardL j*C.error≤ C.referenceGuard ω false t j →
        ((R ω).scoreL j+(R ω).scoreL i)*C.error<
          C.referenceScore ω false t i-C.referenceScore ω false t j) :
    ∃ good : Set Ω,MeasurableSet good ∧ 1-C.failure≤ μ.real good ∧
      ∀ ω∈good,∀ m : ℕ,d+(m:ℝ)*(E.observed.member a).pause false≤ H →
        (E.observed.records H ω a false).val.val (k+m)=
          (d+(m:ℝ)*(E.observed.member a).pause false,Sum.inl i) := by
  obtain ⟨good,hm,hge,hp,ht⟩ := C.certificate
  refine ⟨good,hm,hp,?_⟩
  intro ω hω
  have hd0 : 0≤ d := by
    rw [← release ω (hge hω)]
    exact (E.observed.release a ω false).coe_nonneg.trans (le_max_right _ _)
  apply actual_habit E.observed a H ω k d (release ω (hge hω)) i
  · intro t htd
    have htg : t∈Icc 0 (H:ℝ) := ⟨hd0.trans htd.1,htd.2⟩
    have hb := (abs_le.mp ((ht ω hω).guard false (R ω) htg i)).1
    linarith [qualifies ω (hge hω) t htd]
  · intro t htd j hji hj
    have htg : t∈Icc 0 (H:ℝ) := ⟨hd0.trans htd.1,htd.2⟩
    have hb := (abs_le.mp ((ht ω hω).guard false (R ω) htg j)).2
    have hr := rivals ω (hge hω) t htd j hji (by linarith)
    have hi := (abs_le.mp ((ht ω hω).score false (R ω) htg i)).1
    have hj := (abs_le.mp ((ht ω hω).score false (R ω) htg j)).2
    linarith

end
end MindFormal.A595Carried
