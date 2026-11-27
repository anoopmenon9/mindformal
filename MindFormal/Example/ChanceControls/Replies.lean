import MindFormal.Example.ChanceControls.NativeRaces
import MindFormal.Example.ChanceControls.ScalarRaces
import MindFormal.Example.ChanceControls.Noise
set_option linter.style.header false

/-! Measurable response laws of the complete protocol. A response is an
actual native record in the query window, at any retained index. Failed
innovation paths are included in each law, rather than assigned a label. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set MeasureTheory Protocol
open scoped NNReal BigOperators

abbrev Repetition := Session × Fin 4
abbrev Sample := Plan × Repetition

def occurrence (p : Plan) (q : Fin 3) (r : Repetition) : Trial :=
  ⟨80*r.1.val + 10*r.2.val + ((p.1 r.1 (r.2.castAdd 4)).symm (q.castAdd 7)).val,
    by have := r.1.isLt; have := r.2.isLt
       have := ((p.1 r.1 (r.2.castAdd 4)).symm (q.castAdd 7)).isLt
       omega⟩

theorem occurrence_pair (p : Plan) (q : Fin 3) (r : Repetition) :
    pair p (occurrence p q r) = q.castAdd 7 := by
  have hs := r.1.isLt
  have hb := r.2.isLt
  have hw := ((p.1 r.1 (r.2.castAdd 4)).symm (q.castAdd 7)).isLt
  have hsession : session (occurrence p q r) = r.1 := by
    apply Fin.ext
    dsimp [session, occurrence]
    omega
  have hblock : block (occurrence p q r) = r.2.castAdd 4 := by
    apply Fin.ext
    dsimp [block, occurrence]
    omega
  have hwithin : withinBlock (occurrence p q r) =
      (p.1 r.1 (r.2.castAdd 4)).symm (q.castAdd 7) := by
    apply Fin.ext
    dsimp [withinBlock, occurrence]
    omega
  unfold pair
  rw [hsession,hblock,hwithin,Equiv.apply_symm_apply]

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)

def reply (z : Preparation) (p : Plan) (j : Trial) (i : Fin 2) : Set Ω :=
  {ω | ∃ k : ℕ,
    ((experiment G hG z p).supportRecord horizon false k ω).1 ∈
      Icc (queryStart j) (queryStart j+1) ∧
    ((experiment G hG z p).supportRecord horizon false k ω).2 =
      Sum.inl (command (position (side p j) i))}

theorem reply_measurable (z : Preparation) (p : Plan) (j : Trial) (i : Fin 2) :
    MeasurableSet (reply G hG z p j i) := by
  unfold reply
  simp only [ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  have hk := (experiment G hG z p).support_record_measurable horizon false k
  exact (measurableSet_Icc.preimage hk.fst).inter
    ((measurableSet_singleton _).preimage hk.snd)

theorem reply_disjoint (z : Preparation) (p : Plan) (j : Trial)
    {i l : Fin 2} (hil : i ≠ l) :
    Disjoint (reply G hG z p j i) (reply G hG z p j l) := by
  apply disjoint_left.mpr
  intro ω hi hl
  obtain ⟨n,hn,hni⟩ := hi
  obtain ⟨m,hm,hml⟩ := hl
  let E := experiment G hG z p
  let S := (E.supportHistory ω).native horizon false
  let t := (E.supportRecord horizon false n ω).1
  let u := (E.supportRecord horizon false m ω).1
  have he : (S.search n).event = some (t,command (position (side p j) i)) :=
    (E.support_record_event_iff horizon false n ω t _).mp (Prod.ext rfl hni)
  have hf : (S.search m).event = some (u,command (position (side p j) l)) :=
    (E.support_record_event_iff horizon false m ω u _).mp (Prod.ext rfl hml)
  have hpause : (E.supportHistory ω).pause false = 10 := by
    change mind.pause false = 10
    norm_num [mind, data, RationalMind.toInstance]
  rcases lt_trichotomy n m with h | h | h
  · have hg := native_event_separated S h he hf
    change t+(E.supportHistory ω).pause false ≤ u at hg
    rw [hpause] at hg
    change queryStart j ≤ t ∧ t ≤ queryStart j+1 at hn
    change queryStart j ≤ u ∧ u ≤ queryStart j+1 at hm
    linarith [hn.1,hm.2]
  · subst m
    have hcmd := congrArg Prod.snd (Option.some.inj (he.symm.trans hf))
    have hpos : position (side p j) i = position (side p j) l := by
      apply Fin.ext
      exact congrArg (fun v : Content ↦ v.val) hcmd
    exact hil (position_injective (side p j) hpos)
  · have hg := native_event_separated S h hf he
    change u+(E.supportHistory ω).pause false ≤ t at hg
    rw [hpause] at hg
    change queryStart j ≤ t ∧ t ≤ queryStart j+1 at hn
    change queryStart j ≤ u ∧ u ≤ queryStart j+1 at hm
    linarith [hm.1,hn.2]

theorem good_reply (z : Preparation) (hz : z ≠ 3) (p : Plan) (j : Trial)
    (q : Fin 3) (hq : pair p j = q.castAdd 7) {ω : Ω}
    (hω : GoodRun G hG z p ω) :
    ω ∈ reply G hG z p j (Arithmetic.controlWinner (control z) q) := by
  obtain ⟨t,ht,he⟩ := critical_record G hG z p ω hω hz j q hq
  refine ⟨j.val,?_,?_⟩ <;> rw [he]
  · exact ht

theorem scalar_good_reply (p : Plan) (j : Trial) (q : Fin 3)
    (hq : pair p j = q.castAdd 7) {ω : Ω} (hω : GoodRun G hG 3 p ω) :
    ω ∈ reply G hG 3 p j 0 := by
  obtain ⟨t,ht,he⟩ := scalar_record G hG p ω hω j q hq
  refine ⟨j.val,?_,?_⟩ <;> rw [he]
  · exact ht

end
end MindFormal.ChanceControls.Native
