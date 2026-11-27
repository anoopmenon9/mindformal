import MindFormal.Chapters.Ch19.MeaningTimes
set_option linter.style.header false

namespace MindFormal.Awareness
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]

/-- AS2.1 for a member of the constructed group, from its existing
full-history sign set. Each declared carrier belongs to that member. -/
theorem meaning_reads_group {H : ℝ} (D : PhysicalGroupData A H N n T Λ)
    (bar : A → ℝ) (t : HorizonTime H) (a : A) (cue : Fin (N a))
    (carriers : Finset (Fin (N a))) :
    let m := fun i ↦ groupHistoryMargin D bar t ⟨a,i⟩
    ((0 : WithBot ℝ) ≤ roleMargin .cue cue carriers m ↔ ⟨a,cue⟩ ∈ groupAware D bar t) ∧
    ((0 : WithBot ℝ) ≤ roleMargin .meaning cue carriers m ↔
      ∃ i ∈ carriers, ⟨a,i⟩ ∈ groupAware D bar t) ∧
    ((0 : WithBot ℝ) ≤ roleMargin .recognized cue carriers m ↔
      ⟨a,cue⟩ ∈ groupAware D bar t ∧ ∃ i ∈ carriers, ⟨a,i⟩ ∈ groupAware D bar t) := by
  rw [group_history_sign_set_additive_floor_corner]
  exact role_signs cue carriers _

/-- AS2.5's complete current-role table, including a missing carrier in
some members. The recognized role takes its minimum inside each member. -/
theorem group_role_table {H : ℝ} (D : PhysicalGroupData A H N n T Λ)
    (bar : A → ℝ) (t : HorizonTime H) (role : Role)
    (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a))) :
    let m := fun a ↦ roleMargin role (cue a) (carriers a)
      (fun i ↦ groupHistoryMargin D bar t ⟨a,i⟩)
    ((0 : WithBot ℝ) ≤ Finset.univ.inf' Finset.univ_nonempty m ↔ ∀ a, 0 ≤ m a) ∧
    (Finset.univ.sup' Finset.univ_nonempty m < 0 ↔ ∀ a, m a < 0) ∧
    ((0 : WithBot ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty m ↔ ∃ a, 0 ≤ m a) :=
  aligned_carrier_awareness _

def groupActivityMargin (E : AdmittedGroup Ω A N n T Λ J) (bar : A → ℝ)
    (t : ℝ≥0) (ω : Ω) (a : A) (i : Fin (N a)) : ℝ :=
  mindActivity (((E.data.globalData ω).path a) t).val i - bar a

theorem groupActivityMargin_continuous (E : AdmittedGroup Ω A N n T Λ J)
    (bar : A → ℝ) (ω : Ω) (a : A) (i : Fin (N a)) :
    Continuous (fun t ↦ groupActivityMargin E bar t ω a i) := by
  change Continuous (fun t ↦ (((E.data.globalData ω).path a) t).val (.inr (.inl i)) - bar a)
  exact (((continuous_apply _).comp continuous_subtype_val).comp
    ((E.data.globalData ω).path a).continuous).sub continuous_const

theorem groupGuard_continuous (E : AdmittedGroup Ω A N n T Λ J)
    (bar : A → ℝ) (ω : Ω) (role : Role) (a : A) (cue i : Fin (N a)) :
    Continuous (fun t ↦ roleGuard role cue (groupActivityMargin E bar t ω a) i) := by
  cases role
  · exact groupActivityMargin_continuous E bar ω a cue
  · exact groupActivityMargin_continuous E bar ω a i
  · exact (groupActivityMargin_continuous E bar ω a cue).min
      (groupActivityMargin_continuous E bar ω a i)

/-- AS2.6's first entry somewhere in the group, on its actual global path. -/
def groupAnyTime (E : AdmittedGroup Ω A N n T Λ J) (bar : A → ℝ) (role : Role)
    (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a))) :
    Ω → WithTop ℝ≥0 :=
  nativeTime (fun t ω (p : (a : A) × roleCarriers role (cue a) (carriers a)) ↦
    roleGuard role (cue p.1) (groupActivityMargin E bar t ω p.1) p.2) (fun _ ↦ 0)

/-- AS2.6's first simultaneous entry. Its finite guards choose one
carrier per member and take the minimum of their current role margins. -/
def groupAllTime (E : AdmittedGroup Ω A N n T Λ J) (bar : A → ℝ) (role : Role)
    (cue : (a : A) → Fin (N a)) (carriers : (a : A) → Finset (Fin (N a))) :
    Ω → WithTop ℝ≥0 :=
  nativeTime (fun t ω (choice : (a : A) → roleCarriers role (cue a) (carriers a)) ↦
    Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ roleGuard role (cue a) (groupActivityMargin E bar t ω a) (choice a))) (fun _ ↦ 0)

theorem groupAnyTime_le_iff (E : AdmittedGroup Ω A N n T Λ J) (bar : A → ℝ)
    (role : Role) (cue : (a : A) → Fin (N a))
    (carriers : (a : A) → Finset (Fin (N a))) (ω : Ω) (H : ℝ≥0) :
    groupAnyTime E bar role cue carriers ω ≤ H ↔ ∃ t ≤ H, ∃ a,
      (0 : WithBot ℝ) ≤ roleMargin role (cue a) (carriers a) (groupActivityMargin E bar t ω a) := by
  unfold groupAnyTime
  rw [nativeTime_le_iff (fun p : (a : A) × roleCarriers role (cue a) (carriers a) ↦
    groupGuard_continuous E bar ω role p.1 (cue p.1) p.2) H]
  simp only [zero_le, true_and, Sigma.exists, Subtype.exists, roleMargin,
    carrierMargin_nonneg, exists_prop]

theorem groupAllTime_le_iff (E : AdmittedGroup Ω A N n T Λ J) (bar : A → ℝ)
    (role : Role) (cue : (a : A) → Fin (N a))
    (carriers : (a : A) → Finset (Fin (N a))) (ω : Ω) (H : ℝ≥0) :
    groupAllTime E bar role cue carriers ω ≤ H ↔ ∃ t ≤ H, ∀ a,
      (0 : WithBot ℝ) ≤ roleMargin role (cue a) (carriers a) (groupActivityMargin E bar t ω a) := by
  classical
  unfold groupAllTime
  rw [nativeTime_le_iff (fun choice : (a : A) → roleCarriers role (cue a) (carriers a) ↦
    Continuous.finset_inf'_apply Finset.univ_nonempty (fun a _ ↦
      groupGuard_continuous E bar ω role a (cue a) (choice a))) H]
  simp only [zero_le, true_and, Finset.le_inf'_iff, Finset.mem_univ, forall_const,
    roleMargin, carrierMargin_nonneg]
  constructor
  · rintro ⟨t,ht,choice,hc⟩
    exact ⟨t,ht,fun a ↦ ⟨choice a,(choice a).property,hc a⟩⟩
  · rintro ⟨t,ht,h⟩
    choose i hi hm using h
    exact ⟨t,ht,(fun a ↦ ⟨i a,hi a⟩),hm⟩

/-- AS2.6's earliest isolated entry, retaining each declared own-noise
experiment on the common probability space. -/
def soloTime (iso : (a : A) → StateExperiment Ω (N a) (n a) (T a) (Λ a) J)
    (bar : A → ℝ) (role : Role) (cue : (a : A) → Fin (N a))
    (carriers : (a : A) → Finset (Fin (N a))) (ω : Ω) : WithTop ℝ≥0 :=
  Finset.univ.inf (fun a ↦ firstRole (iso a) role (cue a) (carriers a) (bar a) ω)

omit [Nonempty A] in
/-- Exactly the deadline event for the earliest isolated entry. -/
theorem soloTime_le_iff (iso : (a : A) → StateExperiment Ω (N a) (n a) (T a) (Λ a) J)
    (bar : A → ℝ) (role : Role) (cue : (a : A) → Fin (N a))
    (carriers : (a : A) → Finset (Fin (N a))) (ω : Ω) (H : ℝ≥0) :
    soloTime iso bar role cue carriers ω ≤ H ↔ ∃ a, ∃ t ≤ H,
      (0 : WithBot ℝ) ≤ roleMargin role (cue a) (carriers a) (margin (iso a) ω (bar a) t) := by
  rw [soloTime, Finset.inf_le_iff (WithTop.coe_lt_top H)]
  simp only [Finset.mem_univ, true_and]
  exact exists_congr fun a ↦ firstRole_le_iff (iso a) role (cue a) (carriers a) (bar a) ω H

omit [Nonempty A] in
/-- AS2.6's maximum of individual first entries. Earlier visits need
not overlap, so this is separate from groupAllTime. -/
theorem everyone_role_entered_iff
    (runs : (a : A) → StateExperiment Ω (N a) (n a) (T a) (Λ a) J)
    (bar : A → ℝ) (role : Role) (cue : (a : A) → Fin (N a))
    (carriers : (a : A) → Finset (Fin (N a))) (ω : Ω) (H : ℝ≥0) :
    Finset.univ.sup (fun a ↦ firstRole (runs a) role (cue a) (carriers a) (bar a) ω) ≤ H ↔
      ∀ a, ∃ t ≤ H, (0 : WithBot ℝ) ≤
        roleMargin role (cue a) (carriers a) (margin (runs a) ω (bar a) t) := by
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_const]
  exact forall_congr' fun a ↦ firstRole_le_iff (runs a) role (cue a) (carriers a) (bar a) ω H

/-- AS2.6's exactly-when statements for earlier group entry. The common
comparison time is an actual simultaneous time for the all-member form. -/
theorem group_earlier_iff (E : AdmittedGroup Ω A N n T Λ J)
    (iso : (a : A) → StateExperiment Ω (N a) (n a) (T a) (Λ a) J)
    (bar : A → ℝ) (role : Role) (cue : (a : A) → Fin (N a))
    (carriers : (a : A) → Finset (Fin (N a))) (ω : Ω) :
    (groupAnyTime E bar role cue carriers ω < soloTime iso bar role cue carriers ω ↔
      ∃ t : ℝ≥0, (t : WithTop ℝ≥0) < soloTime iso bar role cue carriers ω ∧
        ∃ a, (0 : WithBot ℝ) ≤
          roleMargin role (cue a) (carriers a) (groupActivityMargin E bar t ω a)) ∧
    (groupAllTime E bar role cue carriers ω < soloTime iso bar role cue carriers ω ↔
      ∃ t : ℝ≥0, (t : WithTop ℝ≥0) < soloTime iso bar role cue carriers ω ∧
        ∀ a, (0 : WithBot ℝ) ≤
          roleMargin role (cue a) (carriers a) (groupActivityMargin E bar t ω a)) := by
  constructor
  · constructor
    · intro h
      obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
      obtain ⟨s,hs,hp⟩ := (groupAnyTime_le_iff E bar role cue carriers ω t).mp ht.symm.le
      exact ⟨s,(WithTop.coe_le_coe.mpr hs).trans_lt (ht.symm ▸ h),hp⟩
    · rintro ⟨t,ht,hp⟩
      exact ((groupAnyTime_le_iff E bar role cue carriers ω t).mpr ⟨t,le_rfl,hp⟩).trans_lt ht
  · constructor
    · intro h
      obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
      obtain ⟨s,hs,hp⟩ := (groupAllTime_le_iff E bar role cue carriers ω t).mp ht.symm.le
      exact ⟨s,(WithTop.coe_le_coe.mpr hs).trans_lt (ht.symm ▸ h),hp⟩
    · rintro ⟨t,ht,hp⟩
      exact ((groupAllTime_le_iff E bar role cue carriers ω t).mpr ⟨t,le_rfl,hp⟩).trans_lt ht

omit [Fintype A] [Nonempty A] in
/-- Role presence is monotone in the coordinate sign set. -/
theorem role_present_mono {C : Type*} (role : Role) (cue : C) (carriers : Finset C)
    {m m' : C → ℝ} (hs : ∀ i, 0 ≤ m i → 0 ≤ m' i) :
    (0 : WithBot ℝ) ≤ roleMargin role cue carriers m →
      (0 : WithBot ℝ) ≤ roleMargin role cue carriers m' := by
  have h := role_signs cue carriers m
  have h' := role_signs cue carriers m'
  cases role
  · exact fun hp ↦ h'.1.mpr (hs cue (h.1.mp hp))
  · intro hp
    obtain ⟨i,hi,hp⟩ := h.2.1.mp hp
    exact h'.2.1.mpr ⟨i,hi,hs i hp⟩
  · intro hp
    obtain ⟨hc,i,hi,hp⟩ := h.2.2.mp hp
    exact h'.2.2.mpr ⟨hs cue hc,i,hi,hs i hp⟩

end
end MindFormal.Awareness
