import MindFormal.Run.A881AcquiredRoutes.QueryRead
import MindFormal.Run.A881AcquiredRoutes.PulsePrefix
import MindFormal.Run.A881AcquiredRoutes.QueryPrefix
set_option linter.style.header false

/-! On the paid formation event both formation records are empty, so the
actual focus search has no event before the read starts. A focus guard that
stays negative through the read then leaves the read without any pulse. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A924MovingReturnRepair
noncomputable section
open Set MeasureTheory A881AcquiredRoutes AccessibleOutcome CountableContinuationRepair
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0} {N n : ℕ}
  {T : Type*} [Fintype T]

/-- The paid seed event's empty records: the actual focus search on the
formation horizon has no event. -/
theorem seed_focus_none (C : ConstantSetting S Ω N n T Unit)
    (y : C(HorizonTime S, MindState (Fin N) n T Unit)) {ε : ℝ} {ω : Ω}
    (hω : ω ∈ seedEvent C y ε) : (C.actual ω).finiteEvent S true 0 = none := by
  have hsol := (physical_coupled_solution ((C.actual ω).toFinite S)).2 true
  rw [hω.1] at hsol
  unfold PhysicalGlobalData.finiteEvent
  cases he : ((((C.actual ω).toFinite S).observe ((C.actual ω).toFinite S).coupledPath
      true).search 0).event with
  | none => rfl
  | some p =>
    have h0 := congrArg (fun h : FiniteActionHistory (Fin N) => h.val 0) hsol
    simp [nativeActionHistory, he, AccessibleOutcome.emptyClocks, emptyHistory,
      emptyActionSlot] at h0

/-- After the empty formation records, a focus guard negative at every read
time leaves no focus event through the end of the read, hence no pulse. -/
theorem quiet_read_pulse (C : ConstantSetting S Ω N n T Unit)
    (y : C(HorizonTime S, MindState (Fin N) n T Unit)) {ε : ℝ} {ω : Ω}
    (hω : ω ∈ seedEvent C y ε)
    (hneg : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      (C.actual ω).reads.guards true ((C.actual ω).realPath (t + S)) i < 0) :
    ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (postSeedPath C ω).pulse t i = 0 := by
  set Gd := C.actual ω with hGd
  have hnone : ((Gd.native ((S + H : ℝ≥0) : ℝ) true).search 0).event = none := by
    rw [physicalGlobal_native_event Gd (S + H) true 0]
    have hc := physicalGlobal_event_censor Gd S (S + H) le_self_add true 0
    rw [seed_focus_none C y hω] at hc
    cases he : Gd.finiteEvent (S + H) true 0 with
    | none => rfl
    | some p =>
      exfalso
      rw [he] at hc
      have hlt : (S : ℝ) < p.1 := by
        by_contra hle
        simp only [censorNativeEvent, not_lt.mp hle, ite_true, reduceCtorEq] at hc
      have hev : ((Gd.native ((S + H : ℝ≥0) : ℝ) true).search 0).event = some (p.1, p.2) := by
        rw [physicalGlobal_native_event Gd (S + H) true 0, he]
      have hat := ((Gd.native ((S + H : ℝ≥0) : ℝ) true).search 0).attained p.1 p.2 hev
      have hle : p.1 ≤ (S : ℝ) + H := by simpa only [NNReal.coe_add] using hat.2.1
      have hn := hneg (p.1 - S) ⟨by linarith, by linarith⟩ p.2
      rw [sub_add_cancel] at hn
      exact absurd hat.2.2 (not_le.mpr hn)
  have hall (k : ℕ) := native_terminal_after (Gd.native ((S + H : ℝ≥0) : ℝ) true) 0 k
    (Nat.zero_le k) hnone
  intro t ht i
  change Gd.pulse (t + S) i = 0
  rw [physicalGlobal_native_focus_field Gd ((S + H : ℝ≥0) : ℝ) (t + S)
    ⟨by linarith [ht.1, S.coe_nonneg], by push_cast; linarith [ht.2]⟩ i]
  simp only [nativeFocusPulse, hall, reduceCtorEq, false_and, exists_false, ite_false]

/-- R5's activity cap on the formation endpoint and the future innovation
tube: actual activity stays below X through the read. Only the endpoint,
the activity innovation budget and the cap are used; no calendar is. -/
theorem read_activity_cap (C : ConstantSetting S Ω N n T Unit) (F : FormationPlan N n T)
    (hd : C.deterministic.data = F.data)
    (y : C(HorizonTime S, MindState (Fin N) n T Unit)) {ε : ℝ} (G : Fin N → Fin N → ℝ)
    (B : ReadCertificate F (y ⟨S, S.coe_nonneg, le_rfl⟩) ε G H) {ω : Ω}
    (hω : ω ∈ seedEvent C y ε)
    (hx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(postSeedPath C ω).driver t.toNNReal (.inr (.inl i))| ≤ B.bx) :
    ∀ t ∈ Icc (0 : ℝ) H, ∀ i, mindActivity ((postSeedPath C ω).state t) i < B.X := by
  intro t ht i
  have hh := (postSeedPath C ω).activity_near_targetConv i (fun s hs => hx s hs i) t ht
  have hm := (postSeedPath C ω).targetConv_le i ht.1
  have he := (abs_le.mp (seed_endpoint C y hω (.inr (.inl i)))).2
  change mindActivity ((postSeedPath C ω).state 0) i -
    mindActivity (y ⟨S, S.coe_nonneg, le_rfl⟩) i ≤ ε at he
  have hg : (postSeedPath C ω).data.activity.g = F.activity.g := by
    have hPd : (postSeedPath C ω).data = F.data := hd
    rw [hPd]
    rfl
  rw [hg] at hm
  have hmx : max (mindActivity ((postSeedPath C ω).state 0) i) (1 - F.activity.g) ≤
      max (mindActivity (y ⟨S, S.coe_nonneg, le_rfl⟩) i + ε) (1 - F.activity.g) :=
    max_le_max (by linarith) le_rfl
  linarith [(abs_le.mp hh).2, B.activity_cap i, B.activity_noise_positive]

/-- R5's printed discharge of the same-q requirement: the activity cap
keeps the attention readout Y below ι, so on the formation event and the
future innovation tube the read has no focus pulse. -/
theorem cap_quiet_pulse (C : ConstantSetting S Ω N n T Unit) (F : FormationPlan N n T)
    (hd : C.deterministic.data = F.data)
    (y : C(HorizonTime S, MindState (Fin N) n T Unit)) {ε : ℝ} (G : Fin N → Fin N → ℝ)
    (B : ReadCertificate F (y ⟨S, S.coe_nonneg, le_rfl⟩) ε G H)
    (hY : ∀ z : NativeReadState n T, z.val.1 < B.X →
      C.mind.reads.attention z < C.mind.reads.attentionBar) {ω : Ω}
    (hω : ω ∈ seedEvent C y ε)
    (hx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(postSeedPath C ω).driver t.toNNReal (.inr (.inl i))| ≤ B.bx) :
    ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (postSeedPath C ω).pulse t i = 0 := by
  apply quiet_read_pulse C y hω
  intro t ht i
  have hact := read_activity_cap C F hd y G B hω hx t ht i
  have hreads : (C.actual ω).reads = C.mind.reads := rfl
  rw [hreads]
  simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, ite_true]
  exact (min_le_right _ _).trans_lt (sub_neg.mpr (hY _ hact))

/-- R5's budget on a read prefix [0,r], with the drive bounded there only. -/
def prefixBudget {F : FormationPlan N n T} {reference : MindState (Fin N) n T Unit}
    {ε : ℝ} {G : Fin N → Fin N → ℝ} (B : ReadCertificate F reference ε G H)
    (P : SharpPath N n T Unit) (hd : P.data = F.data)
    (hentry : ∀ c, |P.state 0 c - reference c| ≤ ε) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) H)
    (hdrive : ∀ t ∈ Icc (0 : ℝ) r, ∀ i, |P.input t i + F.d * P.pulse t i| ≤ B.E)
    (hx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |P.driver t.toNNReal (.inr (.inl i))| ≤ B.bx)
    (hW : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j, |P.driver t.toNNReal (.inl (i, j))| ≤ B.bW) :
    QueryBudget F P G where
  H := r
  X := B.X
  E := B.E
  K := B.K
  εW := B.εW
  bx := B.bx
  bW := B.bW
  E₀ := B.E₀
  horizon_nonnegative := hr.1
  activity_nonnegative := B.activity_nonnegative
  drive_nonnegative := B.drive_nonnegative
  relation_nonnegative := B.relation_nonnegative
  entry_nonnegative := B.entry_nonnegative
  activity_noise_nonnegative := B.activity_noise_positive.le
  coefficients := hd
  entering_bank := by
    intro i j
    exact (abs_sub_le (mindRelation (P.state 0) i j) (mindRelation reference i j) (G i j)).trans
      ((add_le_add (hentry (.inl (i, j))) le_rfl).trans
        (by simpa only [add_comm] using B.entering_bank i j))
  entering_trace := by
    intro i
    have he := (abs_le.mp (hentry (.inr (.inr (.inr (i, ())))))).2
    change mindTrace (P.state 0) i () - mindTrace reference i () ≤ ε at he
    linarith [B.entering_trace i]
  drive_bound := hdrive
  activity_noise := fun t ht => hx t ⟨ht.1, ht.2.trans hr.2⟩
  relation_noise := fun t ht => hW t ⟨ht.1, ht.2.trans hr.2⟩
  relation_cap := fun i j =>
    (add_le_add le_rfl (queryBankError_horizon_mono F B.activity_nonnegative
      B.drive_nonnegative B.relation_nonnegative hr.2)).trans_lt (B.relation_cap i j)
  activity_cap := by
    intro i
    have he := (abs_le.mp (hentry (.inr (.inl i)))).2
    change mindActivity (P.state 0) i - mindActivity reference i ≤ ε at he
    have hg : P.data.activity.g = F.activity.g := by rw [hd]; rfl
    rw [hg]
    exact (add_le_add (max_le_max_right _ (by linarith :
      mindActivity (P.state 0) i ≤ mindActivity reference i + ε)) le_rfl).trans_lt
        (B.activity_cap i)
  contraction := B.contraction

theorem prefixBudget_allowance {F : FormationPlan N n T}
    {reference : MindState (Fin N) n T Unit} {ε : ℝ} {G : Fin N → Fin N → ℝ}
    (B : ReadCertificate F reference ε G H) (P : SharpPath N n T Unit) (hd : P.data = F.data)
    (hentry : ∀ c, |P.state 0 c - reference c| ≤ ε) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) H)
    (hdrive : ∀ t ∈ Icc (0 : ℝ) r, ∀ i, |P.input t i + F.d * P.pulse t i| ≤ B.E)
    (hx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |P.driver t.toNNReal (.inr (.inl i))| ≤ B.bx)
    (hW : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j, |P.driver t.toNNReal (.inl (i, j))| ≤ B.bW) :
    (prefixBudget B P hd hentry hr hdrive hx hW).allowance ≤ B.allowance := by
  change B.E₀ + (((N + 1) * N * B.X *
    queryBankError F r B.X B.E B.K B.εW B.bW / F.activity.σ) + 4 * B.bx) /
      (1 - (N + 1) * rowSumNorm G / F.activity.σ) ≤ B.allowance
  unfold ReadCertificate.allowance ReadCertificate.dT ReadCertificate.dW ReadCertificate.L
  gcongr
  · exact sub_nonneg.mpr B.contraction.le
  · exact F.activity.σ_pos.le
  · have := B.activity_nonnegative
    positivity
  · exact queryBankError_horizon_mono F B.activity_nonnegative B.drive_nonnegative
      B.relation_nonnegative hr.2

/-- R5 stopped at a first event: the comparison is applied only on the
prefix where the calendars agree, and continuity carries the error bound
to the event time itself. The drive bound is used on that prefix only. -/
theorem prefix_tracking {F : FormationPlan N n T}
    {reference : MindState (Fin N) n T Unit} {ε : ℝ} {G : Fin N → Fin N → ℝ}
    (B : ReadCertificate F reference ε G H) (P : SharpPath N n T Unit) (hd : P.data = F.data)
    (hentry : ∀ c, |P.state 0 c - reference c| ≤ ε)
    (hx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |P.driver t.toNNReal (.inr (.inl i))| ≤ B.bx)
    (hW : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j, |P.driver t.toNNReal (.inl (i, j))| ≤ B.bW)
    (R : FrozenQuery F.activity G H) (hdrive : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |R.e t i| ≤ B.E)
    (hR : ∀ i, |mindActivity reference i - R.y 0 i| + ε ≤ B.E₀)
    {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) H)
    (hcalendar : ∀ t ∈ Ico (0 : ℝ) τ, R.e t = fun i => P.input t i + F.d * P.pulse t i) :
    ∀ t ∈ Icc (0 : ℝ) τ, ∀ i, |mindActivity (P.state t) i - R.y t i| ≤ B.allowance := by
  have he : ∀ i, |mindActivity (P.state 0) i - R.y 0 i| ≤ B.E₀ :=
    fun i => (abs_sub_le (mindActivity (P.state 0) i) (mindActivity reference i) (R.y 0 i)).trans
      ((add_le_add (hentry (.inr (.inl i))) le_rfl).trans
        (by simpa only [add_comm] using hR i))
  intro t ht i
  have hprefix : Ico (0 : ℝ) τ ⊆
      {t | |mindActivity (P.state t) i - R.y t i| ≤ B.allowance} := by
    intro u hu
    have huH : u ∈ Icc (0 : ℝ) H := ⟨hu.1, hu.2.le.trans hτ.2⟩
    have hdu : ∀ s ∈ Icc (0 : ℝ) u, ∀ j, |P.input s j + F.d * P.pulse s j| ≤ B.E := by
      intro s hs j
      have hc := congrFun (hcalendar s ⟨hs.1, hs.2.trans_lt hu.2⟩) j
      rw [← hc]
      exact hdrive s ⟨hs.1, hs.2.trans huH.2⟩ j
    let Q := prefixBudget B P hd hentry huH hdu hx hW
    have hh := native_query_tracking F P G Q (R.restrict huH) (by
      intro s hs
      exact hcalendar s ⟨hs.1, hs.2.trans_lt hu.2⟩) he u ⟨hu.1, le_rfl⟩ i
    exact hh.trans (prefixBudget_allowance B P hd hentry huH hdu hx hW)
  have hclosed : IsClosed {t | |mindActivity (P.state t) i - R.y t i| ≤ B.allowance} :=
    isClosed_le (by unfold mindActivity; fun_prop) continuous_const
  have hc := closure_minimal hprefix hclosed
  rw [closure_Ico hτ.1.ne] at hc
  exact hc ht

/-- The printed discharge by strict margins: with the input calendar on
the tube, a comparison held below ι by the full allowance keeps every focus
guard negative up to any first event, so no first event occurs and the read
has no focus pulse. Applies to a focus guard negative below ι. -/
theorem margin_quiet_pulse (C : ConstantSetting S Ω N n T Unit) (F : FormationPlan N n T)
    (hd : C.deterministic.data = F.data)
    (y : C(HorizonTime S, MindState (Fin N) n T Unit)) {ε ι : ℝ} (G : Fin N → Fin N → ℝ)
    (B : ReadCertificate F (y ⟨S, S.coe_nonneg, le_rfl⟩) ε G H)
    (R : FrozenQuery F.activity G H)
    (hguard : ∀ (z : PhysicalState N n T Unit) i, mindActivity z.val i < ι →
      C.mind.reads.guards true z i < 0)
    (hdrive : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |R.e t i| ≤ B.E)
    (hR : ∀ i, |mindActivity (y ⟨S, S.coe_nonneg, le_rfl⟩) i - R.y 0 i| + ε ≤ B.E₀)
    (hmargin : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, R.y t i + B.allowance < ι) {ω : Ω}
    (hω : ω ∈ seedEvent C y ε)
    (hx : ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(postSeedPath C ω).driver t.toNNReal (.inr (.inl i))| ≤ B.bx)
    (hW : ∀ t ∈ Icc (0 : ℝ) H, ∀ i j,
      |(postSeedPath C ω).driver t.toNNReal (.inl (i, j))| ≤ B.bW)
    (hinput : ∀ t ∈ Icc (0 : ℝ) H, (postSeedPath C ω).input t = R.e t) :
    ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (postSeedPath C ω).pulse t i = 0 := by
  set Gd := C.actual ω with hGd
  have hreads : Gd.reads = C.mind.reads := rfl
  have hnone : ((Gd.native ((S + H : ℝ≥0) : ℝ) true).search 0).event = none := by
    rw [physicalGlobal_native_event Gd (S + H) true 0]
    have hc := physicalGlobal_event_censor Gd S (S + H) le_self_add true 0
    rw [seed_focus_none C y hω] at hc
    cases he : Gd.finiteEvent (S + H) true 0 with
    | none => rfl
    | some p =>
      exfalso
      rw [he] at hc
      have hlt : (S : ℝ) < p.1 := by
        by_contra hle
        simp only [censorNativeEvent, not_lt.mp hle, ite_true, reduceCtorEq] at hc
      have hev : ((Gd.native ((S + H : ℝ≥0) : ℝ) true).search 0).event = some (p.1, p.2) := by
        rw [physicalGlobal_native_event Gd (S + H) true 0, he]
      have hat := ((Gd.native ((S + H : ℝ≥0) : ℝ) true).search 0).attained p.1 p.2 hev
      have hle : p.1 ≤ (S : ℝ) + H := by simpa only [NNReal.coe_add] using hat.2.1
      have hfirst : ∀ u i, ((Gd.native ((S + H : ℝ≥0) : ℝ) true).search 0).event =
          some (u, i) → p.1 ≤ u := by
        intro u i hu
        rw [hev] at hu
        exact le_of_eq (congrArg Prod.fst (Option.some.inj hu))
      have hcal : ∀ t ∈ Ico (0 : ℝ) (p.1 - S), R.e t = fun i =>
          (postSeedPath C ω).input t i + F.d * (postSeedPath C ω).pulse t i := by
        intro t ht
        have htH : t ∈ Icc (0 : ℝ) H := ⟨ht.1, by linarith [ht.2]⟩
        rw [hinput t htH]
        funext i
        have hp : Gd.pulse (t + S) i = 0 := global_pulse_before_first Gd hfirst
          ⟨by linarith [ht.1, S.coe_nonneg], by push_cast; linarith [ht.2]⟩
          (by linarith [ht.2]) i
        change R.e t i = R.e t i + F.d * Gd.pulse (t + S) i
        rw [hp, mul_zero, add_zero]
      have htr := prefix_tracking B (postSeedPath C ω) hd (seed_endpoint C y hω) hx hW R hdrive
        hR ⟨by linarith, by linarith⟩ hcal (p.1 - S) ⟨by linarith, le_rfl⟩ p.2
      have hy := hmargin (p.1 - S) ⟨by linarith, by linarith⟩ p.2
      have hact : mindActivity ((postSeedPath C ω).state (p.1 - S)) p.2 < ι := by
        linarith [(abs_le.mp htr).2]
      have hn := hguard (Gd.realPath (p.1 - S + S)) p.2 hact
      rw [sub_add_cancel, ← hreads] at hn
      exact absurd hat.2.2 (not_le.mpr hn)
  have hall (k : ℕ) := native_terminal_after (Gd.native ((S + H : ℝ≥0) : ℝ) true) 0 k
    (Nat.zero_le k) hnone
  intro t ht i
  change Gd.pulse (t + S) i = 0
  rw [physicalGlobal_native_focus_field Gd ((S + H : ℝ≥0) : ℝ) (t + S)
    ⟨by linarith [ht.1, S.coe_nonneg], by push_cast; linarith [ht.2]⟩ i]
  simp only [nativeFocusPulse, hall, reduceCtorEq, false_and, exists_false, ite_false]

end
end MindFormal.A924MovingReturnRepair
