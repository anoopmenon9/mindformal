import MindFormal.Chapters.Ch11.PageConsequences.Chain
import MindFormal.Chapters.Ch11.PageReductions.TellingCalendar
import MindFormal.Chapters.Ch11.PageReductions.RoleCalendarCertificate
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory Page Filter PageReductions PageReductions.Flat PageReductions.Telling
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N K J : ℕ}

set_option maxHeartbeats 800000 in
-- Full finite-coordinate dynamics require this elaboration budget.
/-- TR4 name recall: the imported complete native telling/read bill,
conditioned on the full surviving certificate, with every T2/T3 margin. -/
theorem name_conditional (P : Flat.Parameters N)
    (B : EquationGround Ω (Flat.Coord N)) (hB : CompletedEquationGround B)
    (H T h : ℝ≥0) (hT : 0 < T) (hh : 0 < h) (hH : T + h ≤ H)
    (n : ℕ) (d b : ℝ) (hd : 0 < d) (hb : 0 ≤ b)
    (names : Fin 4 ↪ Fin N) {U X K0 K1 M bx bw bqx bqw sx sw : ℝ}
    (hU : 0 ≤ U) (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hM : 0 ≤ M)
    (hbx : 0 < bx) (hbw : 0 < bw) (hbqx : 0 < bqx) (hbqw : 0 < bqw)
    (hsat : P.saturated = false) (hres : P.residue = 0)
    (hnx : ∀ i, P.noise (.inr (.inl i)) = sx)
    (hnw : ∀ i j, P.noise (.inl (i, j)) = sw)
    (hX : 1 - P.activity.g + 2 * (bx + bqx) < X)
    (hatt : X < P.attention) (hact : X < P.action)
    (hclose : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j,
      Flat.firstOrderMatrix P (pulseCut (calendarStart (n := n) d b) (calendarEnd d b))
        (pulseJump (calendarValue names U))
        (pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (calendarValue names U k)))
        i j t + Flat.linkError P U X K0
        (jumpVariation (pulseCut (calendarStart (n := n) d b) (calendarEnd d b))
          (pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (calendarValue names U
            k))) T)
        bx bw T < K0)
    (hrow : ∀ i, ∑ j, |Flat.firstOrderMatrix P
      (pulseCut (calendarStart (n := n) d b) (calendarEnd d b)) (pulseJump (calendarValue names
        U))
      (pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (calendarValue names U k)))
      i j T| ≤ M)
    (hL : Query.rate N P.activity.σ M < 1)
    (hqclose : K0 + P.gain * h * Query.force P P.activity.σ X K1 + bqw < K1) :
    let a := calendarStart (n := n) d b
    let z := calendarEnd (n := n) d b
    let v := calendarValue (n := n) names U
    let W := queryWorld P B a z v (fun k i ↦ (calendar_bounds names hU k i).1) T (names 1)
    let G := fun i j ↦ Flat.firstOrderMatrix P (pulseCut a z) (pulseJump v)
      (pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (v k))) i j T
    let Δ := Flat.linkError P U X K0
      (jumpVariation (pulseCut a z)
        (pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (v k))) T) bx bw T
    let η := (Query.rate N P.activity.σ M)^2/(1-Query.rate N P.activity.σ M)+
      M*P.activity.g/P.activity.σ+N*M^2/P.activity.σ^2
    let EQ := Query.queryError P X K1 Δ M bqx bqw h
    let E := Flat.experimentWorld P B hB H W
    ∀ q, q ≠ names 1 →
      4*P.activity.σ*(P.activity.g+P.awareness+η+EQ) < G q (names 1) →
      ∀ prior : Set Ω, 0 < B.μ.real prior →
      1-(min 1 (Flat.tubePrice N sx sw bx bw T)+
        Flat.tubePrice N sx sw bqx bqw h)/B.μ.real prior ≤
      reliability B.μ prior {ω | P.awareness <
        mindActivity ((E.supportHistory ω).state (T+h)) q} := by
  let := B.probability
  dsimp only
  intro q hq margin prior hp
  obtain ⟨A,hm,mass,native⟩ := Telling.calendar_certificate P B hB H T h hT hh hH
    n d b hd hb names hU hK0 hK1 hM hbx hbw hbqx hbqw hsat hres hnx hnw
    hX hatt hact hclose hrow hL hqclose
  exact certificate_reliability B.μ A _ prior hm (by linarith) (by
    filter_upwards [native] with ω hω hA
    exact ((hω hA).2.2.2 q hq).1 margin) hp

set_option maxHeartbeats 800000 in
-- Full finite-coordinate dynamics require this elaboration budget.
/-- TR4 routing and literal copying: the imported original prepared native
calendar gives a joint conditional factor, including exact freshness and
the first actual answer. Its price is retained before conditioning. -/
theorem route_copy_conditional (P : Parameters N)
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H h hc a0 h0 l blank : ℝ≥0)
    (ha0 : 0 < a0) (hh0 : 0 < h0) (hh : 0 < h) (hhc : 0 < hc)
    (hH : a0 + h0 + (l + blank) + h + hc ≤ H)
    (oldStart oldEnd : Fin K → ℝ) (oldValue : Fin K → Fin N → ℝ)
    (newStart newEnd : Fin J → ℝ) (newValue : Fin J → Fin N → ℝ)
    (ho0 : ∀ k, 0 ≤ oldStart k) (hon : ∀ k, 0 ≤ newStart k)
    (hoo : ∀ k, oldStart k ≤ oldEnd k) (hno : ∀ k, newStart k ≤ newEnd k)
    (hoe : ∀ k, oldEnd k ≤ a0) (hne : ∀ k, newEnd k ≤ l)
    (hod : Pairwise fun k j ↦ Disjoint (Ioc (oldStart k) (oldEnd k)) (Ioc (oldStart j) (oldEnd
      j)))
    (hnd : Pairwise fun k j ↦ Disjoint (Ioc (newStart k) (newEnd k)) (Ioc (newStart j) (newEnd
      j)))
    (hsat : P.saturated = false) (hres : P.residue = 0) (cue right : Fin N)
    (hrcue : right ≠ cue) (hright : P.outputs right = true)
    (hwrong : ∀ i, P.outputs i = true → i ≠ right → i ≠ cue)
    (address : Fin N → Fin N) (F : Finset (Fin N)) (f : Fin N) (hf : f ∈ F)
    {U X K0 K1 K2 M bx bw bqx bqw bc bwc b0 sx sw : ℝ}
    (hU : 0 ≤ U)
    (hold : ∀ k i, 0 ≤ oldValue k i ∧ oldValue k i ≤ U)
    (hnew : ∀ k i, 0 ≤ newValue k i ∧ newValue k i ≤ U)
    (hfresh : ∀ k i, i ∈ F → oldValue k i = 0)
    (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hM : 0 ≤ M)
    (hbx : 0 < bx) (hbw : 0 < bw) (hbqx : 0 < bqx) (hbqw : 0 < bqw)
    (hbc : 0 < bc) (hbwc : 0 < bwc) (hb0 : 0 < b0)
    (hnx : ∀ i, P.noise (.inr (.inl i)) = sx)
    (hnw : ∀ i j, P.noise (.inl (i, j)) = sw)
    (hn : ∀ i ∈ F, ∀ j ∈ F, ∀ c,
      P.noise (ContentPermutation.coord (Equiv.swap i j) c) = P.noise c)
    (hs : ∀ i ∈ F, ∀ j ∈ F, ∀ c,
      P.source (ContentPermutation.coord (Equiv.swap i j) c) = P.source c)
    (hshared : ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ F,
      P.source (.inl (i, j)) = P.source (.inl (i, k)))
    (hX : 1 - P.activity.g + 2 * (bx + bqx + bc) < X) (hatt : X < P.attention) :
    let W0 := Calendar.world P B oldStart oldEnd oldValue (fun k i ↦ (hold k i).1)
    let E0 := experimentWorld P B hB H W0
    let τ0 := Preparation.preparationTime E0 f a0 h0
    let hτ0 := Preparation.preparationTime_stopping E0 f a0 h0
    let holdMax : ∀ k i, 0 ≤ oldValue k i ∧ oldValue k i ≤ max P.activity.σ U :=
      fun k i ↦ ⟨(hold k i).1,(hold k i).2.trans (le_max_right _ _)⟩
    let hnewMax : ∀ k i, 0 ≤ newValue k i ∧ newValue k i ≤ max P.activity.σ U :=
      fun k i ↦ ⟨(hnew k i).1,(hnew k i).2.trans (le_max_right _ _)⟩
    let W := Role.delayedWorld P B τ0 hτ0 oldStart oldEnd oldValue newStart newEnd newValue
      (l+blank) cue address (max P.activity.σ U) (le_max_left _ _) holdMax hnewMax
    let T := fun ω ↦ τ0 ω+(l+blank)
    let a := fun ω ↦ τ0 ω+l
    let cap := a0+h0+(l+blank)
    let cut := fun ω ↦ pulseCut (Role.splice oldStart newStart (τ0 ω)) (Role.splice oldEnd newEnd
      (τ0 ω))
    let inputJump := pulseJump (Sum.elim oldValue newValue)
    let targetJump := pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (Sum.elim
      oldValue newValue k))
    ∀ (_hclose : ∀ ω, ∀ t ∈ Icc (0:ℝ) (T ω), ∀ i j, firstOrderMatrix P (cut ω) inputJump
      targetJump i j t+
      linkError P U X K0 (jumpVariation (cut ω) targetJump (T ω)) bx bw (T ω) < K0)
    (_hrow : ∀ ω, ∀ i, ∑ j, |firstOrderMatrix P (cut ω) inputJump targetJump i j (T ω)| ≤ M)
    (_hL : Query.rate N P.activity.σ M < 1)
    (_hqclose : K0+P.gain*h*Query.force P P.activity.σ X K1+bqw < K1)
    (_ha : ∀ ω, ((a ω):ℝ) ≤ (T ω)-P.pause false)
    (_hLc : Query.blankRate P K0 < 1)
    (_hready : ∀ ω, ∀ t ∈ Icc (((T ω):ℝ)-P.pause false) (T ω),
      Query.blankError P X K0 (2*bx) (t-(a ω)) < P.action)
    (_hleft : ∀ ω, ∀ i, P.outputs i = true → i ≠ right →
      max (firstOrderMatrix P (cut ω) inputJump targetJump i cue (T
        ω)/(4*P.activity.σ)-P.activity.g) 0+
        M*Query.rate N P.activity.σ M/(2*P.activity.σ)+
        Query.pathPrice P X
          (Query.relationError P X K1 (linkError P U X K0 (jumpVariation (cut ω) targetJump (T
            ω)) bx bw (T ω)) bqw h)
          M bqx (Query.blankError P X K0 (2*bx) ((T ω)-(a ω))) < P.action)
    (_hr : ∀ ω, P.action < firstOrderMatrix P (cut ω) inputJump targetJump right cue (T
      ω)/(4*P.activity.σ)-
      P.activity.g-Query.fixedPrice P M-
      Query.latePrice P X
        (Query.relationError P X K1 (linkError P U X K0 (jumpVariation (cut ω) targetJump (T ω))
          bx bw (T ω)) bqw h)
        M bqx h)
    (_hcclose : K1+P.gain*hc*Query.force P P.activity.σ X K2+bwc < K2)
    (_hv : N*K2*X < P.activity.σ) (_hA : 0 < Query.copyTarget P K2 X)
    (_hmargin : P.awareness < Query.copyTarget P K2 X*(1-Real.exp (-P.activity.ν*hc))-4*bc)
    (_hpreClose : ∀ t ∈ Icc (0:ℝ) (a0+h0), ∀ i j,
      firstOrderMatrix P (pulseCut oldStart oldEnd) (pulseJump oldValue)
          (pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (oldValue k))) i j t+
        linkError P U X K0
          (jumpVariation (pulseCut oldStart oldEnd)
            (pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (oldValue k))) (a0+h0))
          bx bw (a0+h0) < K0) ,
    let E := experimentWorld P B hB H W
    let τ0 := Preparation.preparationTime (experimentWorld P B hB H W0) f a0 h0
    let v := Preparation.driftPrice P (Preparation.freshCeiling P K0 X bx) K0 X
    ∀ prior : Set Ω, 0 < B.μ.real prior →
      1-(min 1 (min 1 (tubePrice N sx sw bx bw cap)+
        min 1 (tubePrice N sx sw bqx bqw h)+min 1 (tubePrice N sx sw bc bwc hc)+
        2*Real.exp (-(b0^2/(2*sw^2*a0)))+
        2*Preparation.normalCDF ((b0+v*a0+v*h0)/(sw*Real.sqrt h0))-1))/B.μ.real prior ≤
          reliability B.μ prior
      {ω | τ0 ω ≤ T ω ∧
        (∀ i ∈ F, ∀ j ∈ F, mindRelation ((E.supportHistory ω).state (τ0 ω)) i j = 0) ∧
        ∃ n : ℕ, ∃ τ : ℝ,
          τ ∈ Icc ((T ω):ℝ) ((T ω)+h) ∧ E.supportRecord H false n ω = (τ,Sum.inl right) ∧
          (∀ m s i, E.supportRecord H false m ω = (s,Sum.inl i) → ((T ω):ℝ) ≤ s → τ ≤ s) ∧
          P.awareness < mindActivity ((E.supportHistory ω).state (τ+hc)) (address right)} := by
  let := B.probability
  dsimp only
  intro hclose hrow hL hqclose ha hLc hready hleft hr hcclose hv hA hmargin hpreClose prior hp
  obtain ⟨A,hm,mass,native⟩ := Flat.role_calendar_certificate P B hB H h hc a0 h0 l blank
    ha0 hh0 hh hhc hH oldStart oldEnd oldValue newStart newEnd newValue ho0 hon hoo hno
    hoe hne hod hnd hsat hres cue right hrcue hright hwrong address F f hf hU hold hnew hfresh
    hK0 hK1 hK2 hM hbx hbw hbqx hbqw hbc hbwc hb0 hnx hnw hn hs hshared hX hatt
    hclose hrow hL hqclose ha hLc hready hleft hr hcclose hv hA hmargin hpreClose
  exact certificate_reliability B.μ A _ prior hm mass native hp

open PageReductions.Query

set_option maxHeartbeats 800000 in
-- Full finite-coordinate dynamics require this elaboration budget.
/-- C2: original query writing and noise bounds produce every individual
settled margin and its full-pool necessary capacity bound. -/
theorem native_capacity (P : Flat.Parameters N) (hsat : P.saturated = false)
    (hres : P.residue = 0) (R : PhysicalGlobalData N 1 Unit Unit)
    (hd : R.data = canonicalPresenceData (Flat.mind P).drift)
    (a h : ℝ≥0) (G : Fin N → Fin N → ℝ) (p : Fin N)
    {X K0 K1 Δ M bx bw : ℝ} (hX : 1 - P.activity.g ≤ X)
    (hK1 : 0 ≤ K1) (hΔ : 0 ≤ Δ) (hM : 0 ≤ M) (hbx : 0 ≤ bx) (hbw : 0 ≤ bw)
    (hG : ∀ i j, 0 ≤ G i j) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N P.activity.σ M < 1)
    (hstart : ∀ i j, |mindRelation (R.state a) i j| ≤ K0)
    (happrox : ∀ i j, |mindRelation (R.state a) i j - G i j| ≤ Δ)
    (hx : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i, mindActivity (R.state r) i ≤ X)
    (hr : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i, mindTrace (R.state r) i () ≤ X)
    (hu : ∀ r ∈ Ioc (a : ℝ) (a + h), R.input r =
      fun i ↦ if i = p then P.activity.σ else 0)
    (hq : ∀ r ∈ Ioc (a : ℝ) (a + h), R.pulse r = 0)
    (hnoise : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i,
      |R.driver r.toNNReal (.inr (.inl i)) - R.driver a (.inr (.inl i))| ≤ bx)
    (hw : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i j,
      |R.driver r.toNNReal (.inl (i, j)) - R.driver a (.inl (i, j))| ≤ bw)
    (hclose : K0 + P.gain * h * force P P.activity.σ X K1 + bw < K1) :
    let error := Query.queryError P X K1 Δ M bx bw h
    ∃ y : Fin N → ℝ, Query.field P.activity.σ P.activity.g G p y=y ∧
      ∀ S : Finset (Fin N), error < P.awareness →
      ((∀ i ∈ S, P.awareness+error < y i) →
        ∀ i ∈ S, P.awareness < mindActivity (R.state (a+h)) i) ∧
      ((∀ i ∈ S, P.awareness ≤ mindActivity (R.state (a+h)) i) →
        (S.card:ℝ)*(P.activity.g+P.awareness-error) < 1) ∧
      ((∃ i ∈ S, y i+error < P.awareness) →
        ¬ ∀ i ∈ S, P.awareness ≤ mindActivity (R.state (a+h)) i) := by
  intro error
  obtain ⟨cap,y,hy,hyb,hm,tube⟩ := Query.query_closed P hsat hres R hd a h G p hX hK1
    hΔ hM hbx hbw hG hrow hL hstart happrox hx hr hu hq hnoise hw hclose
  have enc (i) : |mindActivity (R.state (a+h)) i-y i| ≤ error := by
    exact tube h ⟨h.coe_nonneg,le_rfl⟩ i
  refine ⟨y,hy,?_⟩
  intro S he
  refine ⟨?_,?_,?_⟩
  · intro margins i hi
    linarith [(abs_le.mp (enc i)).1,margins i hi]
  · intro aware
    apply settled_capacity P.activity.σ P.activity.g P.awareness error
      (Query.raw P.activity.σ G p y) y (fun i ↦ mindActivity (R.state (a+h)) i)
      P.activity.σ_pos (fun _ ↦ le_max_right _ _) he S _ aware (fun i _ ↦ enc i)
    intro i hi
    exact (congrFun hy i).symm
  · rintro ⟨i,hi,margin⟩ aware
    linarith [(abs_le.mp (enc i)).2,aware i hi]

end
end MindFormal.PageConsequences
