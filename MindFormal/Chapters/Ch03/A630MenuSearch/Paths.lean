import MindFormal.Run.A630MenuSearch.Inspection
import MindTag
set_option linter.style.header false
namespace MindFormal.A630MenuSearch
noncomputable section
open Set
variable {N M : ℕ} {g f : ℝ → Fin N → ℝ} {H r : ℝ}
/-- 03.21.5. SF1.2: independently declared menu/order/value/aspiration, all native rivals,
current-score ties at release and the empty-acceptance branch. On the initially unqualified
branch, initial_priority_path_iff derives the exact time/priority test by continuity. -/
@[clause "03.21" 5]
theorem result_03_21_5_L634 (D : DeclaredMenu M) (embed : Fin M ↪ Fin N)
    (S : NativeSearch g f r H) :
    nativeChoice S = D.first.map embed ↔
      match D.first with
      | none => ∀ t ∈ Icc r H, ∀ i, g t i < 0
      | some i => pathCriterion g f r H (embed i) :=
  satisficer_path_iff D embed S
/-- 03.21.6. SF1.7: the actual native winner maximizes the independently declared value exactly
when its least reachable fraction and fixed priority do. The held comparison retains output
masks, unreachable rivals, finite deadlines and unequal inherited starts/requirements. -/
@[clause "03.21" 6]
theorem result_03_21_6_L634 (mask : Fin N → Bool) (bar ν : ℝ)
    (T z need U : Fin N → ℝ) (hν : 0 < ν)
    (hs : ∀ i, mask i = true → z i < need i)
    (S : NativeSearch (fun t i ↦ if mask i then f t i - bar else -1) f 0 H)
    (calibration : ∀ t ∈ Icc 0 H, ∀ i, mask i = true →
      (bar ≤ f t i ↔ need i ≤ referenceActivity ν (T i) (z i) t)) :
    (∃ i, nativeChoice S = some i ∧ ∀ j, mask j = true → U j ≤ U i) ↔
      ∃ i, MaskedFractionWinner mask T z need i ∧
        passageTime ν (T i) (z i) (need i) ≤ H ∧
        ∀ j, mask j = true → U j ≤ U i :=
  held_optimizer_iff mask bar ν T z need U hν hs S calibration
/-- 03.21.7. SF1.5: under the printed no-outside-action prefix exclusion, native agreement is
equivalent to earlier terminal failures and acceptance during the first declared acceptable
inspection. Empty qualifying sets and finite endpoint equality are included; no condition is
placed after choice. -/
@[clause "03.21" 7]
theorem result_03_21_7_L634 (D : DeclaredMenu M) (embed : Fin M ↪ Fin N)
    (P : InspectionProtocol g H (D.order.toEmbedding.trans embed))
    (S : NativeSearch g f 0 H) (m : Fin M)
    (accepts : D.aspiration m ≤ D.value (D.order m))
    (earlier : ∀ k < m, D.value (D.order k) < D.aspiration k)
    (ν : ℝ) (T z : Fin M → ℝ) (need : Fin M → Option ℝ) (hν : 0 < ν)
    (starts : ∀ k h, need k = some h → z k < h)
    (held : ∀ k t, t ∈ Icc (P.start k) (P.finish k) →
      (0 ≤ g t (embed (D.order k)) ↔ ∃ h, need k = some h ∧
        h ≤ referenceActivity ν (T k) (z k) (t - P.start k))) :
    nativeChoice S = D.first.map embed ↔
      (∀ k < m, ∀ h, need k = some h →
        referenceActivity ν (T k) (z k) (P.finish k - P.start k) < h) ∧
      (∃ h, need m = some h ∧
        h ≤ referenceActivity ν (T m) (z m) (P.finish m - P.start m)) :=
  sequential_declared_iff D embed P S m accepts earlier ν T z need hν starts held
end
end MindFormal.A630MenuSearch
