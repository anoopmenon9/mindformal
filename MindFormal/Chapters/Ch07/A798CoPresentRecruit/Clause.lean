import MindFormal.Chapters.Ch07.A798CoPresentRecruit.Blank
import MindFormal.Chapters.Ch07.A798CoPresentRecruit.Exchange
import MindFormal.Chapters.Ch07.A798CoPresentRecruit.Price
import MindFormal.Chapters.Ch07Concepts
import MindFormal.Chapters.Ch07Concepts.A718AcquiredConcepts.AcquiredHolding
import MindFormal.Chapters.Ch07Concepts.CoholdingSourcePrice
import MindFormal.Chapters.Ch07Concepts.CoholdingEnergy
import MindFormal.Chapters.Ch07Concepts.A699Shared.SeedPrograms
import MindFormal.Example.A699Shared.AcquiredPoolBattery
import MindTag

set_option linter.style.header false

/-! 10.16: co-present thoughts recruit a whole only when writing has a seed and
the learned input clears the pool. -/

namespace MindFormal.A798CoPresentRecruit
noncomputable section
open Set MeasureTheory CoholdingExample AccessibleOutcome
open scoped NNReal BigOperators

/-- 10.16.1; L798. Co-present thoughts can recruit an unfed dormant content
through both writers of II at the finite experience count. (C1): on every
admitted instance, a receiver whose activity and presence are held at the
coholding vector a with constant gain m and fixed drive U has the complete II row,
both writers, exactly coholdRow and no other; from a zero row
W_ij(t)=a_j k_i(1-e^{-m d_i t}) with d_i=(1-beta)|a|^2+beta a_i; an unfed receiver
(U=0, a_i>0) has k_i=beta a_i/d_i>0, so its link from every co-active member is
positive at every t>0, the prediction writer's price (1-beta)|a|^2 in its
denominator; the same theorem at receiver j gives the return link. (C2): the
episode count reaching l+eps exactly, and the uniform complete-row count. The
witness program: three contents coheld at 1/5 with zero drive from the zero
bank acquire every link 1/10 by the complete writer, d=24/125, limit 3/16, one
uninterrupted episode at the (C2) count. Native, on every admitted
constant-noise mind with independent positive innovations: a finite-energy
activity-only comparison solving the full reflected equations, closing the box
test, keeping both native guards negative, whose links at the end of formation
clear l and whose reads clear the bar by the corridor width, gives the actual
mind those links and reads with both clocks empty, at chance at least
p0^2 exp(-energy)>0. Native, on the homogeneous family
(ReLU, beta 9/10, floor 17/1000, cost 1/10, c=r, constant gain, no primary
delivery, quiet native focus, independent positive constant noise on every
coordinate, plain start): for every finite complete writer program with strict
full-pool held margins (positive targets for the contents to be recruited,
negative surplus for those to stay out, none of them the cue), a positive bar,
read window and cue pulse give a native battery whose entrance has the explicit
positive product/energy price and whose reads succeed with conditional chance
at least 1-eps; and for every rate-one family member the witness program's
unfed wholes are recruited: the member's probe brings both wholes to awareness
and holds them, each whole's probe brings back the member, joint chance at
least price*(1-eps)>0. Steps: none. -/
@[clause "10.16" 1]
theorem result_10_16_1_L798 :
    (type_of% (@result_10_16_clause_1)) ∧
    (type_of% (@result_10_16_clause_2)) ∧
    (type_of% (@A699Shared.SeedComparisons.help_program_bank)) ∧
    (type_of% (@help_dose_count)) ∧
    (type_of% (@certified_recruitment)) ∧
    (type_of% (@A699Shared.acquired_pool_battery)) ∧
    (type_of% (@A718AcquiredConcepts.acquired_helping_family)) :=
  ⟨@result_10_16_clause_1, @result_10_16_clause_2,
    @A699Shared.SeedComparisons.help_program_bank, @help_dose_count, @certified_recruitment,
    @A699Shared.acquired_pool_battery, @A718AcquiredConcepts.acquired_helping_family⟩

/-- 10.16.2; L798. The seed probability (C6). On the homogeneous family from the
plain start, for the (C5) ramp comparison of any coholding vector a with ramp
time t0, any presentation U and every positive constant amplitude e: if the raw
radius b closes the box test 2b exp(2 L_K H)<delta at the printed L_K (the
maximum of L_x, L_r, L_W, L_v) with box X=A+delta<2, then the certified coholding
event (both native clocks quiet, the complete state within delta of the
comparison, both writers, III, D4 and the reflection retained) has probability at
least p0^2 exp(-E)>0, p0 the product over all N+N^2+N original sources of
(4/pi)(e^{-a_c}-e^{-9a_c}/3), a_c=pi^2 e^2 H/(8b^2), E the activity control
energy; such a radius exists; E<=sum_i H[a_i/t0+nu(1+a_i)]^2/e^2 without the
quadrature. The same price holds at L_K for every finite-energy activity-only
comparison solving the full reflected equations (several blocks), and on every
admitted constant-noise mind with independent positive amplitudes s_c, any
controlled comparison, the box Lipschitz constant and quiet guards, with the
anisotropic product. The witness's seed has its strictly positive explicit price
below the actual event. Steps: none. -/
@[clause "10.16" 2]
theorem result_10_16_2_L798 :
    (type_of% (@ConceptPreparation.native_source_ramp_price)) ∧
    (type_of% (@ConceptPreparation.sourceRampError_small_radius)) ∧
    (type_of% (@ConceptPreparation.total_activity_energy_bound)) ∧
    (type_of% (@source_corridor_price)) ∧
    (type_of% (@CoholdingCertificate.rawTube_native_price)) ∧
    (type_of% (@A718AcquiredConcepts.paid_seed_holding)) ∧
    (∀ a : ℝ, BrownianAbsorption.lowerFactor a =
      4 / Real.pi * (Real.exp (-a) - Real.exp (-9 * a) / 3)) :=
  ⟨@ConceptPreparation.native_source_ramp_price,
    @ConceptPreparation.sourceRampError_small_radius,
    @ConceptPreparation.total_activity_energy_bound, @source_corridor_price,
    @CoholdingCertificate.rawTube_native_price, @A718AcquiredConcepts.paid_seed_holding,
    fun _ ↦ rfl⟩

/-- 10.16.3; L798. Repeated presentation alone supplies no uniform recruitment
count. The witness: the admitted homogeneous mind on two contents (every
parameter set nu, m, rate; c=r; beta=9/10>0; independent positive constant noise
on every coordinate), the member 0 presented with input 93/182000 and the blank
1 unfed. The entering state is an exact noise-free balance (every complete drift
coordinate zero): member activity and trace 1/20 with self-link 453/9100, the
blank's activity, trace, row and column zero. For every horizon H, every eta>0
and kappa>0 there is e0>0 such that at every amplitude in (0,e0] a measurable
event of chance at least 1-eta keeps both native clocks empty and, on the whole
of [0,H], the blank's activity and every link to or from it below kappa. Hence
for every count n of presentations of length l, every link level and every p>0,
some admitted positive amplitude makes recruitment by nl (the blank aware at bar
1/50 or one of its links at the level) less likely than p. Steps: none. -/
@[clause "10.16" 3]
theorem result_10_16_3_L798 :
    (∀ (P : Parameters) (e : ℝ), assembledDrift (coefficients 2 P e) blankInput 0 blankEntry = 0) ∧
    blankInput 1 = 0 ∧ 0 < blankInput 0 ∧
    mindActivity blankEntry 1 = 0 ∧ mindTrace blankEntry 1 () = 0 ∧
    (∀ j, mindRelation blankEntry 1 j = 0) ∧ (∀ j, mindRelation blankEntry j 1 = 0) ∧
    0 < mindActivity blankEntry 0 ∧ 0 < mindTrace blankEntry 0 () ∧
    (∀ (P : Parameters) (e : ℝ) (r : Unit → ℝ), (coefficients 2 P e).presence r = r ()) ∧
    (∀ (P : Parameters) (e : ℝ), (coefficients 2 P e).β = 9 / 10) ∧
    (∀ (P : Parameters) (e : ℝ), 0 < e → InstanceAdmission (mind 2 P e)) ∧
    (∀ (P : Parameters) (e : ℝ) (z : PhysicalState 2 1 Unit Unit) (i : Fin 2),
      (mind 2 P e).reads.guards true z i =
        min (mindActivity z.val i - 1 / 50) (mindActivity z.val i - 2)) ∧
    (type_of% (@blank_small_noise)) ∧ (type_of% (@blank_no_uniform_count)) := by
  refine ⟨blank_drift_zero, by simp [blankInput], by norm_num [blankInput],
    by simp [blankEntry, mindActivity], by simp [blankEntry, mindTrace],
    fun j ↦ by simp [blankEntry, mindRelation], fun j ↦ by simp [blankEntry, mindRelation],
    by norm_num [blankEntry, mindActivity], by norm_num [blankEntry, mindTrace],
    fun P e r ↦ coefficients_presence 2 P e r, fun P e ↦ coefficients_beta 2 P e,
    fun P _ he ↦ admission 2 P he, fun P e z i ↦ focus_guard 2 P e z i,
    @blank_small_noise, @blank_no_uniform_count⟩

/-- 10.16.4; L798. Repeated presentation alone supplies no privileged choice among
exchangeable dormant contents. On the homogeneous family (every parameter set,
every positive constant amplitude, any completed original ground, plain start,
learning throughout), for any calendar presenting the candidates K equally and
any read that relabels with them (measurable on the complete window), the events
"a is the unique recruited candidate" are equiprobable over a in K, pairwise
disjoint, and each has chance at most 1/|K|. In particular for the read
"linked both ways at level l to every member at the window's end", members
outside K. Steps: none. -/
@[clause "10.16" 4]
theorem result_10_16_4_L798 :
    (type_of% (@exchangeable_recruit)) ∧ (type_of% (@exchangeable_link_recruit)) :=
  ⟨@exchangeable_recruit, @exchangeable_link_recruit⟩

end
end MindFormal.A798CoPresentRecruit
