import MindFormal.Chapters.Ch07.A804CoPresentRepair.Transfer
import MindFormal.Chapters.Ch07.A804CoPresentRepair.Members
import MindFormal.Chapters.Ch07.A804CoPresentRepair.Native
import MindFormal.Chapters.Ch07.A798CoPresentRecruit.Price
import MindFormal.Chapters.Ch07Concepts
import MindFormal.Chapters.Ch07Concepts.CoholdingSourcePrice
import MindFormal.Chapters.Ch07Concepts.CoholdingEnergy
import MindFormal.Chapters.Ch07Concepts.A718AcquiredConcepts.AcquiredHolding
import MindTag

set_option linter.style.header false

/-! 10.16, S802's repairs. -/

namespace MindFormal.A798CoPresentRecruit
noncomputable section

/-- 10.16.1; L804 (S802's repair). Co-present thoughts can recruit an unfed dormant
content through both writers of II at the finite experience count, the conclusion
derived from the printed certificates (C1)-(C8) at a given mind. On every admitted
constant-noise mind of the declared subclass (ReLU transform, no residue,
D(u,q,v)=u+q/8, c(r)=r at one rate λ, constant gain m, identity response) at all its
free constants σ, g, β∈[0,1), ν, λ, m, value rates, horizons and axes, with diagonal
loading of strictly positive, possibly unequal, amplitudes s_c, plain start, native
guards negative while every activity is below 2: let presentation U be held on
[0,cT] and the query input u_Q after it; let an activity-only finite-energy
comparison solve the full reflected equations with ramp activity a_j r(t) (C5),
stay in the box with margin δ and activities below X<2, its relation controls zero,
and let the raw radius close the box test 2b exp(2L_K H)<δ at the printed L_K (C6).
If (C3)-(C4) hold, (K_ref A_i+F_i+3√N b)e^{A_i} ≤ ε_W with
A_i=m{((1-β)√N X+β)D_x+(1-β)|a|D_p}, F_i=m{((1-β)U+βX)D_p+β|a|D_x},
D_x=|a|t0/2+√N ε_x cT, D_p=D_x+|a|/λ, and the count l+ε_W ≤ coholdRow at cT (C2);
if x* is the fixed point of the query target at G=coholdRow(cT) (C7) with
L=(N+1)‖G‖_∞/σ<1, entry and caps max(X_in,1-g)+4b_x<X and G_max+d_W<K1, and each read
clears its bar, α+E_Q<x*_i with E_Q=Xe^{-ν(1-L)(H-cT)}+((N+1)NXd_W/σ+4b_x)/(1-L),
d_W=ε_W+m(H-cT)F_W+b_W, F_W=(1-β)X(U_Q+NK1X)+βX(X+K1) (C8): then the actual mind
has, with both native clocks empty, every certified link at least l at cT and every
read above α at H, with chance at least p0^2 exp(-E)(1-q_Q), q_Q the sum over the
selected sources of 2exp(-b^2/(2s_c^2(H-cT))). Proved: the corridor through cT, the
formation rows (C4) by Gronwall on the row error with the lags (C3), the read (C8)
by the reflected scalar comparison and the decay envelope, the query budgets
independent of the seed at cT. Retained: (C1) the complete row, both writers, an
unfed receiver's positive link from every co-active member with the prediction
writer's price; (C2) the count; the witness (three contents at 1/5, the complete
writer, one episode) built, in the subclass, and admitted with its native battery
recruiting both wholes forward and in return. Steps: none. -/
@[clause "10.16" 1]
theorem result_10_16_1_L804 :
    (type_of% (@recruit_native)) ∧
    (type_of% (@recruit_pathwise)) ∧
    (type_of% (@formation_rows)) ∧
    (type_of% (@query_read)) ∧
    (type_of% (@budget_keeps_mass)) ∧
    (type_of% (@result_10_16_clause_1)) ∧
    (type_of% (@result_10_16_clause_2)) ∧
    (type_of% (@help_dose_count)) ∧
    (type_of% (@coholding_hom)) ∧
    (type_of% (@A718AcquiredConcepts.acquired_helping_family)) :=
  ⟨@recruit_native, @recruit_pathwise, @formation_rows, @query_read, @budget_keeps_mass,
    @result_10_16_clause_1, @result_10_16_clause_2, @help_dose_count, @coholding_hom,
    @A718AcquiredConcepts.acquired_helping_family⟩

/-- 10.16.2; L804 (S802's repair). The seed probability (C6) with the box test
closed at a valid rectangular box constant. On every admitted constant-noise mind
whose loading is diagonal with strictly positive, possibly unequal, amplitudes s_c:
for any constant L valid for the complete drift on the δ-neighbourhood of a
finite-energy activity-only comparison that solves the full reflected equations
(its native guards negative there), 2b exp(2LH) < δ gives the certified coholding
event (both native clocks empty, the complete state within δ of the comparison)
chance at least p0^2 exp(-E) > 0, p0 the product over every original source of
(4/π)(e^{-a_c} - e^{-9a_c}/3), a_c = π² s_c² H/(8b²), E the activity control
energy. The printed L_K = max(L_x, L_r, L_W, L_v), with L_x = ν[1+(N+1)N(X+K)/σ],
L_r = 2λ, L_W = m{(1-β)(U+2NKX+NX²)+β(3X+K)},
L_v = η_max{R+NX(2λ+1/τ_min)V+XN(2λ+1/τ_min)(V+X)}, is such a constant for every
member of the declared subclass (ReLU transform, no residue, D(u,q,v)=u+q/8, c(r)=r at
one rate λ, constant gain m, identity response) at all its free constants σ, g,
β∈(0,1), ν, λ, m, value rates and horizons and value axes, for inputs bounded by U
with primary delivery bounded by R; so on every such member, from a comparison in
the box with margin δ and activities below X < 2, the price holds at L_K. The CT1
family is such a member. Retained: the price on the (C5) ramp, a closing radius,
the energy's no-quadrature bound, the witness's paid seed. Steps: none. -/
@[clause "10.16" 2]
theorem result_10_16_2_L804 :
    (type_of% (@box_native_price)) ∧
    (type_of% (@hom_drift_difference)) ∧
    (type_of% (@hom_native_price)) ∧
    (type_of% (@coholding_hom)) ∧
    (type_of% (@ConceptPreparation.native_source_ramp_price)) ∧
    (type_of% (@ConceptPreparation.sourceRampError_small_radius)) ∧
    (type_of% (@ConceptPreparation.total_activity_energy_bound)) ∧
    (type_of% (@A718AcquiredConcepts.paid_seed_holding)) ∧
    (∀ a : ℝ, BrownianAbsorption.lowerFactor a =
      4 / Real.pi * (Real.exp (-a) - Real.exp (-9 * a) / 3)) :=
  ⟨@box_native_price, @hom_drift_difference, @hom_native_price, @coholding_hom,
    @ConceptPreparation.native_source_ramp_price,
    @ConceptPreparation.sourceRampError_small_radius,
    @ConceptPreparation.total_activity_energy_bound, @A718AcquiredConcepts.paid_seed_holding,
    fun _ ↦ rfl⟩

end
end MindFormal.A798CoPresentRecruit
