import MindFormal.Run.A640Settings.GainTangent

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Settings
noncomputable section
open Filter
open scoped BigOperators Topology
variable {C Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

/-- Precisely the local smooth common-mode holds of MS1.3. These are
primitive derivatives and the full local ODEs, with a common entering
state and zero entering bank. No forecast, gain or writer difference
is a field. The drive derivative factors through input and pulse,
expressing D_v=0 while preserving both of those arguments. -/
structure SmoothRatePair (d : MindDriftData C n Unit Λ) (η' : Fin n → ℝ) (b : Fin n)
    (u q : ℝ → C → ℝ) (hi lo : ℝ → MindState C n Unit Λ) where
  initial : hi 0=lo 0
  zero_bank : ∀ j k a, mindValue (lo 0) j k a=0
  single_rate : ∀ k, k≠b → η' k=d.η k
  high_ode : ∀ᶠ t in 𝓝 0, HasDerivAt hi (assembledDrift {d with η := η'} (u t) (q t) (hi t)) t
  low_ode : ∀ᶠ t in 𝓝 0, HasDerivAt lo (assembledDrift d (u t) (q t) (lo t)) t
  input_velocity : C → ℝ
  pulse_velocity : C → ℝ
  input_derivative : HasDerivAt u input_velocity 0
  pulse_derivative : HasDerivAt q pulse_velocity 0
  identity_response : ∀ k, d.response (d.reward (u 0)) k=d.reward (u 0) k
  primary_positive : ∀ k, 0 < d.reward (u 0) k
  delivery_velocity : Fin n → ℝ
  delivery_derivative : ∀ k, HasDerivAt (fun t ↦ d.reward (u t) k) (delivery_velocity k) 0
  high_gamma_velocity : C → ℝ
  low_gamma_velocity : C → ℝ
  high_gamma_derivative : ∀ j, HasDerivAt (fun t ↦ assembledPresenceRate d (hi t) j-
    d.presence (mindTrace (hi t) j)/d.τ ()) (high_gamma_velocity j) 0
  low_gamma_derivative : ∀ j, HasDerivAt (fun t ↦ assembledPresenceRate d (lo t) j-
    d.presence (mindTrace (lo t) j)/d.τ ()) (low_gamma_velocity j) 0
  drive_derivative : C → (ℝ×ℝ) →L[ℝ] ℝ
  drive_smooth : ∀ i, HasFDerivAt (fun z : (ℝ×ℝ)×(Fin n → Unit → ℝ) ↦ d.drive z.1.1 z.1.2 z.2)
    ((drive_derivative i).comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (Fin n → Unit → ℝ))) ((u 0 i,q 0 i),0)
  presence_derivative : C → (Λ → ℝ) →L[ℝ] ℝ
  presence_smooth : ∀ j, HasFDerivAt d.presence (presence_derivative j) (mindTrace (lo 0) j)
  presence_correct : ∀ j v, presence_derivative j v=∑ l, d.presenceDerivative (mindTrace (lo 0) j) l*v l
  gain_derivative : (Unit → Fin n → ℝ) →L[ℝ] ℝ
  gain_smooth : HasFDerivAt d.gain gain_derivative (fun _ k ↦ d.reward (u 0) k)

namespace SmoothRatePair
variable {d : MindDriftData C n Unit Λ} {η' : Fin n → ℝ} {b : Fin n}
  {u q : ℝ → C → ℝ} {hi lo : ℝ → MindState C n Unit Λ}
  (P : SmoothRatePair d η' b u q hi lo)
include P

theorem high_velocity : HasDerivAt hi (assembledDrift {d with η := η'} (u 0) (q 0) (hi 0)) 0 :=
  P.high_ode.self_of_nhds

theorem low_velocity : HasDerivAt lo (assembledDrift d (u 0) (q 0) (lo 0)) 0 :=
  P.low_ode.self_of_nhds

theorem residual_tangent :
    HasDerivAt (fun t ↦ assembledResidual d (u t) (hi t) () b-assembledResidual d (u t) (lo t) () b)
      ((η' b-d.η b)*d.reward (u 0) b*forecastGrowth d (lo 0)) 0 :=
  full_paired_residual_tangent d η' u q hi lo () b P.initial P.zero_bank P.high_velocity P.low_velocity
    (P.identity_response b) (P.delivery_velocity b) P.high_gamma_velocity P.low_gamma_velocity
    (P.delivery_derivative b) P.high_gamma_derivative P.low_gamma_derivative

theorem gain_tangent :
    HasDerivAt (fun t ↦ d.gain (fun a k ↦ |assembledResidual d (u t) (hi t) a k|)-
      d.gain (fun a k ↦ |assembledResidual d (u t) (lo t) a k|))
      (P.gain_derivative (elementDirection b)*(η' b-d.η b)*d.reward (u 0) b*forecastGrowth d (lo 0)) 0 :=
  full_paired_gain_tangent d η' b P.single_rate u q hi lo P.initial P.zero_bank P.high_velocity P.low_velocity
    P.identity_response P.primary_positive P.delivery_velocity P.high_gamma_velocity P.low_gamma_velocity
    P.delivery_derivative P.high_gamma_derivative P.low_gamma_derivative P.gain_derivative P.gain_smooth

theorem presence_tangent (j : C) :
    HasDerivAt (fun t ↦ d.presence (mindTrace (lo t) j)) (assembledPresenceRate d (lo 0) j) 0 := by
  have hr : HasDerivAt (fun t ↦ mindTrace (lo t) j)
      (fun l ↦ d.rate l*(mindActivity (lo 0) j-mindTrace (lo 0) j l)) 0 :=
    hasDerivAt_pi.mpr (fun l ↦ hasDerivAt_pi.mp P.low_velocity (.inr (.inr (.inr (j,l)))))
  have hh := (P.presence_smooth j).comp_hasDerivAt 0 hr
  convert hh using 1
  · rfl
  · rw [P.presence_correct]
    dsimp only [assembledPresenceRate]
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem energy_identity :
    HasDerivAt (fun t ↦ ∑ j, d.presence (mindTrace (lo t) j)^2)
      (2*∑ j, d.presence (mindTrace (lo 0) j)*assembledPresenceRate d (lo 0) j) 0 ∧
    forecastGrowth d (lo 0)=(1/2:ℝ)*(2*∑ j, d.presence (mindTrace (lo 0) j)*
      assembledPresenceRate d (lo 0) j)-(∑ j, d.presence (mindTrace (lo 0) j)^2)/d.τ () :=
  presence_energy_tangent _ _ _ P.presence_tangent

theorem writer_tangent (i j : C) :
    HasDerivAt (fun t ↦ assembledDrift {d with η := η'} (u t) (q t) (hi t) (.inl (i,j))-
      assembledDrift d (u t) (q t) (lo t) (.inl (i,j)))
      (A641Practice.fullRelationBracket d (u 0) (q 0) (lo 0) i j*
        (P.gain_derivative (elementDirection b)*(η' b-d.η b)*d.reward (u 0) b*forecastGrowth d (lo 0))) 0 := by
  obtain ⟨J',hJhi,hJlo⟩ := common_bracket_tangent d η' u q P.input_velocity P.pulse_velocity hi lo
    P.initial P.zero_bank P.high_velocity P.low_velocity P.input_derivative P.pulse_derivative i j
    (P.drive_derivative i) (P.drive_smooth i) (P.presence_derivative j) (P.presence_smooth j)
  have hmhi := full_gain_tangent {d with η := η'} u q hi P.delivery_velocity P.high_gamma_velocity
    P.high_velocity (by simpa only [P.initial] using P.zero_bank) P.identity_response P.primary_positive
    P.delivery_derivative P.high_gamma_derivative P.gain_derivative P.gain_smooth
  have hmlo := full_gain_tangent d u q lo P.delivery_velocity P.low_gamma_velocity P.low_velocity
    P.zero_bank P.identity_response P.primary_positive P.delivery_derivative P.low_gamma_derivative
    P.gain_derivative P.gain_smooth
  have hgap := P.gain_tangent.unique (hmhi.sub hmlo)
  have hh := full_writer_second_difference _ _ _ _ _ _ J' hmhi hmlo hJhi hJlo
    (by rw [P.initial]; rfl) (by rw [P.initial])
  rw [← hgap] at hh
  convert hh using 1
  ext t
  dsimp only [assembledDrift,Sum.elim_inl,A641Practice.fullRelationBracket]
  ring

theorem second_relation_tangent (i j : C) :
    HasDerivAt (fun t ↦ deriv (fun s ↦ mindRelation (hi s) i j) t-
      deriv (fun s ↦ mindRelation (lo s) i j) t)
      (A641Practice.fullRelationBracket d (u 0) (q 0) (lo 0) i j*
        (P.gain_derivative (elementDirection b)*(η' b-d.η b)*d.reward (u 0) b*forecastGrowth d (lo 0))) 0 := by
  apply (P.writer_tangent i j).congr_of_eventuallyEq
  filter_upwards [P.high_ode,P.low_ode] with t ht hl
  dsimp only [mindRelation]
  rw [(hasDerivAt_pi.mp ht (.inl (i,j))).deriv,(hasDerivAt_pi.mp hl (.inl (i,j))).deriv]

end SmoothRatePair
end
end MindFormal.A640Settings
