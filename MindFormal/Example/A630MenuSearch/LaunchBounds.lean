import MindFormal.Example.A630MenuSearch.LaunchPrimitives
import MindFormal.Tools.A630MenuSearch.Barrier
import MindFormal.Equations.TargetLipschitz
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630MenuSearch.Launch
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Only identities of the constructed native experiment and a bound on its
original drivers are supplied. All state bounds are derived below. -/
structure Path (noise : ℝ) (two : Bool) where
  G : PhysicalGlobalData 7 1 Unit Unit
  data_eq : G.data = (mind noise).drift
  input_eq : ∀ t ∈ Icc (0 : ℝ) 8, G.input t = input
  start_eq : G.state 0 = (initial two).val
  driver : ∀ t ∈ Icc (0 : ℝ) 8, ∀ c, |G.driver t.toNNReal c| ≤ allowance

variable {noise : ℝ} {two : Bool} (P : Path noise two)

theorem Path.nu : P.G.data.activity.ν = 1 := by rw [P.data_eq]; exact (parameters noise).1

theorem Path.activity_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 8) (i : Fin 7) :
    mindActivity (P.G.state t) i ∈ Icc (0 : ℝ) 1 := by
  have hs : mindActivity (P.G.state 0) i ≤ 1 / 2 := by
    rw [P.start_eq, initial_x]
    split_ifs <;> norm_num
  have hg : P.G.data.activity.g = 1 / 20 := by
    rw [P.data_eq]; exact (parameters noise).2.2
  have hc := P.G.activity_from_bounds i (a := 0) le_rfl ht.1
    (lo := 0) (hi := 19 / 20) (b := allowance) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [allowance])
    (fun s _ ↦ ⟨(P.G.target_bounds i s).1, by
      have hh := (P.G.target_bounds i s).2
      rw [hg] at hh
      linarith⟩)
    (fun s hs ↦ by
      simpa only [Real.toNNReal_zero, P.G.driver_zero, Pi.zero_apply, sub_zero] using
        P.driver s ⟨hs.1, hs.2.trans ht.2⟩ (.inr (.inl i)))
  rw [P.nu] at hc
  have he : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
  have hpos := (P.G.realPath t).property.1 i
  refine ⟨hpos, ?_⟩
  simp only [referenceActivity, sub_zero, one_mul, neg_mul] at hc
  norm_num [allowance] at hc
  nlinarith

theorem Path.trace_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 8) (i : Fin 7) :
    mindTrace (P.G.state t) i () ∈ Icc (0 : ℝ) 1 := by
  have hr : P.G.data.rate () = 1 := by
    rw [P.data_eq]; norm_num [mind, EquationInstance.drift, RationalMind.toInstance, data]
  have hc := A641Practice.actual_trace_enclosure P.G i () ht.1
    (by rw [hr]; norm_num) (fun s hs ↦ P.activity_bound ⟨hs.1, hs.2.trans ht.2⟩ i)
  rw [P.start_eq, initial_trace, hr] at hc
  simp only [mul_zero, zero_add, zero_mul, one_mul] at hc
  refine ⟨(P.G.realPath t).property.2 i (), ?_⟩
  linarith [Real.exp_pos (-1*t)]

theorem small_exp {t : ℝ} (_ht : 0 ≤ t) (hu : t ≤ 1 / 10000) :
    Real.exp t ≤ 1001 / 1000 := by
  have h := exp_le_expUpper (y := 1 / 10000) (by norm_num) (by norm_num)
  have hupp : (expUpper (1 / 10000) : ℝ) ≤ 1001 / 1000 := by
    norm_num [expUpper, Finset.sum_range_succ, Nat.factorial]
  have hb : Real.exp (1 / 10000 : ℝ) ≤ 1001 / 1000 := by
    convert h.trans hupp using 1; norm_num
  exact (Real.exp_le_exp.mpr hu).trans hb

theorem Path.relation_norm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 8) :
    ‖relationBank (P.G.state t)‖ ≤ 6 := by
  have hf (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 8) (a : Fin 7 × Fin 7) :
      |assembledDrift P.G.data (P.G.input s) (P.G.pulse s) (P.G.state s) (.inl a)| ≤
        2*writeRate+4*writeRate*‖relationBank (P.G.state s)‖ := by
    rw [P.data_eq, P.input_eq s hs]
    exact relation_field noise (P.G.state s) input (P.G.pulse s)
      (P.activity_bound hs) (P.trace_bound hs)
      (fun i ↦ by fin_cases i <;> norm_num [input]) (P.G.pulse_mem s) a.1 a.2
  have hc := A641Practice.coordinate_bound P.G (fun a : Fin 7 × Fin 7 ↦ .inl a)
    (fun _ ↦ rfl) (H := 8) (start := 5 / 2) (noise := allowance)
    (forcing := 2*writeRate) (rate := 4*writeRate) (by norm_num) (by norm_num)
    (by norm_num [allowance]) (by norm_num [writeRate]) (by norm_num [writeRate])
    (fun a ↦ by
      rw [P.start_eq]
      change |links a.1 a.2| ≤ 5 / 2
      unfold links
      split_ifs <;> norm_num)
    (fun s hs a ↦ P.driver s hs (.inl a)) hf t ht
  change ‖relationBank (P.G.state t)‖ ≤ _ at hc
  have he := small_exp (mul_nonneg (by norm_num [writeRate]) ht.1 : 0 ≤ 4*writeRate*t)
    (by dsimp only [writeRate]; linarith [ht.2] : 4*writeRate*t ≤ 1 / 10000)
  have hm := mul_le_mul_of_nonneg_left he
    (by norm_num [allowance, writeRate] : 0 ≤ 5 / 2+allowance+2*writeRate*8)
  norm_num [allowance, writeRate] at hc hm
  linarith

theorem Path.relation_error {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 8) (i j : Fin 7) :
    |mindRelation (P.G.state t) i j-links i j| ≤ 1 / 100000000 := by
  have hf (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      |assembledDrift P.G.data (P.G.input s) (P.G.pulse s) (P.G.state s) (.inl (i,j))| ≤
        26*writeRate := by
    have hs' : s ∈ Icc (0 : ℝ) 8 := ⟨hs.1, hs.2.trans ht.2⟩
    rw [P.data_eq, P.input_eq s hs']
    have h := relation_field noise (P.G.state s) input (P.G.pulse s)
      (P.activity_bound hs') (P.trace_bound hs')
      (fun i ↦ by fin_cases i <;> norm_num [input]) (P.G.pulse_mem s) i j
    have hn := P.relation_norm hs'
    nlinarith [show 0 ≤ writeRate by norm_num [writeRate]]
  have hc := A641Practice.coordinate_movement P.G (.inl (i,j)) rfl ht.1
    (P.driver t ht (.inl (i,j))) hf
  rw [P.start_eq] at hc
  change |mindRelation (P.G.state t) i j-links i j| ≤ _ at hc
  norm_num [writeRate, allowance] at hc
  linarith [ht.2]

end
end MindFormal.A630MenuSearch.Launch
