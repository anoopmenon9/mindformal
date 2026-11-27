import MindFormal.Chapters.Ch07Concepts.RowSolutions
import MindFormal.Chapters.Ch06.ClauseProofs
import MindFormal.Chapters.Ch11.PageReductions.TellingCalendar
import MindFormal.Equations.NativeRaceCertificate
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.PageConsequences
noncomputable section
open Set
open scoped NNReal BigOperators

/-- The complete P1 row, including its entering mean and orthogonal parts.
The comparison holds activity AND trace, gain and receiver drive; the actual
page is transferred only with its separate discrepancy/read certificate. -/
theorem four_cohold (ℓ β U a : ℝ) (ha : 0 < a) (hβ : 0 < β) (hβ1 : β < 1)
    (w0 : Fin 4 → ℝ) :
    let d4 := β*a+4*(1-β)*a^2
    let winf := a*((1-β)*U+β*a)/d4
    (∀ t j, coholdRow ℓ β U a (fun _ : Fin 4 ↦ a) w0 t j =
      winf*(1-Real.exp (-ℓ*d4*t))+
      Real.exp (-ℓ*d4*t)*(∑ k, w0 k)/4+
      Real.exp (-ℓ*β*a*t)*(w0 j-(∑ k, w0 k)/4)) ∧
    (∀ t, HasDerivAt (coholdRow ℓ β U a (fun _ : Fin 4 ↦ a) w0)
      (coholdLoss ℓ β a (fun _ : Fin 4 ↦ a)
        (coholdRow ℓ β U a (fun _ : Fin 4 ↦ a) w0 t)+
          coholdSource ℓ β U a (fun _ : Fin 4 ↦ a)) t) ∧
    (∀ w : ℝ → Fin 4 → ℝ,
      (∀ t, HasDerivAt w (coholdLoss ℓ β a (fun _ : Fin 4 ↦ a) (w t)+
        coholdSource ℓ β U a (fun _ : Fin 4 ↦ a)) t) → w 0 = w0 →
      w = coholdRow ℓ β U a (fun _ : Fin 4 ↦ a) w0) := by
  intro d4 winf
  have hA : 0 < ∑ _ : Fin 4, a^2 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat,Nat.ofNat_pos,mul_pos_iff_of_pos_left]
    positivity
  have hd : (1-β)*(∑ _ : Fin 4, a^2)+β*a ≠ 0 := by
    apply ne_of_gt
    exact add_pos (mul_pos (by linarith) hA) (mul_pos hβ ha)
  refine ⟨?_,fun t ↦ coholdRow_hasDerivAt ℓ β U a _ w0 t hA hd,
    fun w hw h0 ↦ coholdRow_unique ℓ β U a _ w0 hA hd w hw h0⟩
  intro t j
  have hsum : ∑ k : Fin 4, a*w0 k = a*∑ k, w0 k := (Finset.mul_sum _ _ _).symm
  have hsq : ∑ _ : Fin 4, a^2 = 4*a^2 := by simp
  have hm : (∑ k : Fin 4, a*w0 k)/(∑ _ : Fin 4, a^2)*a = (∑ k, w0 k)/4 := by
    rw [hsum,hsq]; field_simp
  change Real.exp (-(ℓ*β*a*t))*(w0 j-(∑ k : Fin 4, a*w0 k)/(∑ _ : Fin 4, a^2)*a)+
    Real.exp (-(ℓ*((1-β)*(∑ _ : Fin 4, a^2)+β*a)*t))*
      ((∑ k : Fin 4, a*w0 k)/(∑ _ : Fin 4, a^2)*a)+
    (1-Real.exp (-(ℓ*((1-β)*(∑ _ : Fin 4, a^2)+β*a)*t)))*
      (((1-β)*U+β*a)/((1-β)*(∑ _ : Fin 4, a^2)+β*a))*a = _
  rw [hm,hsq]
  have he : (1-β)*(4*a^2)+β*a = d4 := by dsimp [d4]; ring
  rw [he]
  dsimp [winf]
  ring

/-- P1's zero-row logarithmic time and its unattainable saturation branch.
No acquisition error or entering row is silently reset in four_cohold. -/
theorem cohold_time {ℓ β U a : ℝ} (hℓ : 0 < ℓ) (hβ : 0 < β) (hβ1 : β < 1)
    (hU : 0 < U) (ha : 0 < a) :
    let d4 := β*a+4*(1-β)*a^2
    let winf := a*((1-β)*U+β*a)/d4
    0 < d4 ∧ 0 < winf ∧
    (∀ t j, coholdRow ℓ β U a (fun _ : Fin 4 ↦ a) 0 t j =
      winf*(1-Real.exp (-ℓ*d4*t))) ∧
    (∀ c, 0 < c → c < winf → ∀ t j,
      (c < coholdRow ℓ β U a (fun _ : Fin 4 ↦ a) 0 t j ↔
        Real.log (winf/(winf-c))/(ℓ*d4) < t)) ∧
    (∀ c, winf ≤ c → ∀ t j, coholdRow ℓ β U a (fun _ : Fin 4 ↦ a) 0 t j < c) := by
  intro d4 winf
  have hd : 0 < d4 := by dsimp [d4]; positivity
  have hw : 0 < winf := by dsimp [winf]; positivity
  have hrow (t) (j) : coholdRow ℓ β U a (fun _ : Fin 4 ↦ a) 0 t j =
      referenceActivity (ℓ*d4) winf 0 t := by
    have hh := (four_cohold ℓ β U a ha hβ hβ1 0).1 t j
    change coholdRow ℓ β U a (fun _ : Fin 4 ↦ a) 0 t j =
      winf*(1-Real.exp (-ℓ*d4*t))+Real.exp (-ℓ*d4*t)*(∑ k : Fin 4, (0:ℝ))/4+
        Real.exp (-ℓ*β*a*t)*(0-(∑ k : Fin 4, (0:ℝ))/4) at hh
    simp only [Finset.sum_const_zero,zero_div,mul_zero,sub_zero,add_zero] at hh
    rw [hh]
    dsimp [referenceActivity]
    ring
  refine ⟨hd,hw,?_,?_,?_⟩
  · intro t j; rw [hrow]; dsimp [referenceActivity]; ring
  · intro c hc hcw t j
    rw [hrow]
    have hh := (referenceActivity_strictMono (mul_pos hℓ hd) hw).lt_iff_lt
      (a := passageTime (ℓ*d4) winf 0 c) (b := t)
    rw [referenceActivity_at_passage (mul_pos hℓ hd) hc hcw] at hh
    simpa only [passageTime,sub_zero] using hh
  · intro c hc t j
    rw [hrow]
    dsimp [referenceActivity]
    have hp := Real.exp_pos (-(ℓ*d4)*t)
    nlinarith

/-- P3 is the sum of the two exact trace-drive integrals. The switching
time is a native event bracketed by attention_first below, not assigned q. -/
theorem attention_dose {ℓ Rp lam fU fA start duration : ℝ} (hlam : lam ≠ 0) :
    (∫ s in (0:ℝ)..start, ℓ*Rp*fU*Real.exp (-lam*s))+
      (∫ s in start..duration, ℓ*Rp*fA*Real.exp (-lam*s)) =
    ℓ*Rp/lam*(fU*(1-Real.exp (-lam*start))+
      fA*(Real.exp (-lam*start)-Real.exp (-lam*duration))) := by
  have hi (a b : ℝ) : (∫ s in a..b, Real.exp (-lam*s)) =
      (Real.exp (-lam*a)-Real.exp (-lam*b))/lam := by
    have hd (x : ℝ) : HasDerivAt (fun s ↦ Real.exp (-lam*s)/(-lam)) (Real.exp (-lam*x)) x := by
      convert (((hasDerivAt_id x).const_mul (-lam)).exp.div_const (-lam)) using 1 <;>
        simp only [id_eq] ; field_simp
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)
    rw [hh]; field_simp; ring
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hi,hi]
  simp only [mul_zero,Real.exp_zero]
  ring

/-- The eligible attention subprotocol retains the actual IV first race.
Both qualification tests are in `guard`; earlier/rival gaps are explicit.
This theorem applies to the original schedule rather than a prescribed pulse. -/
theorem attention_first {N : ℕ} {guard score : ℝ → Fin N → ℝ} {release H : ℝ}
    (S : NativeSearch guard score release H) (word : Fin N) {early late : ℝ}
    (hr : release ≤ late) (hh : late ≤ H)
    (before : ∀ t, release ≤ t → t < early → ∀ j, guard t j < 0)
    (word_qualifies : 0 ≤ guard late word)
    (rivals : ∀ t ∈ Icc early late, ∀ j, j ≠ word → guard t j < 0) :
    ∃ t, t ∈ Icc early late ∧ S.event = some (t,word) := by
  apply native_first_certificate S word hr hh before word_qualifies
  intro t ht j hj hq
  exact False.elim ((not_lt_of_ge hq) (rivals t ht j hj))

/-- The four displayed contents live inside the complete content space.
Outside predictors are retained with their own decay, rather than deleted
from an entering row. The formula therefore applies after ordered telling. -/
theorem four_cohold_full {N : ℕ} (S : Finset (Fin N)) (hS : S.card=4)
    (ℓ β U a : ℝ) (ha : 0 < a) (hβ : 0 < β) (hβ1 : β < 1)
    (w0 : Fin N → ℝ) :
    let v := fun i ↦ if i ∈ S then a else 0
    let d4 := β*a+4*(1-β)*a^2
    let winf := a*((1-β)*U+β*a)/d4
    (∀ t j, coholdRow ℓ β U a v w0 t j =
      if j ∈ S then winf*(1-Real.exp (-ℓ*d4*t))+
        Real.exp (-ℓ*d4*t)*(∑ k ∈ S,w0 k)/4+
        Real.exp (-ℓ*β*a*t)*(w0 j-(∑ k ∈ S,w0 k)/4)
      else Real.exp (-ℓ*β*a*t)*w0 j) ∧
    (∀ t,HasDerivAt (coholdRow ℓ β U a v w0)
      (coholdLoss ℓ β a v (coholdRow ℓ β U a v w0 t)+coholdSource ℓ β U a v) t) ∧
    (∀ w : ℝ → Fin N → ℝ,
      (∀ t,HasDerivAt w (coholdLoss ℓ β a v (w t)+coholdSource ℓ β U a v) t) →
      w 0=w0 → w=coholdRow ℓ β U a v w0) := by
  classical
  intro v d4 winf
  have hsq : ∑ i,v i^2=4*a^2 := by
    simp only [v,ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0)]
    simp [Finset.sum_ite_mem,hS]
  have hsum : ∑ i,v i*w0 i=a*∑ i ∈ S,w0 i := by
    simp only [v,ite_mul,zero_mul]
    simp [Finset.sum_ite_mem,Finset.mul_sum]
  have hA : 0 < ∑ i,v i^2 := by rw [hsq]; positivity
  have hd : (1-β)*(∑ i,v i^2)+β*a ≠ 0 := by
    apply ne_of_gt
    exact add_pos (mul_pos (by linarith) hA) (mul_pos hβ ha)
  refine ⟨?_,fun t ↦ coholdRow_hasDerivAt ℓ β U a v w0 t hA hd,
    fun w hw h0 ↦ coholdRow_unique ℓ β U a v w0 hA hd w hw h0⟩
  intro t j
  by_cases hj : j ∈ S
  · have hm : (∑ i,v i*w0 i)/(∑ i,v i^2)*a=(∑ i ∈ S,w0 i)/4 := by
      rw [hsum,hsq]
      field_simp
    simp only [coholdRow,v,hj,ite_eq_left] at ⊢
    change Real.exp (-(ℓ*β*a*t))*(w0 j-(∑ i,v i*w0 i)/(∑ i,v i^2)*a)+
      Real.exp (-(ℓ*((1-β)*(∑ i,v i^2)+β*a)*t))*
        ((∑ i,v i*w0 i)/(∑ i,v i^2)*a)+
      (1-Real.exp (-(ℓ*((1-β)*(∑ i,v i^2)+β*a)*t)))*
        (((1-β)*U+β*a)/((1-β)*(∑ i,v i^2)+β*a))*a = _
    rw [hm,hsq]
    have he : (1-β)*(4*a^2)+β*a=d4 := by dsimp [d4]; ring
    rw [he]
    dsimp [winf]
    ring
  · simp [coholdRow,v,hj]

/-- The P1 held target uses the original full pool, with four displayed
contents and every other external coordinate zero. -/
theorem four_display_target {N : ℕ} (S : Finset (Fin N)) (hS : S.card=4)
    (σ g U : ℝ) :
    pool σ (fun i ↦ if i ∈ S then U else 0)=σ+4*U ∧
    ∀ i,normalizedTarget σ g (fun j ↦ if j ∈ S then U else 0) i=
      if i ∈ S then max (U/(σ+4*U)-g) 0 else max (-g) 0 := by
  classical
  have hp : pool σ (fun i ↦ if i ∈ S then U else 0)=σ+4*U := by
    simp [pool,Finset.sum_ite_mem,hS]
  refine ⟨hp,?_⟩
  intro i
  simp only [normalizedTarget,hp]
  split_ifs <;> simp_all

end
end MindFormal.PageConsequences
