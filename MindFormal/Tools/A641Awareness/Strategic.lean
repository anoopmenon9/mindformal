import MindFormal.Tools.FiniteDecisionTests
import MindFormal.Tools.A641Awareness.KernelIdentity

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open FiniteDecision
open scoped BigOperators

theorem bestReply_iff_support {A : Type*} [Fintype A]
    (p u : A → ℝ) (hp : Probability p) :
    BestReply p u ↔ ∀ a,0 < p a → ∀ d,u d ≤ u a := by
  classical
  constructor
  · intro h a ha d
    have hb := (bestReply_iff p u).mp h
    have hz : (∑ b,p b*(mean p u-u b))=0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp.2,one_mul,mean]
      ring
    have hs := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b (_ : b ∈ Finset.univ) ↦ mul_nonneg (hp.1 b) (sub_nonneg.mpr (hb b)))).mp hz a
        (Finset.mem_univ a)
    have he : mean p u=u a := by
      have := (mul_eq_zero.mp hs).resolve_left ha.ne'
      linarith
    simpa only [he] using hb d
  · intro h
    apply (bestReply_iff p u).mpr
    intro d
    calc
      u d = ∑ a,p a*u d := by rw [← Finset.sum_mul,hp.2,one_mul]
      _ ≤ mean p u := by
        apply Finset.sum_le_sum
        intro a _
        by_cases hz : p a=0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left (h a (lt_of_le_of_ne (hp.1 a) (Ne.symm hz)) d) (hp.1 a)

def messageMass {Θ M : Type*} [Fintype Θ]
    (prior : Θ → ℝ) (S : Θ → M → ℝ) (m : M) : ℝ := ∑ θ,prior θ*S θ m

def messagePosterior {Θ M : Type*} [Fintype Θ]
    (prior : Θ → ℝ) (S : Θ → M → ℝ) (off : M → Θ → ℝ) (m : M) (θ : Θ) : ℝ :=
  if messageMass prior S m=0 then off m θ else prior θ*S θ m/messageMass prior S m

theorem message_posterior {Θ M : Type*} [Fintype Θ] [Fintype M]
    (prior : Θ → ℝ) (S : Θ → M → ℝ) (off : M → Θ → ℝ)
    (hp : Probability prior) (hS : ∀ θ,Probability (S θ))
    (hoff : ∀ m,Probability (off m)) :
    (∀ m,Probability (messagePosterior prior S off m)) ∧
    (∀ m,0 < messageMass prior S m → ∀ θ,
      messagePosterior prior S off m θ=prior θ*S θ m/messageMass prior S m) ∧
    (∀ m,messageMass prior S m=0 → messagePosterior prior S off m=off m) ∧
    (∀ m θ,messageMass prior S m*messagePosterior prior S off m θ=prior θ*S θ m) := by
  have hnon m : 0 ≤ messageMass prior S m :=
    Finset.sum_nonneg fun θ _ ↦ mul_nonneg (hp.1 θ) ((hS θ).1 m)
  have hz m (hm : messageMass prior S m=0) θ : prior θ*S θ m=0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun θ (_ : θ ∈ Finset.univ) ↦ mul_nonneg (hp.1 θ) ((hS θ).1 m))).mp hm θ
        (Finset.mem_univ θ)
  refine ⟨?_,?_,?_,?_⟩
  · intro m
    by_cases hm : messageMass prior S m=0
    · have he : messagePosterior prior S off m=off m := by
        funext θ
        simp only [messagePosterior,hm,ite_eq_left]
      rw [he]
      exact hoff m
    · constructor
      · intro θ
        simpa only [messagePosterior,ite_eq_right hm] using
          div_nonneg (mul_nonneg (hp.1 θ) ((hS θ).1 m)) (hnon m)
      · simp only [messagePosterior,ite_eq_right hm]
        rw [← Finset.sum_div]
        exact div_self hm
  · intro m hm θ
    simp only [messagePosterior,ite_eq_right hm.ne']
  · intro m hm
    funext θ
    simp only [messagePosterior,hm,ite_eq_left]
  · intro m θ
    by_cases hm : messageMass prior S m=0
    · simp only [hm,zero_mul,hz m hm θ]
    · simp only [messagePosterior,ite_eq_right hm]
      field_simp

/-- All scalar utilities include the declared physical message cost,
timing and scored delivery. R's argument is only the received message;
beliefs on zero-mass messages are part of the declared benchmark. -/
structure StrategicBenchmark (Θ M A : Type*) [Fintype Θ] [Fintype M] [Fintype A] where
  prior : Θ → ℝ
  sender : Θ → M → ℝ
  receiver : M → A → ℝ
  offPath : M → Θ → ℝ
  senderUtility : Θ → M → A → ℝ
  receiverUtility : Θ → M → A → ℝ
  prior_probability : Probability prior
  sender_probability : ∀ θ,Probability (sender θ)
  receiver_probability : ∀ m,Probability (receiver m)
  off_probability : ∀ m,Probability (offPath m)

def StrategicBenchmark.posterior {Θ M A : Type*} [Fintype Θ] [Fintype M] [Fintype A]
    (G : StrategicBenchmark Θ M A) := messagePosterior G.prior G.sender G.offPath

def StrategicBenchmark.senderScore {Θ M A : Type*} [Fintype Θ] [Fintype M] [Fintype A]
    (G : StrategicBenchmark Θ M A) (θ : Θ) (m : M) : ℝ :=
  mean (G.receiver m) (G.senderUtility θ m)

def StrategicBenchmark.receiverScore {Θ M A : Type*} [Fintype Θ] [Fintype M] [Fintype A]
    (G : StrategicBenchmark Θ M A) (m : M) (a : A) : ℝ :=
  mean (G.posterior m) (fun θ ↦ G.receiverUtility θ m a)

theorem strategic_support_iff {Θ M A : Type*} [Fintype Θ] [Fintype M] [Fintype A]
    (G : StrategicBenchmark Θ M A) :
    ((∀ θ,BestReply (G.sender θ) (G.senderScore θ)) ∧
      (∀ m,BestReply (G.receiver m) (G.receiverScore m))) ↔
    ((∀ θ m,0 < G.sender θ m → ∀ d,G.senderScore θ d ≤ G.senderScore θ m) ∧
      (∀ m a,0 < G.receiver m a → ∀ d,G.receiverScore m d ≤ G.receiverScore m a)) := by
  constructor
  · rintro ⟨hs,hr⟩
    exact ⟨fun θ ↦ (bestReply_iff_support _ _ (G.sender_probability θ)).mp (hs θ),
      fun m ↦ (bestReply_iff_support _ _ (G.receiver_probability m)).mp (hr m)⟩
  · rintro ⟨hs,hr⟩
    exact ⟨fun θ ↦ (bestReply_iff_support _ _ (G.sender_probability θ)).mpr (hs θ),
      fun m ↦ (bestReply_iff_support _ _ (G.receiver_probability m)).mpr (hr m)⟩

end
end MindFormal.A641Awareness
