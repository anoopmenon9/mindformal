import MindFormal.Run.CurrentWriters
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory

variable {Ω A : Type*} [MeasurableSpace Ω]
  {N n : A → ℕ} {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Fintype J]
  {I : (a : A) → EquationInstance (N a) (n a) (T a) (Λ a) J}
  {G : EquationGround Ω J}

namespace HomogeneousGroupWorld
variable (W : HomogeneousGroupWorld I G)

/-- The original normalized activity target, with the full input pool. -/
def currentTarget (z : CurrentGroupState A N n T Λ W.world.Memory) (a : A) (i : Fin (N a)) :=
  normalizedTarget (I a).activity.σ (I a).activity.g
    (assembledInputs (I a).drift (W.read z.2 a) (W.currentPulse z a) (z.1 a).1.val) i

/-- Surprise gain includes every transformed value residual and horizon. -/
def currentGain (z : CurrentGroupState A N n T Λ W.world.Memory) (a : A) :=
  (I a).gain (fun t b ↦ |assembledResidual (I a).drift (W.read z.2 a) (z.1 a).1.val t b|)

/-- The complete relation prediction error, with the self-including row. -/
def currentPredictionError (z : CurrentGroupState A N n T Λ W.world.Memory)
    (a : A) (i : Fin (N a)) :=
  (I a).drive (W.read z.2 a i) (W.currentPulse z a i) (mindValue (z.1 a).1.val i) -
    ∑ k, mindRelation (z.1 a).1.val i k * mindActivity (z.1 a).1.val k

/-- The relation itself weighted by surprise gain and receiver activity. -/
def weightedRelation (z : CurrentGroupState A N n T Λ W.world.Memory)
    (a : A) (i j : Fin (N a)) :=
  W.currentGain z a * mindActivity (z.1 a).1.val i * mindRelation (z.1 a).1.val i j

/-- Sender presence under the same gain and receiver-activity weight. -/
def weightedPresence (z : CurrentGroupState A N n T Λ W.world.Memory)
    (a : A) (i j : Fin (N a)) :=
  W.currentGain z a * mindActivity (z.1 a).1.val i * (I a).presence (mindTrace (z.1 a).1.val j)

/-- The gain-weighted sender-presence prediction-error term; no covariance
or correlation is discarded. -/
def weightedPredictionError (z : CurrentGroupState A N n T Λ W.world.Memory)
    (a : A) (i j : Fin (N a)) :=
  W.currentGain z a * (I a).presence (mindTrace (z.1 a).1.val j) * W.currentPredictionError z a i

/-- The original presence-weighted value writer for one kind and horizon. -/
def currentValueWriter (z : CurrentGroupState A N n T Λ W.world.Memory)
    (a : A) (i : Fin (N a)) (b : Fin (n a)) (t : T a) :=
  (I a).presence (mindTrace (z.1 a).1.val i) * (I a).η b *
    (I a).response (assembledResidual (I a).drift (W.read z.2 a) (z.1 a).1.val t) b

/-- I's activity writer is exactly the declared rate times full target
minus activity, for every complete current state. -/
theorem currentDrift_activity (z : CurrentGroupState A N n T Λ W.world.Memory)
    (a : A) (i : Fin (N a)) :
    W.currentDrift z a (.inr (.inl i)) =
      (I a).activity.ν * (W.currentTarget z a i - mindActivity (z.1 a).1.val i) := rfl

/-- Both II writers are exactly the three displayed weighted terms. -/
theorem currentDrift_relation (z : CurrentGroupState A N n T Λ W.world.Memory)
    (a : A) (i j : Fin (N a)) :
    W.currentDrift z a (.inl (i,j)) =
      (1 - (I a).β) * W.weightedPredictionError z a i j +
        (I a).β * (W.weightedPresence z a i j - W.weightedRelation z a i j) := by
  unfold currentDrift assembledDrift weightedPredictionError weightedPresence
    weightedRelation currentPredictionError currentGain
  dsimp only [Sum.elim_inl, EquationInstance.drift]
  ring

/-- III's writer for each separate kind and horizon is the original
presence-weighted complete transformed residual, with its rate retained. -/
theorem currentDrift_value (z : CurrentGroupState A N n T Λ W.world.Memory)
    (a : A) (i : Fin (N a)) (b : Fin (n a)) (t : T a) :
    W.currentDrift z a (.inr (.inr (.inl (i,b,t)))) = W.currentValueWriter z a i b t := rfl

/-- PM1.1's full moving relation-row matrix, including its diagonal term. -/
def currentRowH (z : CurrentGroupState A N n T Λ W.world.Memory)
    (a : A) (i j k : Fin (N a)) : ℝ :=
  W.currentGain z a * (1 - (I a).β) *
    (I a).presence (mindTrace (z.1 a).1.val j) * mindActivity (z.1 a).1.val k +
      if k = j then W.currentGain z a * (I a).β * mindActivity (z.1 a).1.val i else 0

/-- PM1.1's full moving right side; the drive precedes row prediction. -/
def currentRowD (z : CurrentGroupState A N n T Λ W.world.Memory)
    (a : A) (i j : Fin (N a)) : ℝ :=
  W.currentGain z a * (I a).presence (mindTrace (z.1 a).1.val j) *
    ((1 - (I a).β) *
      (I a).drive (W.read z.2 a i) (W.currentPulse z a i) (mindValue (z.1 a).1.val i) +
        (I a).β * mindActivity (z.1 a).1.val i)

/-- Algebraic row form of both original relation writers. No coordinate,
surprise gain or correlation is frozen or discarded. -/
theorem currentDrift_relation_row (z : CurrentGroupState A N n T Λ W.world.Memory)
    (a : A) (i j : Fin (N a)) :
    W.currentDrift z a (.inl (i,j)) = W.currentRowD z a i j -
      ∑ k, W.currentRowH z a i j k * mindRelation (z.1 a).1.val i k := by
  classical
  rw [W.currentDrift_relation]
  unfold currentRowD currentRowH weightedPredictionError weightedPresence
    weightedRelation currentPredictionError
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hs : (∑ k, W.currentGain z a * (1 - (I a).β) *
      (I a).presence (mindTrace (z.1 a).1.val j) * mindActivity (z.1 a).1.val k *
        mindRelation (z.1 a).1.val i k) =
      (W.currentGain z a * (1 - (I a).β) *
        (I a).presence (mindTrace (z.1 a).1.val j)) *
          ∑ k, mindRelation (z.1 a).1.val i k * mindActivity (z.1 a).1.val k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs]
  ring

end HomogeneousGroupWorld
end
end MindFormal
