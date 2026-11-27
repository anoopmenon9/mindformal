import MindFormal.Chapters.Ch07.ClauseProofs
import MindTag
set_option linter.style.header false
namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- RC5 clause 1 (RC5.1); ORDER L598. P: an admitted experiment with arbitrary admitted original
loading and noise case (its gain M>0, presence c,
binding β in (0,1)) and a verified continuing reference R of its drift on horizon H, every
writer, trace and native event continuing, its time origin the start of cue-only practice (its
start the acquired state). Own conditions: the omitted partner i, the cue j and a time 0 ≤ t ≤ H.
H: only the printed reference/coefficient conditions. Supplied proof steps: none. C: The full
conclusion is: with the reference's own loss rate l_ij=M[(1−β)c_jx_j+βx_i]
(`linkLoss`), forcing H_ij=Mc_j[(1−β)(e_i−𝔟_i^{¬j})+βx_i] (`linkForcing`; 𝔟_i^{¬j} the prediction
from every other sender, e_i the drive at the reference's own input and native mode) and
integrated loss 𝒬_ij=∫_0l_ij (`linkDose`), W(t)=e^{-𝒬(t)}[W(0)+∫_0^te^{𝒬}H] and
W(t)−W(0)=e^{-𝒬(t)}∫_0^te^{𝒬}(H−lW(0)): the route wears down, holds or grows exactly as that
complete weighted write is negative, zero or positive. -/
@[clause "12.23" 1]
theorem replacement_12_23_1_L598 (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i j : Fin N) {t : ℝ}
    (ht0 : 0 ≤ t) (htH : t ≤ H) :
    let W := fun s ↦ mindRelation (R.path.IccExtend H.coe_nonneg s) i j
    let net := ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) *
      (R.linkForcing i j s - R.linkLoss i j s * W 0)
    W t = Real.exp (-R.linkDose i j t) * (W 0 +
        ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) * R.linkForcing i j s) ∧
    W t - W 0 = Real.exp (-R.linkDose i j t) * net ∧
    (W t < W 0 ↔ net < 0) ∧ (W t = W 0 ↔ net = 0) ∧ (W 0 < W t ↔ 0 < net) :=
  MindFormal.result_RC5_clause_1_general experiment R i j ht0 htH

/-- RC5 clause 2 (RC5.2); ORDER L598. P: an admitted experiment with arbitrary admitted original
loading and noise case (gain M>0) and a verified
continuing reference R on horizon H. Own conditions: the relation (i,j) and an interval [a,b]
with 0 ≤ a ≤ b ≤ H. H: only the printed reference/coefficient conditions. Supplied proof steps:
none. C: The full conclusion is: with the brace
𝔡_ij=(1−β)c_jℰ_i+βx_i(c_j−W_ij) at the reference's own state, input and native mode
(`linkBrace`), for almost every s in (a,b) the relation has derivative M(s)𝔡_ij(s) with M(s) > 0,
its rise, hold or fall exactly 𝔡's sign; the relation is nondecreasing on [a,b] exactly when 𝔡 ≥
0 almost everywhere there, nonincreasing exactly when 𝔡 ≤ 0 almost everywhere, and constant
exactly when 𝔡 = 0 almost everywhere. -/
@[clause "12.23" 2]
theorem replacement_12_23_2_L598 (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i j : Fin N) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
    let d := experiment.data.toPhysicalNoiseData.data
    let W := fun s ↦ mindRelation (R.path.IccExtend H.coe_nonneg s) i j
    let m := fun s ↦ d.gain (fun a b ↦ |assembledResidual d (R.input s)
      (R.path.IccExtend H.coe_nonneg s) a b|)
    let 𝔡 := fun s ↦ linkBrace d (R.input s) (R.mode s) (R.path.IccExtend H.coe_nonneg s) i j
    (∀ᵐ s, s ∈ Ioo a b → HasDerivAt W (m s * 𝔡 s) s ∧ 0 < m s ∧
      (0 < m s * 𝔡 s ↔ 0 < 𝔡 s) ∧ (m s * 𝔡 s = 0 ↔ 𝔡 s = 0) ∧ (m s * 𝔡 s < 0 ↔ 𝔡 s < 0)) ∧
    (MonotoneOn W (Icc a b) ↔ 0 ≤ᵐ[volume.restrict (Icc a b)] 𝔡) ∧
    (AntitoneOn W (Icc a b) ↔ 𝔡 ≤ᵐ[volume.restrict (Icc a b)] 0) ∧
    ((∀ s ∈ Icc a b, W s = W a) ↔ 𝔡 =ᵐ[volume.restrict (Icc a b)] 0) :=
  MindFormal.result_RC5_clause_2_general experiment R i j ha hab hb

/-- RC5 clause 3 (RC5.3); ORDER L598. P: an admitted experiment with arbitrary admitted original
loading and noise case (gain M>0, presence c ≥ 0,
binding β in (0,1)). Own conditions: any input u, focus q, physical state s (a reference's
current state included) and relation (i,j). H: only the printed reference/coefficient
conditions. Supplied proof steps: none. C: The full conclusion is: with C=c(r_j),
x=x_i, E=e_i−Σ_lW_ilx_l and W=W_ij the II drift is M[(1−β)CE+βx(C−W)], M > 0; in the omission
regime C>0, x>0, E<0, 0<W<C the critical share β_crit=C(−E)/(C(−E)+x(C−W)) lies in (0,1) and the
drift is positive, zero or negative exactly as β exceeds, equals or falls below it; if W ≥ C and
E ≤ 0 the drift is at most zero, and negative when C>0 and E<0 or when x>0 and W>C; with C=0 it
is −βMxW and with x=0 it is M(1−β)CE. -/
@[clause "12.23" 3]
theorem replacement_12_23_3_L598 (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) (i j : Fin N) :
    let d := experiment.data.toPhysicalNoiseData.data
    let m := d.gain (fun a b ↦ |assembledResidual d u s a b|)
    let C := d.presence (mindTrace s j)
    let x := mindActivity s i
    let E := d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l
    let W := mindRelation s i j
    let βc := C * (-E) / (C * (-E) + x * (C - W))
    let D := assembledDrift d u q s (.inl (i, j))
    D = m * ((1 - d.β) * C * E + d.β * x * (C - W)) ∧ 0 < m ∧
    (0 < C → 0 < x → E < 0 → 0 < W → W < C →
      0 < βc ∧ βc < 1 ∧ (0 < D ↔ βc < d.β) ∧ (D = 0 ↔ d.β = βc) ∧ (D < 0 ↔ d.β < βc)) ∧
    (C ≤ W → E ≤ 0 → D ≤ 0 ∧ ((0 < C ∧ E < 0) ∨ (0 < x ∧ C < W) → D < 0)) ∧
    (C = 0 → D = -(d.β * m * x * W)) ∧
    (x = 0 → D = m * ((1 - d.β) * C * E)) :=
  MindFormal.result_RC5_clause_3_general experiment u q s hs i j

/-- RC5 clause 6 (RC5.6); ORDER L598. P: an admitted experiment with arbitrary admitted original
loading and noise case and a verified continuing
reference R on horizon H. Own conditions: a receiver i, a sender l and a time 0 ≤ t ≤ H. Supplied
step: none. The full conclusion is: with the sender's own loss, forcing and integrated loss
(`linkLoss`,
`linkForcing`, `linkDose`), the reference relation is negative at t exactly when W(0)+∫_0^te^{𝒬}H
< 0; a coordinate that starts nonnegative and is negative at t has forcing that is not almost
everywhere nonnegative on [0,t]; if the prediction from every other sender is at most zero
throughout [0,t], a nonnegative coordinate stays nonnegative (the drive is nonnegative by
admission); and at any physical state with W_il=0 and positive sender presence the drift is the
forcing, negative exactly when 𝔟_i^{¬l} > e_i+βx_i/(1−β). -/
@[clause "12.23" 6]
theorem replacement_12_23_6_L598 (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i l : Fin N) {t : ℝ}
    (ht0 : 0 ≤ t) (htH : t ≤ H) :
    let d := experiment.data.toPhysicalNoiseData.data
    let W := fun s ↦ mindRelation (R.path.IccExtend H.coe_nonneg s) i l
    let num := W 0 + ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i l s) * R.linkForcing i l s
    (W t < 0 ↔ num < 0) ∧
    (0 ≤ W 0 → W t < 0 → ¬ (0 ≤ᵐ[volume.restrict (Icc 0 t)] R.linkForcing i l)) ∧
    ((∀ s ∈ Icc 0 t, ∑ k ∈ Finset.univ.erase l, mindRelation (R.path.IccExtend H.coe_nonneg s) i k *
        mindActivity (R.path.IccExtend H.coe_nonneg s) k ≤ 0) → 0 ≤ W 0 → 0 ≤ W t) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ), PhysicalMindState s →
      mindRelation s i l = 0 → 0 < d.presence (mindTrace s l) →
      let 𝔟 := ∑ k ∈ Finset.univ.erase l, mindRelation s i k * mindActivity s k
      let e := d.drive (u i) (q i) (mindValue s i)
      assembledDrift d u q s (.inl (i, l)) =
          writerForcing d.β (d.gain (fun a b ↦ |assembledResidual d u s a b|))
            (d.presence (mindTrace s l)) e 𝔟 (mindActivity s i) ∧
        (assembledDrift d u q s (.inl (i, l)) < 0 ↔
          e + d.β * mindActivity s i / (1 - d.β) < 𝔟)) :=
  MindFormal.result_RC5_clause_6_general experiment R i l ht0 htH

/-- RC5 clause 9 (paragraph 2: awareness adds no write); ORDER L598. Admission-and-adapter:
experiment. Own conditions: any native reads (any awareness level in particular). Supplied step:
none. The full conclusion is: the instance with its reads replaced has the same complete drift
of I-III and
D4, so with the same input and native mode every reference and its weights are unchanged by the
awareness level; at any state the II drift of every relation (i,j) depends on the native focus
only through the receiver's drive D(u_i,q_i,v_i), equal drives giving equal writes; and with no
input and no pulse on the receiver its drive is zero and its drift is
M[(1−β)c_j(−Σ_lW_ilx_l)+βx_i(c_j−W_ij)], the evoked activity still binding. -/
@[clause "12.23" 9]
theorem replacement_12_23_9_L598 (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (reads : PhysicalNativeReads N n T) :
    let d := experiment.data.toPhysicalNoiseData.data
    ({ experiment.mind with reads := reads } : EquationInstance N n T Λ J).drift = d ∧
    (∀ (u q q' : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N),
      d.drive (u i) (q i) (mindValue s i) = d.drive (u i) (q' i) (mindValue s i) →
      assembledDrift d u q s (.inl (i, j)) = assembledDrift d u q' s (.inl (i, j))) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N), u i = 0 → q i = 0 →
      assembledDrift d u q s (.inl (i, j)) = d.gain (fun a b ↦ |assembledResidual d u s a b|) *
        ((1 - d.β) * d.presence (mindTrace s j) * (-∑ l, mindRelation s i l * mindActivity s l) +
          d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j))) :=
  MindFormal.result_RC5_clause_9_general experiment reads

end
end MindFormal.A595Carried
