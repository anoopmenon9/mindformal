import MindFormal.Tools.A640SharedReports.RecordGraph
import Mathlib.MeasureTheory.MeasurableSpace.Basic

set_option linter.style.header false

/-! Partition information, its atoms, and iterated knowledge. These
constructions apply after the instrument's declared null-record convention. -/
namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory
open A640SharedReports.RecordGraph

variable {X I : Type*}

/-- A partition event is constant on every information cell. -/
def Saturated (P : Setoid X) (E : Set X) : Prop :=
  ∀ x y, P x y → (x ∈ E ↔ y ∈ E)

/-- The actual algebra of a declared information partition. -/
@[instance_reducible] def information (P : Setoid X) : MeasurableSpace X where
  MeasurableSet' := Saturated P
  measurableSet_empty := by intro x y _; simp
  measurableSet_compl := by
    intro E h x y hxy
    exact not_congr (h x y hxy)
  measurableSet_iUnion := by
    intro E h x y hxy
    simp only [mem_iUnion]
    exact exists_congr fun n ↦ h n x y hxy

theorem saturated_common (P : I → Setoid X) (E : Set X) :
    Saturated (common P) E ↔ ∀ i, Saturated (P i) E := by
  constructor
  · intro h i x y hxy
    exact h x y (le_iSup P i hxy)
  · intro h x y hxy
    rw [common_eqvGen] at hxy
    induction hxy with
    | rel x y hxy => obtain ⟨i,hi⟩ := hxy; exact h i x y hi
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ij => exact ih.trans ij

/-- Intersection is an equality of algebras, rather than a count of
visited histories or an equality only almost everywhere. -/
theorem information_intersection (P : I → Setoid X) :
    information (common P) = ⨅ i, information (P i) := by
  apply le_antisymm
  · apply le_iInf
    intro i E hE
    exact (saturated_common P E).mp hE i
  · intro E hE
    exact (saturated_common P E).mpr (fun i ↦ iInf_le (fun i ↦ information (P i)) i E hE)

def component (P : I → Setoid X) (x : X) : Set X :=
  {y | (blockGraph P).Reachable x y}

theorem component_saturated (P : I → Setoid X) (x : X) :
    Saturated (common P) (component P x) := by
  intro y z hyz
  change (blockGraph P).Reachable x y ↔ (blockGraph P).Reachable x z
  rw [reachable_common, reachable_common]
  exact ⟨fun h ↦ (common P).trans' h hyz,
    fun h ↦ (common P).trans' h ((common P).symm' hyz)⟩

/-- An atom is a nonempty measurable event with no smaller nonempty
measurable subevent; no probability-positive qualification is hidden here. -/
def InformationAtom (m : MeasurableSpace X) (E : Set X) : Prop :=
  E.Nonempty ∧ MeasurableSet[m] E ∧
    ∀ F, MeasurableSet[m] F → F ⊆ E → F = ∅ ∨ F = E

theorem component_atom (P : I → Setoid X) (x : X) :
    InformationAtom (information (common P)) (component P x) := by
  refine ⟨⟨x,.rfl⟩,component_saturated P x,?_⟩
  intro F hF hsub
  by_cases he : F = ∅
  · exact Or.inl he
  · right
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr he
    apply Subset.antisymm hsub
    intro z hz
    have hxy := (reachable_common P x y).mp (hsub hy)
    have hxz := (reachable_common P x z).mp hz
    exact (hF y z ((common P).trans' ((common P).symm' hxy) hxz)).mp hy

theorem atom_iff_component (P : I → Setoid X) (E : Set X) :
    InformationAtom (information (common P)) E ↔ ∃ x, E = component P x := by
  constructor
  · rintro ⟨⟨x,hx⟩,hE,hminimal⟩
    have hsub : component P x ⊆ E := by
      intro y hy
      exact (hE x y ((reachable_common P x y).mp hy)).mp hx
    rcases hminimal _ (component_saturated P x) hsub with he|he
    · have : x ∈ (∅ : Set X) := by rw [← he]; exact .rfl
      exact False.elim this
    · exact ⟨x,he.symm⟩
  · rintro ⟨x,rfl⟩
    exact component_atom P x

/-- Everyone knows E, with truth retained also when there are no
participants. Each cell uses all records admitted by the null convention. -/
def everyone (P : I → Setoid X) (E : Set X) : Set X :=
  {x | x ∈ E ∧ ∀ i y, P i x y → y ∈ E}

def knowledge (P : I → Setoid X) (E : Set X) : ℕ → Set X
  | 0 => E
  | n+1 => everyone P (knowledge P E n)

def commonKnowledge (P : I → Setoid X) (E : Set X) : Set X :=
  {x | ∀ n, x ∈ knowledge P E n}

theorem knowledge_mono (P : I → Setoid X) {E F : Set X} (h : E ⊆ F) :
    ∀ n, knowledge P E n ⊆ knowledge P F n := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact fun _ hx ↦ ⟨ih hx.1,fun i y hy ↦ ih (hx.2 i y hy)⟩

theorem commonKnowledge_iff_component (P : I → Setoid X) (E : Set X) (x : X) :
    x ∈ commonKnowledge P E ↔ component P x ⊆ E := by
  have hinvariant : ∀ x y, (common P) x y →
      (x ∈ commonKnowledge P E ↔ y ∈ commonKnowledge P E) := by
    intro x y hxy
    rw [common_eqvGen] at hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨i,hi⟩ := hxy
      constructor
      · intro hx n; exact (hx (n+1)).2 i y hi
      · intro hy n; exact (hy (n+1)).2 i x ((P i).symm' hi)
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ij => exact ih.trans ij
  constructor
  · intro hx y hy
    exact ((hinvariant x y ((reachable_common P x y).mp hy)).mp hx) 0
  · intro hx n
    have hall : ∀ n y, (common P) x y → y ∈ knowledge P E n := by
      intro n
      induction n with
      | zero => exact fun y hy ↦ hx ((reachable_common P x y).mpr hy)
      | succ n ih =>
        intro y hy
        exact ⟨ih y hy,fun i z hz ↦ ih z ((common P).trans' hy (le_iSup P i hz))⟩
    exact hall n x ((common P).refl' x)

theorem knowledge_antitone (P : I → Setoid X) (E : Set X) :
    Antitone (knowledge P E) :=
  antitone_nat_of_succ_le fun _ _ h ↦ h.1

/-- Finite removal stabilizes within the number of initially possible
records. This is an equality of sets, including any retained null atoms. -/
theorem finite_commonKnowledge [Finite X] (P : I → Setoid X) (E : Set X) :
    ∃ n ≤ E.ncard, commonKnowledge P E = knowledge P E n ∧
      ∀ m, n ≤ m → knowledge P E m = knowledge P E n := by
  have hanti := knowledge_antitone P E
  have hcard : Antitone (fun n ↦ (knowledge P E n).ncard) :=
    fun n m hnm ↦ ncard_mono (hanti hnm)
  have hnext : ∀ m, (knowledge P E m).ncard = (knowledge P E (m+1)).ncard →
      (knowledge P E (m+1)).ncard = (knowledge P E (m+2)).ncard := by
    intro m hm
    have he : knowledge P E (m+1) = knowledge P E m :=
      eq_of_subset_of_ncard_le (hanti (by omega)) hm.le
    have hn := congrArg (everyone P) he
    exact congrArg Set.ncard hn.symm
  obtain ⟨n,hn,hstable⟩ := Nat.stabilises_of_antitone hcard hnext
  have hsets : ∀ m, n ≤ m → knowledge P E m = knowledge P E n := by
    intro m hm
    exact eq_of_subset_of_ncard_le (hanti hm) (hstable m hm).ge
  refine ⟨n,hn,?_,hsets⟩
  ext x
  constructor
  · intro hx; exact hx n
  · intro hx m
    by_cases hm : n ≤ m
    · rwa [hsets m hm]
    · exact hanti (by omega) hx

end
end MindFormal.A630NativeMargins
