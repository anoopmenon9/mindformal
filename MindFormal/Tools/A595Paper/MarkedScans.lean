import MindFormal.Tools.A595Paper.Scans

set_option linter.style.header false

namespace MindFormal.A595Paper

theorem scan_to_left {Q A : Type*} (δ : Transition Q A) (f : ℤ → A) (mark : A → Bool)
    (q : Q) (h target : ℤ) (hle : target ≤ h)
    (hu : ∀ z, mark (f z) = true ↔ z = target)
    (ht : ∀ c, mark c ≠ true → δ q c = some (q, c, false)) :
    MachineRun δ ⟨⟨f, h⟩, q⟩ (h - target).toNat ⟨⟨f, target⟩, q⟩ := by
  have hd : ((h - target).toNat : ℤ) = h - target := Int.toNat_of_nonneg (by omega)
  have run := scan_left δ f h q (h - target).toNat (by
    intro k hk
    apply ht
    intro heq
    have := (hu _).1 heq
    omega)
  have he : h - ((h - target).toNat : ℤ) = target := by omega
  simpa only [he] using run

theorem scan_to_right {Q A : Type*} (δ : Transition Q A) (f : ℤ → A) (mark : A → Bool)
    (q : Q) (h target : ℤ) (hle : h ≤ target)
    (hu : ∀ z, mark (f z) = true ↔ z = target)
    (ht : ∀ c, mark c ≠ true → δ q c = some (q, c, true)) :
    MachineRun δ ⟨⟨f, h⟩, q⟩ (target - h).toNat ⟨⟨f, target⟩, q⟩ := by
  have hd : ((target - h).toNat : ℤ) = target - h := Int.toNat_of_nonneg (by omega)
  have run := scan_right δ f h q (target - h).toNat (by
    intro k hk
    apply ht
    intro heq
    have := (hu _).1 heq
    omega)
  have he : h + ((target - h).toNat : ℤ) = target := by omega
  simpa only [he] using run

end MindFormal.A595Paper
