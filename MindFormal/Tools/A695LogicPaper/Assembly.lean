import MindFormal.Tools.A695LogicPaper.IntegerSequence

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.IntegerProgram

structure Assembly (α : Type*) where
  commands : List Command
  result : α
  next : ℕ

abbrev Builder (α : Type*) := ℕ → Assembly α

def ret {α : Type*} (a : α) : Builder α := fun n ↦ ⟨[],a,n⟩

def bind {α β : Type*} (p : Builder α) (f : α → Builder β) : Builder β := fun n ↦
  let a := p n
  let b := f a.result a.next
  ⟨a.commands++b.commands,b.result,b.next⟩

def put (op : Operation) : Builder ℕ := fun n ↦ ⟨[⟨n,op⟩],n,n+1⟩

def Safe {α : Type*} (p : Builder α) : Prop := ∀ n,
  (p n).next=n+(p n).commands.length ∧ ∀ c∈(p n).commands,n≤c.destination

theorem safe_ret {α : Type*} (a : α) : Safe (ret a) := by
  intro n
  simp [ret]

theorem safe_put (op : Operation) : Safe (put op) := by
  intro n
  simp [put]

theorem safe_bind {α β : Type*} (p : Builder α) (f : α → Builder β)
    (hp : Safe p) (hf : ∀ a,Safe (f a)) : Safe (bind p f) := by
  intro n
  obtain ⟨hn,hpc⟩ := hp n
  obtain ⟨hm,hfc⟩ := hf (p n).result (p n).next
  constructor
  · dsimp only [bind]
    rw [hm,hn,List.length_append]
    omega
  · intro c hc
    rcases List.mem_append.mp hc with ha | hb
    · exact hpc c ha
    · exact (Nat.le_add_right n _).trans (hn ▸ hfc c hb)

theorem safe_preserves {α : Type*} (p : Builder α) (hp : Safe p) (n : ℕ)
    (v : Values) (r : ℕ) (hr : r<n) : evaluate (p n).commands v r=v r := by
  have hgen : ∀ (cs : List Command) (w : Values),
      (∀ c∈cs,n≤c.destination) → evaluate cs w r=w r := by
    intro cs
    induction cs with
    | nil => intro w _; rfl
    | cons c cs ih =>
      intro w hd
      change evaluate cs (c.eval w) r=w r
      rw [ih (c.eval w) (fun d hd' ↦ hd d (List.mem_cons_of_mem _ hd'))]
      exact Function.update_of_ne (by have hh := hd c (List.mem_cons_self); omega) _ _
  exact hgen _ v (hp n).2

theorem bind_evaluate {α β : Type*} (p : Builder α) (f : α → Builder β)
    (n : ℕ) (v : Values) :
    evaluate ((bind p f) n).commands v=
      evaluate (f (p n).result (p n).next).commands (evaluate (p n).commands v) :=
  evaluate_append _ _ _

theorem put_value (op : Operation) (n : ℕ) (v : Values) :
    evaluate (put op n).commands v (put op n).result=op.eval v := by
  simp [put,evaluate,Command.eval]

theorem put_next (op : Operation) (n : ℕ) : (put op n).result<(put op n).next := by
  simp [put]

end MindFormal.A695LogicPaper.IntegerProgram
