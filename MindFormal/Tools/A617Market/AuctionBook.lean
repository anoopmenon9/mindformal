import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.List.Sort
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Auction
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

inductive Message (K : Type*) where
  | bid : K → Message K
  | ask : K → Message K
  | cancel : ℕ → Message K
  | idle : Message K
  deriving DecidableEq

structure Order (A K : Type*) where
  owner : A
  price : K
  buy : Bool
  arrival : ℕ
  deriving DecidableEq

structure Fill (A K : Type*) where
  seller : A
  buyer : A
  paid : K
  deriving DecidableEq

/-- Cash and units here are FREE assets. Outstanding bids escrow their
whole limit price, asks escrow one unit. Arrival is a public message counter. -/
structure Book (A K : Type*) where
  cash : A → ℝ
  units : A → ℕ
  orders : List (Order A K)
  clock : ℕ

variable {A K : Type*} (price : K → ℝ)

def executable (incoming resting : Order A K) : Prop :=
  incoming.owner≠resting.owner ∧ incoming.buy≠resting.buy ∧
    if incoming.buy then price resting.price≤price incoming.price
    else price incoming.price≤price resting.price

def preferred (incoming x y : Order A K) : Prop :=
  if incoming.buy then
    price x.price<price y.price ∨ price x.price=price y.price ∧ x.arrival≤y.arrival
  else price y.price<price x.price ∨ price x.price=price y.price ∧ x.arrival≤y.arrival

/-- Lowest executable ask / highest executable bid, with arrival priority.
The resting order is an earlier assent: no contemporary second V is read. -/
def best (incoming : Order A K) : List (Order A K) → Option (Order A K)
  | [] => none
  | o::os =>
      match best incoming os with
      | none => if executable price incoming o then some o else none
      | some r => if executable price incoming o ∧ preferred price incoming o r
          then some o else some r

theorem best_member {incoming : Order A K} {os : List (Order A K)} {o : Order A K}
    (h : best price incoming os=some o) : o ∈ os ∧ executable price incoming o := by
  induction os with
  | nil => simp [best] at h
  | cons x xs ih =>
      cases hb : best price incoming xs with
      | none =>
          by_cases hx : executable price incoming x
          · have hx' : x=o := by simpa only [best,hb,ite_eq_left hx,Option.some.injEq] using h
            subst o
            exact ⟨by simp,hx⟩
          · simp [best,hb,hx] at h
      | some r =>
          by_cases hx : executable price incoming x ∧ preferred price incoming x r
          · have hx' : x=o := by simpa only [best,hb,ite_eq_left hx,Option.some.injEq] using h
            subst o
            exact ⟨by simp,hx.1⟩
          · have hr' : r=o := by simpa only [best,hb,ite_eq_right hx,Option.some.injEq] using h
            subst r
            obtain ⟨hm,he⟩ := ih hb
            exact ⟨by simp [hm],he⟩

def reserve (B : Book A K) (o : Order A K) : Option (Book A K) :=
  if o.buy then
    if 0≤price o.price ∧ price o.price≤B.cash o.owner then
      some { B with cash := Function.update B.cash o.owner (B.cash o.owner-price o.price) }
    else none
  else if 0<B.units o.owner ∧ 0≤price o.price then
    some { B with units := Function.update B.units o.owner (B.units o.owner-1) }
  else none

def cancel (B : Book A K) (a : A) (id : ℕ) : Book A K :=
  match B.orders.find? (fun o ↦ o.owner=a ∧ o.arrival=id) with
  | none => B
  | some o =>
      { B with
        cash := fun j ↦ B.cash j+if o.buy ∧ j=a then price o.price else 0
        units := fun j ↦ B.units j+if ¬o.buy ∧ j=a then 1 else 0
        orders := B.orders.erase o }

def matchOrder (B : Book A K) (incoming : Order A K) : Book A K × Option (Fill A K) :=
  match reserve price B incoming with
  | none => (B,none)
  | some R =>
      match best price incoming B.orders with
      | none => ({ R with orders := R.orders++[incoming] },none)
      | some old =>
          let buyer := if incoming.buy then incoming.owner else old.owner
          let seller := if incoming.buy then old.owner else incoming.owner
          let bid := if incoming.buy then price incoming.price else price old.price
          ({ R with
            cash := fun a ↦ R.cash a+(if a=seller then price old.price else 0)+
              (if a=buyer then bid-price old.price else 0)
            units := fun a ↦ R.units a+if a=buyer then 1 else 0
            orders := B.orders.erase old },some ⟨seller,buyer,old.price⟩)

def step (B : Book A K) (a : A) (m : Message K) : Book A K × Option (Fill A K) :=
  let B' := { B with clock := B.clock+1 }
  match m with
  | .idle => (B',none)
  | .cancel id => (cancel price B' a id,none)
  | .bid k => matchOrder price B' ⟨a,k,true,B.clock⟩
  | .ask k => matchOrder price B' ⟨a,k,false,B.clock⟩

def run : Book A K → List (A × Message K) → Book A K × List (Option (Fill A K))
  | B,[] => (B,[])
  | B,(a,m)::ms =>
      let next := step price B a m
      let later := run next.1 ms
      (later.1,next.2::later.2)

/-- This induction propagates labels AND their global queue order to every
reservation, cancellation, resting-price fill and returned book. -/
theorem queue_induction (B : Book A K) (q q' : List (A × Message K)) (hq : q=q') :
    run price B q=run price B q' := by cases hq; rfl

theorem one_mark_per_message (B : Book A K) (q : List (A × Message K)) :
    (run price B q).2.length=q.length := by
  induction q generalizing B with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ (ih (step price B x.1 x.2).1)

theorem bid_reservation_nonnegative {B R : Book A K} {o : Order A K}
    (hb : ∀ a,0≤B.cash a) (ho : o.buy=true) (h : reserve price B o=some R) :
    ∀ a,0≤R.cash a := by
  simp only [reserve,ho,ite_true] at h
  split_ifs at h with hf
  · cases h
    intro a
    by_cases ha : a=o.owner
    · simpa [ha] using sub_nonneg.mpr hf.2
    · simpa only [Function.update_of_ne ha] using hb a

theorem resting_price {B : Book A K} {o : Order A K} {f : Fill A K}
    (h : (matchOrder price B o).2=some f) :
    ∃ old ∈ B.orders,executable price o old ∧ f.paid=old.price ∧ f.buyer≠f.seller := by
  unfold matchOrder at h
  cases hr : reserve price B o with
  | none => simp only [hr] at h; contradiction
  | some R =>
      rw [hr] at h
      cases hb : best price o B.orders with
      | none => simp only [hb] at h; contradiction
      | some old =>
          rw [hb] at h
          cases h
          obtain ⟨hm,he⟩ := best_member price hb
          refine ⟨old,hm,he,rfl,?_⟩
          cases ho : o.buy
          · simpa only [ho,Bool.false_eq_true,ite_false] using he.1.symm
          · simpa only [ho,ite_true] using he.1

end
end MindFormal.A617Market.Auction
