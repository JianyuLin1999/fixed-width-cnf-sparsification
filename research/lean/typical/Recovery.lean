import ParabolicBuckets
import PatternQuery

/-!
# Linear recovery of a bit at a shared offset, with no repeated read
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}
variable {l u b c p r t : ℕ} {P : Ω → Prop}
variable {E D L R₀ Z : Type*}
variable {V W K X Y : Type*}


def low (b : Bool) : ZMod 2 := if b then 1 else 0
def high (x : ZMod 2) : Bool := decide (x = 1)

@[simp] theorem high_low (b) : high (low b) = b := by decide +revert
@[simp] theorem low_high (b) : low (high b) = b := by decide +revert
@[simp] theorem twice (b : ZMod 2) : b + b = 0 := by decide +revert
theorem high_add (a b) : high (a+b) = Bool.xor (high a) (high b) := by decide +revert

def parity [Fintype V] (f : V → Bool) : Bool := high (∑ v, low (f v))

def parity_on (A : Finset V) (f : V → Bool) : Bool := high (∑ v ∈ A, low (f v))

theorem make_parity (hs : Known S) (A : Finset V)
    {f : V → Bit Ω} (hf : ∀ v ∈ A, Made S (f v) c) :
    Made S (fun ω => parity_on A (fun v => f v ω)) (A.card*(c+1)) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [card_empty,zero_mul]
    exact ready (by simpa [parity_on] using hs (high 0))
  | @insert v A hv ih =>
    have h := oper Bool.xor (hf v (mem_insert_self _ _))
      (ih (fun u hu => hf u (mem_insert_of_mem hu)))
    have hx : (fun ω => parity_on (insert v A) (fun v => f v ω)) =
        act Bool.xor (f v) (fun ω => parity_on A (fun v => f v ω)) := by
      funext ω
      simp [parity_on,hv,high_add,act]
    rw [hx]
    exact h.weaken (by rw [card_insert_of_notMem hv,Nat.add_mul];omega)

structure Banks (X Z V : Type*) [Fintype V] where
  ask : X → Z → V → Prop
  write : (X → Bool) → V → Bool
  loss : ∀ a b : X, ∀ i j l : Z, (∃ v, ask a i v ∧ ask b l v) →
    (∃ v, ask a j v ∧ ask b l v) → i = j
  recover : ∀ (x : X) (i : Z) (f : X → Bool),
    parity (fun v => if ask x i v then write f v else false) = f x

namespace Geometry
variable [Field K] [Fintype K] [Fintype Z]

def store (s : Z → K) (f : Space K → Bool) : Bucket K Z → Bool
  | .inl x => f x
  | .inr j => high (∑ x, if labels (s j.1) x = j.2 then low (f x) else 0)

theorem recover (s : Z → K) (x : Space K) (t : Z) (f : Space K → Bool) :
    parity (fun v => if serves s x t v then store s f v else false) = f x := by
  let g (y : Space K) := if labels (s t) y = labels (s t) x then low (f y) else 0
  have hx : g x = low (f x) := by simp [g]
  have he : (∑ a, low (if serves s x t (Sum.inl a) then store s f (Sum.inl a)
        else false)) = ∑ a ∈ univ.erase x, g a := by
    have he' : univ.erase x = univ.filter (fun a => a ≠ x) := by ext; simp
    rw [he',sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y = x
    · simp [serves,hy,low]
    by_cases hz : labels (s t) y = labels (s t) x <;> simp [g,serves,store,hy,hz,low]
  have hp : (∑ b, low (if serves s x t (Sum.inr b) then store s f (Sum.inr b)
        else false)) = ∑ a, g a := by
    rw [sum_eq_single (t,labels (s t) x)]
    · simp only [serves,if_true,store,low_high,g]
    · intro b _ hb
      simp [serves,hb,low]
    simp
  rw [parity,Fintype.sum_sum_type,he,hp]
  rw [←sum_erase_add _ _ (mem_univ x),←add_assoc,twice,zero_add,hx,high_low]

def banks (s : Z → K) (hs : Injective s) : Banks (Space K) Z (Bucket K Z) :=
  ⟨serves s,store s,fun _ _ _ _ _ h g => one_lost hs h g,recover s⟩
end Geometry

end
end Typical.Circuit
