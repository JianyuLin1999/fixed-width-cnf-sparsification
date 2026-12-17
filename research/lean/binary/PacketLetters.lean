import AxisSampling
import FoldedList
import QuerySparsity

/-!
# Turning small sets of folded symbols into letters
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

open Binary
variable {M R : ℕ} {D : Finset (ZMod p)}
  {Z : Fin M → Finset (Point p K)} {e : Fin h → Point p K}
  {A : Finset (Fin h)} {U : Finset (Fin M)}

/-- Bare symbol table. The extra hypotheses apply to the directions and the point embedding. -/
structure Base (Z : Fin M → Finset (Point p K)) (D : Finset (ZMod p))
    (e : Fin h → Point p K) (t u a : ℕ) : Prop where
  mix : Mix D K h t u
  embed : Injective e
  size : ∀ b, (Z b).card ≤ p
  single : ∀ z, (univ.filter fun b => z ∈ Z b).card ≤ a
  pair : ∀ z y, z ≠ y → (univ.filter fun b => z ∈ Z b ∧ y ∈ Z b).card ≤ 1
  short : ∀ T, T.card < u^(K+1) → (univ.filter fun b => Z b ⊆ T).card ≤ p^K

theorem transfer_count (f : Fin M → Vec p d) (hf : Injective f) (P : Vec p d → Prop) [DecidablePred P] :
    (univ.filter fun b => P (f b)).card ≤ (univ.filter P).card :=
  card_le_card_of_injOn f
    (fun _ hb => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩) hf.injOn

theorem Frame.base (ha : Frame γ K L) (hm : Mix D K h t u) (he : Injective e)
    (hr : r ≤ K) (hdr : d ≤ K+r) (hu : u+K*(u*d) < L)
    (hp : u < p-1) (hd : d < p-1) (f : Fin M → Vec p d) (hf : Injective f) :
    Base (fun b => symbols γ K L (f b)) D e t u (p^r) := by
  refine ⟨hm,he,?_,?_,?_,?_⟩
  · intro b
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_fin]
    exact (Nat.le_mul_of_pos_left _ ha.width).trans (ha.slots.trans (Nat.sub_le ..))
  · intro z
    exact (transfer_count f hf (fun v => z ∈ symbols γ K L v)).trans (ha.single hr hdr z)
  · intro z y hzy
    refine (transfer_count f hf (fun v => z ∈ symbols γ K L v ∧ y ∈ symbols γ K L v)).trans ?_
    exact ha.pair (by omega) hzy
  intro T ht
  exact (transfer_count f hf (fun v => symbols γ K L v ⊆ T)).trans (ha.short_list hu hp hd T ht)

def letters (D : Finset (ZMod p)) (Z : Fin M → Finset (Point p K))
    (e : Fin h → Point p K) : Alphabet h M :=
  fun b => univ.filter fun v => ∃ z ∈ Z b, e v ∈ packet D z

theorem letter_mem {v : Fin h} {b : Fin M} :
    v ∈ letters D Z e b ↔ ∃ z ∈ Z b, e v ∈ packet D z := by
  simp only [letters,mem_filter,mem_univ,true_and]


end
end Flagship.Folded
