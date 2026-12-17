import AxisLine

/-!
# Unions of permitted lines and a counting bound per direction
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

variable {v w z x y : Point p K} {i j : ZMod p} {D : Finset (ZMod p)}

def packet (D : Finset (ZMod p)) (z : Point p K) :=
    D.biUnion (fun j => line j z)

theorem packet_mem : v ∈ packet D z ↔ ∃ j ∈ D, label j v = label j z := by
  simp only [packet,mem_biUnion,line_mem]

theorem packet_comm : v ∈ packet D z ↔ z ∈ packet D v := by
  simp only [packet_mem,eq_comm]

theorem packet_size (D : Finset (ZMod p)) (z : Point p K) :
    (packet D z).card ≤ D.card * p :=
  card_biUnion_le_card_mul _ _ _ (fun _ _ => (line_size ..).le)

theorem through (hk : 0 < K) (h : label i v ≠ label i w) (D : Finset (ZMod p)) :
    (line i v ∩ packet D w).card ≤ D.card := by
  rw [packet,inter_biUnion]
  exact (card_biUnion_le_card_mul _ _ 1 (fun j _ => crossing hk h j)).trans_eq (mul_one _)

theorem line_congestion (i : ZMod p) (A : Finset (Point p K)) (w : ℕ)
    (h : ∀ v, (A.filter fun z => label i v = label i z).card ≤ w) :
    A.card ≤ w*p^K := by
  have hc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := A) (t := univ) (fun z v => label i v = label i z)
  change (∑ z ∈ A, (line i z).card) =
    ∑ v, (A.filter fun z => label i v = label i z).card at hc
  simp only [line_size,sum_const,smul_eq_mul] at hc
  apply Nat.le_of_mul_le_mul_right _ (Fact.out : p.Prime).pos
  refine hc.trans_le ((sum_le_card_nsmul _ _ w (fun v _ => h v)).trans_eq ?_)
  rw [smul_eq_mul,card_univ,vec_card,pow_succ]
  ring

variable {ι : Type*} {e g : ι → Point p K} {A : Finset ι} {B : Finset (Point p K)}

def parallelSet (e : ι → Point p K) (A : Finset ι) (i : ZMod p) :=
    A.biUnion (fun a => line i (e a))

theorem parallel_mem : z ∈ parallelSet e A i ↔ ∃ a ∈ A, label i z = label i (e a) := by
  simp only [parallelSet,mem_biUnion,line_mem]

theorem parallel_invariant (e : ι → Point p K) (A : Finset ι) (i : ZMod p) (z : Point p K) :
    z + direction K i ∈ parallelSet e A i ↔ z ∈ parallelSet e A i := by
  simp only [parallel_mem,label_add]

theorem parallel_size (A : Finset ι) (he : Injective e) (i : ZMod p) :
    A.card ≤ (parallelSet e A i).card := by
  exact card_le_card_of_injOn e (fun a ha => parallel_mem.mpr ⟨a,ha,rfl⟩) he.injOn

end
end Flagship.Folded
