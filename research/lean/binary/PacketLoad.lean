import PacketClean
import BinaryRetention

/-!
# Original pairs recovered using only a local exclusion count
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

variable {f : Fin h → Fin m × Fin h} {i : Fin m}

variable {q : ℝ} {W W' : Finset (Fin m → Fin M)} {I : Finset (Fin m)}
  {Y : Alphabet h M} {N : ℕ} {b₀ : Fin M}

open Rate
variable {G : CNF (m*h)} {z : Fin m → Fin M} {v : Fin h}
variable {B δ α x ε : ℝ} {l : ℕ}

theorem Base.near (hy : Base Z D e t u a) (v : Fin h) :
    (closeSet (letters D Z e) v).card ≤ D.card*p*a*(p*(D.card*p)) + 1 := by
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right
    ((card_biUnion_le_card_mul _ _ _ (fun y _ => hy.letter_size y)).trans
      (Nat.mul_le_mul_right _ (hy.point v))) _

theorem positive (hy : ∀ v, (closeSet Y v).card ≤ d) (hh : d < h) (m : ℕ) :
    positiveInput 2 (input m Y) := by
  refine ⟨fun _ => input_shape,fun x => ?_⟩
  obtain ⟨⟨i,v⟩,rfl⟩ := finProdFinEquiv.surjective x
  have hx : (closeSet Y v).card < (univ : Finset (Fin h)).card :=
    (hy v).trans_lt (by simpa using hh)
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card hx
  exact ⟨_,input_iff.mpr ⟨i,v,u,far hu,rfl⟩,mem_insert_self ..⟩

theorem degree_bound (ha : Scene G Y W I z) (hi : i ∈ I)
    (hy : ∀ v, (closeSet Y v).card ≤ d) (hv : v ∉ dirty G Y I z i) :
    h ≤ degree (G ∩ input m Y) (pos i v) + (dirty G Y I z i).card + d := by
  let D := dirty G Y I z i
  let E := D ∪ closeSet Y v
  have hh : (univ \ E).card ≤ degree (G ∩ input m Y) (pos i v) := by
    apply card_le_card_of_injOn (clause i v)
    · intro u hu
      have hn := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hu).2)
      exact hits_iff.mpr ⟨ha.present hi hv hn.1 (far hn.2),mem_insert_self ..⟩
    · intro u hu t ht he
      have hn := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hu).2)
      have hmem : pos i u ∈ clause i v t := he ▸ (show pos i u ∈ clause i v u by simp [clause])
      simpa [clause,(far hn.2).1.symm] using hmem
  have hcard := card_sdiff_add_card_eq_card (subset_univ E)
  rw [card_univ,Fintype.card_fin] at hcard
  have hele : E.card ≤ (dirty G Y I z i).card + d :=
    (card_union_le _ _).trans (Nat.add_le_add_left (hy _) _)
  omega

theorem missing (ha : Scene G Y W I z) (hi : i ∈ I) (hy : ∀ v, (closeSet Y v).card ≤ d) :
    h*h ≤ load Y G i + h * (2*(dirty G Y I z i).card + d) := by
  let D := dirty G Y I z i
  let f := fun v => degree (G ∩ input m Y) (pos i v)
  have hc := card_sdiff_add_card_eq_card (subset_univ D)
  rw [card_univ,Fintype.card_fin] at hc
  have h1 : ∑ _v ∈ univ \ D, h ≤ ∑ v ∈ univ \ D, (f v + (D.card + d)) := by
    apply sum_le_sum
    intro v hv
    rw [← Nat.add_assoc]
    exact degree_bound ha hi hy (mem_sdiff.mp hv).2
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h1
  have h2 : ∑ v ∈ univ \ D, f v ≤ load Y G i := sum_le_sum_of_subset (subset_univ _)
  have h3 : (univ \ D).card * (D.card + d) ≤ h * (D.card + d) :=
    Nat.mul_le_mul_right _ (by omega)
  change h*h ≤ load Y G i + h * (2*D.card + d)
  nlinarith [congrArg (· * h) hc]



end
end Flagship.Folded
