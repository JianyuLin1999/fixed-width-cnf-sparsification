import LiftTolls

/-!
# One packet cannot account for a large family of sources
-/
namespace Flagship.Folded
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w l N M R C : ℕ}
variable {q B δ α ε ρ x : ℝ}
open Binary
variable [Fact p.Prime] {γ : ZMod p}
variable {D : Finset (ZMod p)} {Z : Fin M → Finset (Point p K)} {e : Fin h → Point p K}
variable {A S : Finset (Fin h)} {U : Finset (Fin M)} {i j : Fin m}
variable {f : Fin h → Fin m × Fin h}
variable {W W' : Finset (Fin m → Fin M)} {I : Finset (Fin m)} {Y : Alphabet h M}

theorem Base.single_packet (ha : Base Z D e t u a) (hf : Flat I W q)
    (hw : W.Nonempty) (hi : i ∈ I) (hs : Tolls K h M D.card p a t q)
    (he : Queries (letters D Z e) I W i A f)
    (hS : S ⊆ A) (hj : ∀ v ∈ S, (f v).1 = j) (z : Point p K) :
    t*(prepacket D e f S z).card < h := by
  by_contra! hc
  let Y := letters D Z e
  let E := prepacket D e f S z
  have hd : (E.image f).card ≤ D.card*p := by
    apply le_trans _ (packet_size D z)
    apply card_le_card_of_injOn (fun y : Fin m × Fin h => e y.2)
    · intro y hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact packet_comm.mp (mem_filter.mp hv).2
    intro y hy y' hy' hh
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨v',hv',rfl⟩ := mem_image.mp hy'
    exact Prod.ext ((hj v (mem_filter.mp hv).1).trans
      (hj v' (mem_filter.mp hv').1).symm) (ha.embed hh)
  let L := W.filter fun w => ∃ y ∈ E.image f, knows Y w y
  have ht : ∀ y ∈ E.image f, y.1 ∈ I := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact he.free v (hS (mem_filter.mp hv).1)
  have hh : W ⊆ unitsAt W i (avoids Y E) ∪ L := by
    intro w hw'
    by_cases hz : Disjoint E (Y (w i))
    · exact mem_union_left _ (mem_filter.mpr ⟨hw',mem_filter.mpr ⟨mem_univ _,hz⟩⟩)
    obtain ⟨v,hv,hz'⟩ := not_disjoint_iff.mp hz
    exact mem_union_right _ (mem_filter.mpr ⟨hw',f v,mem_image_of_mem _ hv,
      he.rescue v (hS (mem_filter.mp hv).1) w hw' hz'⟩)
  have hu := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hh).trans (card_union_le _ _))
  rw [Nat.cast_add] at hu
  have hq := hs.fixed.nn
  have ha' := (hf.count hi (avoids Y E)).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (ha.avoid hc)) (by positivity))
  have hb := (ha.cost hf _ ht).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mul_le_mul_right (D.card*p*a) hd)) (by positivity))
  have hv := mul_lt_mul_of_pos_left hs.shared
    (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hw))
  rw [Nat.cast_add] at hv
  linarith only [hu,ha',hb,hv]

end
end Flagship.Folded
