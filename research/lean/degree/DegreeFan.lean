import DegreeIsolates

/-!
# A uniform family with at most as many edges as vertices
-/
namespace Flagship.Containers.Routing.Degree
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {W T : Finset V}
variable {m k : ℕ} {z : Fin m} {p a : ℝ}

def arm (T : Finset V) (z : Fin m) (v : V) : Finset (V × Fin m) :=
  copy T (fun _ => z) ∪ ({v} ×ˢ univ)

def fan (W T : Finset V) (z : Fin m) : Graph (V × Fin m) :=
  blow {W} m ∪ (univ \ W).image (arm T z)

theorem fan_uniform (hs : T ⊆ W) (ht : T.card + m = W.card)
    (z : Fin m) {E : Finset (V × Fin m)} (h : E ∈ fan W T z) : E.card = W.card := by
  rcases mem_union.mp h with h|h
  · obtain ⟨R,hR,b,rfl⟩ := in_blow.mp h
    rw [mem_singleton.mp hR,count_copy]
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  have hd : Disjoint (copy T (fun _ => z)) ({v} ×ˢ (univ : Finset (Fin m))) := by
    refine disjoint_left.mpr fun y hy h' => ?_
    have h₁ : y.1 = v := mem_singleton.mp (mem_product.mp h').1
    exact (mem_sdiff.mp hv).2 (h₁ ▸ hs (in_copy.mp hy).1)
  rw [arm,card_union_of_disjoint hd,count_copy,card_product,card_singleton,one_mul,
    card_univ,Fintype.card_fin,ht]

theorem fan_count (hm : 0 < m) (W T : Finset V) (z : Fin m) :
    (fan W T z).card ≤ m ^ W.card + Fintype.card V := by
  refine (card_union_le _ _).trans ?_
  rw [count_transversals hm,←card_univ]
  exact Nat.add_le_add_left (card_image_le.trans (card_le_card sdiff_subset)) _

theorem fan_few (hm : 2 ≤ m) (hc : m ^ W.card ≤ Fintype.card V)
    (T : Finset V) (z : Fin m) :
    (fan W T z).card ≤ Fintype.card (V × Fin m) := by
  refine (fan_count (by omega : 0 < m) W T z).trans ?_
  rw [Fintype.card_prod,Fintype.card_fin]
  exact (Nat.add_le_add_right hc _).trans
    (by rw [←Nat.mul_two]; exact Nat.mul_le_mul_left _ hm)

theorem fan_sparse {l : ℕ} (hc : l * m ^ W.card ≤ Fintype.card V)
    (T : Finset V) (z : Fin m) :
    l * m * (fan W T z).card ≤ (l+1) * Fintype.card (V × Fin m) := by
  have hh := Nat.mul_le_mul_left l (fan_count ((Nat.zero_le _).trans_lt z.isLt) W T z)
  rw [Fintype.card_prod,Fintype.card_fin]
  rw [mul_add] at hh
  calc
    _ = l * (fan W T z).card * m := by ring
    _ ≤ (Fintype.card V + l * Fintype.card V) * m :=
      Nat.mul_le_mul_right _ (hh.trans (Nat.add_le_add_right hc _))
    _ = _ := by ring

end
end Flagship.Containers.Routing.Degree
