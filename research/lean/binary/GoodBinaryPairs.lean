import BlockRestrictions

/-!
# Clean separated points require their original positive pair
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
variable {i j : Fin m} {v u : Fin h} {G : CNF (m*h)} {w z : Fin m → Fin M} {D₀ : Finset (Fin m × Fin h)}


theorem Scene.present (ha : Scene G Y W I z) (hi : i ∈ I)
    (hv : v ∉ dirty G Y I z i) (hu : u ∉ dirty G Y I z i) (he : separated Y v u) :
    clause i v u ∈ G ∩ input m Y := by
  have hv' : test Y I z {(i,v)} ∈ sol G := by
    by_contra hh
    exact hv (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have hu' : test Y I z {(i,u)} ∈ sol G := by
    by_contra hh
    exact hu (mem_filter.mpr ⟨mem_univ _,hh⟩)
  obtain ⟨c,hc,hbad⟩ := blocked_clause (pair_fails (z := z) ha.sound hi he)
  have h1 : pos i v ∈ c := removed (p₀ := (i,v)) hi (hu' c hc) hbad
  rw [Finset.pair_comm] at hbad
  have h2 : pos i u ∈ c := removed (p₀ := (i,u)) hi (hv' c hc) hbad
  have hsub : clause i v u ⊆ c := insert_subset h1 (singleton_subset_iff.mpr h2)
  have hcc := eq_of_subset_of_card_le hsub ((ha.width _ hc).trans (clause_size i he.1).symm.le)
  exact mem_inter.mpr ⟨hcc.symm ▸ hc,input_iff.mpr ⟨i,v,u,he,rfl⟩⟩

def closeSet (Y : Alphabet h M) (v : Fin h) : Finset (Fin h) :=
  insert v ((univ.filter (fun y => v ∈ Y y)).biUnion Y)

theorem far (hu : u ∉ closeSet Y v) : separated Y v u := by
  refine ⟨fun h => hu (mem_insert.mpr (.inl h.symm)),fun y hv hy => ?_⟩
  exact hu (mem_insert.mpr (.inr (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hv⟩,hy⟩)))

theorem Regular.close_le (hy : Regular Y N a ρ) (v : Fin h) :
    (closeSet Y v).card ≤ a*N + 1 := by
  apply (card_insert_le _ _).trans
  gcongr
  apply (card_biUnion_le_card_mul _ _ N (fun y _ => hy.size y)).trans
  have hh : (univ.filter (fun y => v ∈ Y y)).card ≤ a :=
    (freq_card (f := Y) (fun E => v ∈ E)).le.trans (hy.point _)
  exact Nat.mul_le_mul_right _ hh

theorem input_shape {c : Clause (m*h)} (hc : c ∈ input m Y) :
    c.card = 2 ∧ ∀ l ∈ c, l.2 = true := by
  obtain ⟨i,v,u,he,rfl⟩ := input_iff.mp hc
  refine ⟨clause_size i he.1,fun l hl => ?_⟩
  simp only [clause,mem_insert,mem_singleton] at hl
  rcases hl with rfl | rfl <;> rfl

theorem Regular.full (hy : Regular Y N a ρ) (hh : a*N + 1 < h) (m : ℕ) :
    positiveInput 2 (input m Y) := by
  refine ⟨fun _ => input_shape,fun x => ?_⟩
  obtain ⟨⟨i,v⟩,rfl⟩ := finProdFinEquiv.surjective x
  have hx : (closeSet Y v).card < (univ : Finset (Fin h)).card :=
    (hy.close_le v).trans_lt (by simpa using hh)
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card hx
  exact ⟨_,input_iff.mpr ⟨i,v,u,far hu,rfl⟩,mem_insert_self ..⟩

end
end Flagship.Binary
