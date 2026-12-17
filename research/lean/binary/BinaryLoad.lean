import GoodBinaryPairs

/-!
# Incidence accounting on the original positive clauses only
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
variable {i j : Fin m} {v u : Fin h} {G : CNF (m*h)} {w z : Fin m → Fin M} {D₀ : Finset (Fin m × Fin h)}


def load (Y : Alphabet h M) (G : CNF (m*h)) (i : Fin m) : ℕ :=
  ∑ v, degree (G ∩ input m Y) (pos i v)

theorem total_load (Y : Alphabet h M) (G : CNF (m*h)) :
    ∑ i, load Y G i = 2 * (G ∩ input m Y).card := by
  let f : Fin (m*h) → Fin (m*h) × Bool := fun x => (x,true)
  have hin : Injective f := fun _ _ hh => (Prod.mk.inj hh).1
  have he : ∀ c ∈ G ∩ input m Y, c.card = 2 :=
    fun _ hc => (input_shape (mem_inter.mp hc).2).1
  have hd : ∀ c ∈ G ∩ input m Y, c ⊆ univ.image f := by
    intro c hc l hl
    exact mem_image.mpr ⟨l.1,mem_univ _,Prod.ext rfl
      ((input_shape (mem_inter.mp hc).2).2 l hl).symm⟩
  rw [← twice he hd,sum_image hin.injOn]
  let g := fun p : Fin m × Fin h => degree (G ∩ input m Y) (pos p.1 p.2)
  rw [← Fintype.sum_equiv finProdFinEquiv g _ (fun _ => rfl),Fintype.sum_prod_type]
  rfl

theorem load_peak (hdeg : ∀ x, (degree (G ∩ input m Y) (x,true) : ℝ) ≤ R) (i : Fin m) :
    (load Y G i:ℝ) ≤ h*R := by
  unfold load
  push_cast
  exact (sum_le_sum (s := univ) (fun v _ => hdeg (finProdFinEquiv (i,v)))).trans (by simp)

theorem Scene.degree_bound (ha : Scene G Y W I z) (hi : i ∈ I)
    (hy : Regular Y N a ρ) (hv : v ∉ dirty G Y I z i) :
    h ≤ degree (G ∩ input m Y) (pos i v) + (dirty G Y I z i).card + (a*N+1) := by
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
  have hele : E.card ≤ (dirty G Y I z i).card + (a*N+1) :=
    (card_union_le _ _).trans (Nat.add_le_add_left (hy.close_le _) _)
  omega

end
end Flagship.Binary
