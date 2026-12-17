import LiftAverage

/-!
# An independent sparse addition gives all the smaller deletion sizes
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


def packError (n d k : ℕ) (p : ℝ) :=
  coin (pairs n) p fun H => mark (¬ reserve H d k)

theorem one_layer (ha : almostEvery G d k) (hd : 0 < d) (hk : k ≤ n) (ht : s+t*d = k)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : packError n d k p ≤ 1/4) :
    (coin (pairs n) p fun H => mark (¬abundant (G ∪ H) d s)) ≤ 1/2 := by
  have h := coin_mono hp hp' (W:=pairs n) (fun H _ => perm_bad_general ha hd hk ht H)
  let f := fun H => mark (¬abundant (G ∪ H) d s)
  rw [coin_sum _ _ _ (fun σ H => f (relabel H σ)),coin_factor,coin_plus,coin_fixed] at h
  simp only [relabel_coin,sum_const,card_univ,nsmul_eq_mul] at h
  refine le_trans (le_of_mul_le_mul_left h (permCount_pos n)) ?_
  unfold packError at hb
  linarith

theorem abundant_mono (h : G ⊆ H) (ha : abundant G d s) : abundant H d s := by
  refine ha.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro U hu
  obtain ⟨hu,M,⟨hr,hp⟩,he⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hu,M,⟨hr,hp.trans h⟩,he⟩

def allSmaller (G : Host n) (d k : ℕ) : Prop :=
  ∀ s ∈ (range (k+1)).filter (fun s => ∃ t : ℕ, s+t*d=k), abundant G d s

theorem lift_smaller (ha : almostEvery G d k) (hd : 0 < d) (hk : k ≤ n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : packError n d k p ≤ 1/4)
    (hq : Universality.scale n * p ≤ q) (hu : q ≤ 1) :
    (coin (pairs n) q fun H => mark (¬allSmaller (G ∪ H) d k)) ≤ slack n := by
  let L := (range (k+1)).filter (fun s => ∃ t : ℕ, s+t*d=k)
  let f := fun s H => mark (¬abundant (G ∪ H) d s)
  have hq' : 0 ≤ q := le_trans (by positivity) hq
  refine le_trans (coin_mono hq' hu (fun H _ => mark_join L (abundant (G ∪ H) d))) ?_
  rw [coin_sum L _ _ f]
  refine (sum_le_sum (g:=fun _ => room (Universality.scale n)) ?_).trans ?_
  swap
  · rw [sum_const,nsmul_eq_mul,slack]
    refine mul_le_mul_of_nonneg_right ?_ (room_pos _).le
    have hl : L.card ≤ n+1 := (card_filter_le ..).trans (by simpa)
    exact_mod_cast hl
  intro s hs
  obtain ⟨t,ht⟩ := (mem_filter.mp hs).2
  refine amplify ?_ ?_ hp hp' (one_layer ha hd hk ht hp hp' hb) hq hu
  · intro H H' hh
    exact mark_order (mt (abundant_mono (union_subset_union (Subset.refl G) hh)))
  intro H
  unfold f mark
  split <;> simp

theorem smaller_stocked (h : allSmaller G d k) (ht : k+t*d=n) (hk : a*n ≤ k)
    (hd : 0 < d) (b : ℕ) : stocked G d b a := by
  intro s hs
  obtain ⟨_,hu,l,hl⟩ := grid_residue hs
  have hv : s ≤ k := Nat.cast_le.mp (hu.trans hk)
  have ht' : t ≤ l := Nat.le_of_mul_le_mul_right (by omega) hd
  refine h s (mem_filter.mpr ⟨mem_range.mpr (by omega),l-t,?_⟩)
  rw [Nat.sub_mul]
  omega


end
end Flagship.Containers.Routing.Universality.Pivot
