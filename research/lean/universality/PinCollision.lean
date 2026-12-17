import PinPairs

/-!
# Cost of sampling independently of a bounded patch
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

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {G₀ : Host n} {e : Fin n → Fin m}

variable {ν : Fin m → Fin r} {ι : Fin r → Fin m} {π : Fin n → Fin r} {o : Fin m} {u₀ : Fin r} {I I' : Finset (Ticket n r)}

theorem disjoint_ratio (hc : Z.card = j) (hs : 16*j*s ≤ n) (hn : 0 < n) :
    15 * (layer n s).card ≤ 16 * (n-j).choose s := by
  let R := fun x : Fin n => above s {x}
  let L := powersetCard s (univ \ Z)
  have h : layer n s ⊆ L ∪ Z.biUnion R := by
    intro U hu
    obtain ⟨_,hu⟩ := mem_powersetCard.mp hu
    by_cases hd : Disjoint U Z
    · exact mem_union_left _ (mem_powersetCard.mpr ⟨fun _ hv =>
        mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hd hv⟩,hu⟩)
    obtain ⟨v,hv,hz⟩ := not_disjoint_iff.mp hd
    exact mem_union_right _ (mem_biUnion.mpr ⟨v,hz,above_iff.mpr ⟨hu,singleton_subset_iff.mpr hv⟩⟩)
  have hr : (Z.biUnion R).card * n ≤ j * ((layer n s).card * s) := by
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    have hu (x : Fin n) (_ : x ∈ Z) : (R x).card * n ≤ (layer n s).card * s := by
      simpa [above,R] using sample_step s (notMem_empty x)
    simpa only [sum_const,smul_eq_mul,hc] using sum_le_sum hu
  have he : L.card = (n-j).choose s := by
    unfold L
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),hc,card_univ,Fintype.card_fin]
  have hh : 16 * (Z.biUnion R).card ≤ (layer n s).card := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ hr).trans ?_
    rw [show 16*(j*((layer n s).card*s)) = (layer n s).card * (16*j*s) by ring]
    exact Nat.mul_le_mul_left _ hs
  have := (card_le_card h).trans (card_union_le ..)
  omega

theorem many_options (hj : 0 < j) (hc : j ≤ n) (hs : 16*j*s ≤ n)
    (ha : supplied G d v (j+s)) :
    45 * ((above j {v}).card * (layer n s).card) ≤
      64 * ∑ Z ∈ above j {v}, (options G d Z s).card := by
  have hg : 0 < (above j {v}).card := by
    rw [above_count v hj]
    exact Nat.choose_pos (by omega)
  obtain ⟨Z,hZ⟩ := card_pos.mp hg
  have hh := Nat.mul_le_mul_left (above j {v}).card
    (disjoint_ratio (above_iff.mp hZ).1 hs (by omega))
  unfold supplied at ha
  have ht := Nat.mul_le_mul_right ((j+s-1).choose (j-1)) ha
  rw [mul_assoc,above_many v hj s,mul_assoc] at ht
  linarith [exchange v G d j s hj]

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
