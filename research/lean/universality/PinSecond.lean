import PinSample

/-!
# A packing containing no prescribed site and covering the exceptional free sites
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

theorem second (ha : rich G d Z s) (hs : s ≤ n) (ht : 4 * T.card * s < n)
    (hz : Disjoint Z T) :
    ∃ N, Tiles G d N ∧ Z ⊆ holes N ∧ Disjoint (holes N) T := by
  let L := options G d Z s
  let R := fun x : Fin n => above s {x}
  by_contra! h
  have hl : L ⊆ T.biUnion R := by
    intro U hu
    obtain ⟨hc,_,M,hm,hM⟩ := option_size hu
    obtain ⟨x,hx,ht⟩ := not_disjoint_iff.mp (h M hm (hM ▸ show Z ⊆ Z ∪ U from subset_union_left))
    rw [hM] at hx
    have hx := (mem_union.mp hx).resolve_left (disjoint_right.mp hz ht)
    exact mem_biUnion.mpr ⟨x,ht,above_iff.mpr
      ⟨hc,singleton_subset_iff.mpr hx⟩⟩
  have hr : L.card * n ≤ T.card * ((layer n s).card * s) := by
    refine (Nat.mul_le_mul_right _ ((card_le_card hl).trans card_biUnion_le)).trans ?_
    rw [sum_mul]
    have hu (x : Fin n) (_ : x ∈ T) : (R x).card * n ≤ (layer n s).card * s := by
      simpa [above,R] using sample_step s (notMem_empty x)
    simpa only [sum_const,smul_eq_mul] using sum_le_sum hu
  have h₁ : (layer n s).card * n ≤ 4 * L.card * n := Nat.mul_le_mul_right _ ha
  have h₂ := Nat.mul_lt_mul_of_pos_left ht (layer_pos hs)
  nlinarith

theorem spare_size (hd : 0 < d) (hb : 0 < b)
    (hr : r ≤ n) (hn : 0 < n) (hh : 8*b*d*d*h ≤ r) (s : ℕ) (hs : s < d) :
    4 * h * s < n := by
  have hu : 8*h*s ≤ 8*b*d*d*h := by
    rw [show 8*b*d*d*h = 8*h*(b*d*d) by ring]
    exact Nat.mul_le_mul_left _ (hs.le.trans ((Nat.le_mul_of_pos_left _ hb).trans
      (Nat.le_mul_of_pos_right _ hd)))
  nlinarith

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
