import PinOrders

/-!
# Unary restrictions near the patch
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

variable {B₁ : Finset (Fin r)}

def unary (v : Fin n) (u : Fin r) : Ticket n r := ({v},fun _ => u)

def exclude (T : Finset (Fin n)) (B₁ : Finset (Fin r)) :=
  (T ×ˢ B₁).image (fun p => unary p.1 p.2)

theorem unary_support (ht : T ⊆ W) {i : Ticket n r} (hi : i ∈ exclude T B₁) :
    i.1.Nonempty ∧ i.1 ⊆ W := by
  obtain ⟨⟨v,u⟩,h,rfl⟩ := mem_image.mp hi
  exact ⟨singleton_nonempty _,singleton_subset_iff.mpr (ht (mem_product.mp h).1)⟩

theorem unary_bound (P : Ticket n r → Prop) (T : Finset (Fin n)) (B₁ : Finset (Fin r))
    (hr : 0 < r) (hh : 512 * (((exclude T B₁).filter P).card:ℝ) ≤ r) :
    bill P (exclude T B₁) ≤ 1/64 := by
  have hx (i) (hi : i ∈ (exclude T B₁).filter P) : fee r i.1.card = 8/r := by
    obtain ⟨⟨v,u⟩,_,rfl⟩ := mem_image.mp (mem_filter.mp hi).1
    simp [unary,fee]
  rw [bill,←sum_filter,sum_congr rfl hx,sum_const,nsmul_eq_mul,←mul_div_assoc,
    div_le_iff₀ (by positivity : 0 < (r:ℝ))]
  linarith

theorem unary_dom (v : Fin n) (hr : 0 < r)
    (hb : T.Nonempty → 512 * (B₁.card:ℝ) ≤ r) :
    bill (atDom v) (exclude T B₁) ≤ 1/64 := by
  apply unary_bound _ _ _ hr
  by_cases hh : T.Nonempty
  · have hs : (exclude T B₁).filter (atDom v) ⊆ B₁.image (unary v) := by
      intro i hi
      obtain ⟨hi,hv⟩ := mem_filter.mp hi
      obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hi
      have hv' : v = x := mem_singleton.mp hv
      subst v
      exact mem_image_of_mem _ (mem_product.mp h).2
    exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      ((card_le_card hs).trans card_image_le)) (by norm_num)) (hb hh)
  rw [not_nonempty_iff_eq_empty.mp hh]
  simp [exclude]

theorem unary_ran (u : Fin r) (B₁ : Finset (Fin r)) (hr : 0 < r)
    (ht : 512 * (T.card:ℝ) ≤ r) :
    bill (atRan u) (exclude T B₁) ≤ 1/64 := by
  apply unary_bound _ _ _ hr
  have hs : (exclude T B₁).filter (atRan u) ⊆ T.image (fun v => unary v u) := by
    intro i hi
    obtain ⟨hi,hu⟩ := mem_filter.mp hi
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hi
    obtain ⟨_,_,hy⟩ := mem_image.mp hu
    change y = u at hy
    subst u
    exact mem_image_of_mem (fun v => unary v y) (mem_product.mp h).1
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    ((card_le_card hs).trans card_image_le)) (by norm_num)) ht

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
