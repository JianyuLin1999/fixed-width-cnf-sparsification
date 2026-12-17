import PinSurface

/-!
# Choosing a sample meeting both price bounds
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

def options (G : Host n) (d : ℕ) (Z : Finset (Fin n)) (s : ℕ) :=
  (layer n s).filter fun U => Disjoint U Z ∧ available G d (Z ∪ U)

def rich (G : Host n) (d : ℕ) (Z : Finset (Fin n)) (s : ℕ) :=
  (layer n s).card ≤ 4 * (options G d Z s).card

theorem option_size (h : U ∈ options G d Z s) :
    U.card = s ∧ Disjoint U Z ∧ available G d (Z ∪ U) :=
  ⟨(mem_powersetCard.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩

theorem two_bounds {a₁ a₂ : Finset (Fin n) → ℝ}
    (hs : s ≤ n) (ha : rich G d Z s) (hx : 0 < x) (hy : 0 < y)
    (h₁ : ∀ U, 0 ≤ a₁ U) (h₂ : ∀ U, 0 ≤ a₂ U)
    (hf : (∑ U ∈ layer n s, a₁ U) ≤ (layer n s).card * x / 8)
    (hg : (∑ U ∈ layer n s, a₂ U) ≤ (layer n s).card * y / 8) :
    ∃ U ∈ options G d Z s, a₁ U ≤ x ∧ a₂ U ≤ y := by
  let L := options G d Z s
  have hr : (layer n s).card ≤ 4 * L.card := ha
  have he : L.Nonempty := card_pos.mp (by have := layer_pos hs; omega)
  have hr' : ((layer n s).card:ℝ) ≤ 4 * L.card := by exact_mod_cast hr
  have ht : (∑ U ∈ L, (y*a₁ U + x*a₂ U)) ≤ ∑ _ ∈ L, x*y := by
    refine le_trans (b:=∑ U ∈ layer n s, (y*a₁ U + x*a₂ U))
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun U _ _ => add_nonneg (mul_nonneg hy.le (h₁ U)) (mul_nonneg hx.le (h₂ U)))) ?_
    rw [sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_const,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hf hy.le, mul_le_mul_of_nonneg_left hg hx.le,
      mul_le_mul_of_nonneg_right hr' (mul_pos hx hy).le]
  obtain ⟨U,hU,hu⟩ := exists_le_of_sum_le he ht
  refine ⟨U,hU,le_of_mul_le_mul_left ?_ hy,le_of_mul_le_mul_left ?_ hx⟩
  · linarith [mul_nonneg hx.le (h₂ U)]
  linarith [mul_nonneg hy.le (h₁ U)]

theorem zero_option (ha : rich G d Z 0) :
    available G d Z := by
  have := layer_pos (n:=n) (s:=0) (by omega)
  unfold rich at ha
  obtain ⟨U,hU⟩ := card_pos.mp (show 0 < (options G d Z 0).card by omega)
  obtain ⟨hc,_,hh⟩ := option_size hU
  simpa [card_eq_zero.mp hc] using hh

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
