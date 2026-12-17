import PivotPower

/-!
# The expected price of one forbidden subgraph
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {z₀ t₀ : Fin m} {I I' : Finset (Ticket n m)} {L : Finset (Host n)}


theorem price_sample (hn : 0 < n) (hm : 0 < m)
    (hh : C.Nonempty) (hc : C ⊆ pairs n) (D Δ : ℕ) :
    price m Δ C * (2^(vertices C).card * ((m:ℝ)/n)^need D C) ≤
      overhead Δ ^ C.card / (n:ℝ)^need D C := by
  let v := (vertices C).card
  let w := need D C
  have ha : load m Δ C * ((m:ℝ)/n)^w ≤ scale Δ ^ v / (n:ℝ)^w :=
    tariff_sample hm hn (need_upper hh hc D) Δ
  calc
    _ = ((v:ℝ)+1) * 2^v * (load m Δ C * ((m:ℝ)/n)^w) := by
      unfold price
      change ((v:ℝ)+1) * load m Δ C * (2^v * ((m:ℝ)/n)^w) = _
      ring
    _ ≤ ((v:ℝ)+1) * 2^v * (scale Δ ^ v / (n:ℝ)^w) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (overhead_bound (vertex_bound hc) Δ) (by positivity)

theorem mean_price (hn : 0 < n) (hm : 0 < m) (hs : s ≤ m) (hd : 0 < D)
    (he : 2 ≤ (D:ℝ)*η) (hr : 0 < ρ) (hk : 1/ρ = α+4*η)
    (hu : u ≤ 1) (hx : overhead Δ * rate n η ≤ u)
    (hh : C.Nonempty) (hc : C ⊆ pairs n) (ho : One C ρ) :
    (∑ U ∈ layer n s, if eligible D U C then price m Δ C else 0) ≤
      (layer n s).card * u * rate n (α+2*η)^C.card := by
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (occasions_bound hn hs hd C) (price_nn m Δ C)).trans ?_
  rw [mul_assoc (↑(layer n s).card : ℝ) u]
  have h := (price_sample hn hm hh hc D Δ).trans
    (pay hn (card_pos.mpr hh) (need_lower hd he hr hk hh hc ho) hu hx)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

end
end Flagship.Containers.Routing.Universality.Pivot
