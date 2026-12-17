import PivotTickets

/-!
# The two local estimates for one forbidden graph
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

variable {z₀ t₀ : Fin m} {I I' : Finset (Ticket n m)} {L : Finset (Host n)}


def scale (Δ : ℕ) : ℝ := 8*(2*(Δ:ℝ)+1)

def tariff (m Δ k v : ℕ) : ℝ := (scale Δ / m)^v * (m:ℝ)^k

def load (m Δ : ℕ) (C : Host n) : ℝ := tariff m Δ (parts C) (vertices C).card

theorem scale_pos (Δ : ℕ) : 0 < scale Δ := by unfold scale; positivity
theorem load_nn (m Δ : ℕ) (C : Host n) : 0 ≤ load m Δ C := by
  have := scale_pos Δ
  unfold load tariff
  positivity

theorem price_card (m Δ k v : ℕ) :
    countCap m Δ k v * fee m v = tariff m Δ k v := by
  unfold countCap tariff fee scale
  push_cast
  rw [show (8 * (2 * (Δ:ℝ) + 1)) / m = (2*Δ+1) * (8/m:ℝ) by ring,mul_pow]
  ring

theorem Parts.dom (hp : Parts C k) (z : Fin m) (v : Fin n) (hc : C ⊆ pairs n)
    (hj : J ⊆ pairs m) (hd : Deg J Δ) :
    bill (atDom v) (block z J C) ≤
      if v ∈ vertices C then tariff m Δ k (vertices C).card else 0 := by
  rw [block_at,← price_card]
  by_cases hv : v ∈ vertices C
  · rw [if_pos hv]
    have h := hp.photos_le z hc hj hd
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_filter_le ..).trans h))
      (by unfold fee;positivity)
  simp [atDom,hv]

theorem Parts.ran (hp : Parts C k) (z a : Fin m) (hc : C ⊆ pairs n)
    (hj : J ⊆ pairs m) (hd : Deg J Δ) :
    m * bill (atRan a) (block z J C) ≤
      (vertices C).card * tariff m Δ k (vertices C).card := by
  rw [block_at,← price_card,←mul_assoc,←mul_assoc]
  have hh := hp.image_le z a hc hj hd
  apply mul_le_mul_of_nonneg_right _ (by unfold fee;positivity)
  rw [← Nat.cast_mul,← Nat.cast_mul]
  rw [Nat.cast_le]
  convert hh using 3
  ext f
  simp [atRan]

end
end Flagship.Containers.Routing.Universality.Pivot
