import PinChance

/-!
# Cancellation of the free sample size in the rooted charge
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

def magnify (K Δ : ℕ) := (K+1)*(2*Δ+1)

def charge (m r Δ : ℕ) (Z : Finset (Fin n)) (C : Host n) :=
  (countCap m Δ (freeParts C Z) (vertices C).card:ℝ) * fee r (loose C Z).card

theorem charge_nn (m r Δ : ℕ) (Z : Finset (Fin n)) (C : Host n) :
    0 ≤ charge m r Δ Z C := by unfold charge fee; positivity

theorem tariff_bound (hm : m ≤ (K+1)*r) (hc : c ≤ j) (hj : j ≤ i) (Δ : ℕ) :
    (countCap m Δ c i:ℝ) * fee r j ≤
      (magnify K Δ:ℝ)^i * tariff r 0 c j := by
  have h : countCap m Δ c i ≤ magnify K Δ ^ i * countCap r 0 c j := by
    unfold countCap magnify
    simp only [mul_pow,mul_zero,zero_add,one_pow,mul_one]
    calc
      _ ≤ ((K+1)*r)^c * (2*Δ+1)^i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm c)
      _ = (K+1)^c * (2*Δ+1)^i * r^c := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by omega) (hc.trans hj)))
  rw [←price_card,←mul_assoc,←Nat.cast_pow,←Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by unfold fee; positivity)

theorem inflate (hj : j ≤ i) (hh : i ≤ 2*h) (M : ℕ) :
    (M:ℝ)^i * 2^j * scale 0 ^ j ≤ overhead M ^ h := by
  have ha : (2:ℝ)^j ≤ 2^i := pow_le_pow_right₀ (by norm_num) hj
  have hb : scale 0 ^ j ≤ scale 0 ^ i := pow_le_pow_right₀ (by norm_num [scale]) hj
  have hc : (M:ℝ) * scale 0 ≤ scale M := by
    unfold scale; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) M]
  have hs := scale_pos 0
  calc
    _ ≤ (M:ℝ)^i * 2^i * scale 0 ^ i := by gcongr
    _ = 2^i * ((M:ℝ)*scale 0)^i := by rw [mul_pow]; ring
    _ ≤ ((i:ℝ)+1) * 2^i * scale M ^ i := by
      rw [mul_assoc]
      refine le_trans ?_ (le_mul_of_one_le_left
        (by have := scale_pos M; positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) i]))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) (by positivity)
    _ ≤ _ := overhead_bound hh M

theorem cancellation (hn : 0 < n) (hr : 0 < r) (hm : m ≤ (K+1)*r)
    (hh : C.Nonempty) (hc : C ⊆ pairs n) (Z : Finset (Fin n)) (D Δ : ℕ) :
    charge m r Δ Z C * (2^(loose C Z).card * ((r:ℝ)/n)^request Z D C) ≤
      overhead (magnify K Δ) ^ C.card / (n:ℝ)^request Z D C := by
  let i := (vertices C).card
  let j := (loose C Z).card
  let w := request Z D C
  let M := magnify K Δ
  let c := freeParts C Z
  have hj : j ≤ i := card_le_card sdiff_subset
  have hu := request_upper hh hc D Z
  have h : charge m r Δ Z C ≤ (M:ℝ)^i * tariff r 0 c j :=
    tariff_bound hm (budget hh hc Z).bound hj Δ
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [show (M:ℝ)^i * tariff r 0 c j * (2^j * ((r:ℝ)/n)^w) =
    (M:ℝ)^i * 2^j * (tariff r 0 c j * ((r:ℝ)/n)^w) by ring]
  refine (mul_le_mul_of_nonneg_left (tariff_sample hr hn hu 0) (by positivity)).trans ?_
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (inflate hj (vertex_bound hc) M) (by positivity)

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
