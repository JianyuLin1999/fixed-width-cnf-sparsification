import StaticInflation

/-!
# An integral price estimate with two tunable intensities
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {J : V → Graph V} {h₀ : ℝ} {c : ℝ}

theorem pressure_price (hk : 0 < k) (hr : ranked H W r)
    (hR : r ≤ 2^k) (hq : 0 < q) (ha : 4096*k*q ≤ a) (hj : Points W H J) :
    ∃ G, Covers G H ∧ chance k * bill q G ≤ q * pressure W a J := by
  have hp : 0 < 4096*k*q := by positivity
  obtain ⟨G,hg,hh⟩ := point_cover hk hr hR hq.le ha hj
  rw [pressure_cost a hj,mul_comm (chance k),mul_assoc,mul_left_comm q] at hh
  exact ⟨G,hg,le_of_mul_le_mul_left hh (chance_pos (hp.trans_le ha))⟩

theorem precision_price (h : Static H W J b) (hb : 0 ≤ b)
    (hk : 0 < k) (hr : ranked H W r) (hR : r ≤ 2^k)
    (hq : 0 < q) (ha : 4096*k*q ≤ a) (ht : a ≤ t)
    (hd : 0 ≤ d) (hd' : b * chance a ≤ d * chance t)
    (hc : 0 ≤ c) (hu : (c+1)*t = u) :
    ∃ G, Covers G H ∧ c * chance t * chance k * bill q G ≤ (1+d) * q * loss (odds u) H W := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hn := (hp.trans_le ht).le
  have hr' : Based H W := fun E he => ⟨(hr E he).1,(hr E he).2.1⟩
  obtain ⟨G,hg,hh⟩ := pressure_price hk hr hR hq ha h.1
  have hm := pressure_inflation h hb hr' hp ht hd'
  have hK := scaled_loss hn hc hr'
  rw [hu] at hK
  have hch := chance_nn hn
  refine ⟨G,hg,?_⟩
  calc
    _ = c * chance t * (chance k * bill q G) := by ring
    _ ≤ c * chance t * (q * pressure W a J) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = c*q*(chance t * pressure W a J) := by ring
    _ ≤ c*q*((1+d)*law W t (edits H)) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (1+d)*q*(c*law W t (edits H)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hK (by positivity)



end
end Flagship.Containers.Routing
