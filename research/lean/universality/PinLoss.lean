import RatioSquare
import PinReady
import PivotSmall

/-!
# A simultaneous bound after withholding the first set of edges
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

variable {o₀ v₀ : Fin n} {R Q : Finset (Fin n → Fin n)} {𝒜 : Host n}

variable {τ : Fin n → Fin n}

theorem spread (hj : 4 ≤ j) (hn : (pairs n).card ≤ 2^j)
    (hq : 0 < q) (hp : 4096 * (j:ℝ)^2 * q ≤ p) (hp' : p ≤ 1)
    (h : ∀ J : Host m, J ⊆ pairs m → Deg J Δ → One J ρ →
      Heavy q m (rest (admitted G d J) G₀)) :
    (coin (pairs n) p (fun Y => lossAt G d Δ ρ m (G₀ ∪ Y))) ≤
      (family m Δ (fun J => One J ρ)).card * Real.exp (-(p*m/(4*q))) := by
  let L := family m Δ (fun J => One J ρ)
  have hp₀ : 0 ≤ p := le_trans (by positivity) hp
  rw [loss_eq]
  refine (coin_mono hp₀ hp' (fun Y _ => miss_bound L (admitted G d) G₀ Y)).trans ?_
  rw [coin_sum L (pairs n) p (fun J Y => okay (rest (admitted G d J) G₀) Y)]
  refine (sum_le_sum (g:=fun _ => Real.exp (-(p*m/(4*q)))) ?_).trans_eq (by simp [L])
  intro J hJ
  obtain ⟨hJ,hΔ,hρ⟩ := mem_filter.mp hJ
  refine RatioBound.fourth (by omega) hn ?_ hq hp hp' (h _ (mem_powerset.mp hJ) hΔ hρ)
  intro F hf
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  exact sdiff_subset.trans (mem_powerset.mp (mem_filter.mp he).1)

theorem short_loss (hp : Controls n K d Δ D b ρ α η)
    (hx : 0 < m) (hm : m+t*d=n) (hm' : 2*m ≤ n)
    (hs : ∀ J : Host m, J ⊆ pairs m → Deg J Δ → One J ρ → ready J G G₀ K d b (α+4*η))
    (hd : ((Δ+1:ℕ):ℝ) ≤ factor (η/6) n)
    (hj : 32*Universality.scale n ≤ factor (η/6) n ^ 2)
    (hr : rate n (α+η) ≤ 1) :
    (coin (pairs n) (rate n (α+η)) (fun Y => lossAt G d Δ ρ m (G₀ ∪ Y))) ≤
      room (Universality.scale n) := by
  have hn : 0 < n := by omega
  have hj' : 4 ≤ Universality.scale n := by unfold Universality.scale;omega
  have h : 0 < factor (η/6) n := by unfold factor;positivity
  have hs' := scale_q h hj (rate_pos hn (α+η)).le
  rw [←speed_ratio hn] at hs'
  refine (spread hj' (scale_pairs n) (rate_pos hn (α+2*η)) hs' hr
    (fun J hJ hD hO => integral hp hn hm hm' hJ hD hO (hs J hJ hD hO))).trans ?_
  rw [speed_ratio hn]
  have hk := (pair_count m).trans ((Nat.pow_le_pow_left
    (by omega : m ≤ n) 2).trans (scale_square n))
  exact uniform_bound hx hj' (rate_pos hn _) hk hd hj _

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
