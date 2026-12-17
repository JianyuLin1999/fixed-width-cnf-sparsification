import PinControls

/-!
# Separate averages for free and prescribed components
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

theorem free_mean (hp : Controls n K d Δ D b ρ α η)
    (hn : 0 < n) (hr : 0 < r) (hm : m ≤ (K+1)*r) (hs : s ≤ r)
    (hl : Valid Λ) (ho : ∀ C ∈ Λ, One C ρ)
    (hc : Routing.bill (rate n (α+2*η)) Λ ≤ m) :
    (∑ U ∈ layer n s, total r Δ (trial D U Λ)) ≤
      (layer n s).card * (Pivot.budget b d*r)/8 := by
  have hu := (budget_pos hp.space hp.size).le
  have hh := half_budget hp.space hp.size
  have he : 2 ≤ (D:ℝ)*(7*η) := by linarith [hp.spare]
  have hg : 1/ρ = (α-12*η)+4*(7*η) := by linarith [hp.gap]
  obtain ⟨hu',hv,_⟩ := discount_ok hu hh K
  have h := average_bill hn hr hs hp.depth he hp.density hg hu' hp.saving hl ho
  rw [show α-12*η+2*(7*η)=α+2*η by ring] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hc (mul_nonneg (Nat.cast_nonneg _) hv)).trans
    (discount_mul hu hh hm _))

theorem fixed_mean (hp : Controls n K d Δ D b ρ α η)
    (hn : 0 < n) (hr : 0 < r) (hm : m ≤ (K+1)*r) (hs : s ≤ r)
    (hz : Z.card ≤ K) (hl : Valid Λ) (ho : ∀ C ∈ Λ, locked C Z (α+4*η))
    (hc : Routing.bill (rate n (α+2*η+η/2)) Λ ≤ Z.card) :
    (∑ U ∈ layer n s, tally m r Δ Z (chosen Z D U Λ)) ≤
      (layer n s).card * (1/64) / 8 := by
  have hu : (0:ℝ) ≤ 1/64 := by norm_num
  have hh : (1:ℝ)/64/2 ≤ 1 := by norm_num
  obtain ⟨hu',hv,_⟩ := discount_ok hu hh K
  have h := average hn hr hm hs hp.depth hp.spare hu' hp.tight hl ho
  have hz' : Z.card ≤ (K+1)*1 := by omega
  apply h.trans
  refine (mul_le_mul_of_nonneg_left hc (mul_nonneg (Nat.cast_nonneg _) hv)).trans ?_
  simpa only [Nat.cast_one,mul_one] using discount_mul hu hh hz' (layer n s).card

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
