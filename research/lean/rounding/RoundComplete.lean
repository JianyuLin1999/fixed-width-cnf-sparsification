import RoundDeletion

/-!
# Complete uniform families and the gap for small positive prices
-/
namespace Flagship.Containers.Routing.Rounding
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {q p : V → ℝ} {b : Finset V → ℝ} {f : V → V}

theorem lower (hp : Valid p) (hg : Covers G (powersetCard r W)) :
    (∑ v ∈ W, p v) ≤ (r-1:ℕ) + price p G := by
  have hw : ∀ S ∈ G, S ⊆ W := by
    intro S h
    obtain ⟨_,E,he,hs⟩ := hg.2 S h
    exact hs.trans (mem_powersetCard.mp he).1
  rw [←sample_card,←observed hw]
  have h₁ : mean W p (fun _ => ((r-1:ℕ):ℝ)) = (r-1:ℕ) := by
    rw [mean,←sum_mul,total,one_mul]
  rw [←h₁,←both]
  apply compare hp
  intro X hx
  obtain ⟨Y,hy,hh,hd⟩ := erase_tests hg X
  have hs : Y.card < r := by
    by_contra! h
    obtain ⟨E,he,hr⟩ := exists_subset_card_eq h
    exact hh E (mem_powersetCard.mpr ⟨he.trans (hy.trans (mem_powerset.mp hx)),hr⟩) he
  have h : X.card ≤ (r-1) + (within G X).card := by omega
  exact_mod_cast h

theorem pin_cover (hr : 0 < r) (he : E ∈ powersetCard r W) :
    1 ≤ full (pins W) (fun _ => (1:ℝ)/r) E := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
  unfold full pins
  rw [sum_image singleton_injective.injOn]
  simp only [singleton_subset_iff]
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,hc,nsmul_eq_mul,
    mul_one_div_cancel (by positivity)]

theorem pin_total (r : ℕ) (p : V → ℝ) (W : Finset V) :
    fractional (pins W) (fun _ => (1:ℝ)/r) p = (∑ v ∈ W, p v) / r := by
  unfold fractional pins
  rw [sum_image singleton_injective.injOn,sum_div]
  exact sum_congr rfl fun _ _ => by simp [product,div_eq_mul_inv,mul_comm]

end
end Flagship.Containers.Routing.Rounding
