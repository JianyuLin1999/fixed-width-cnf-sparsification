import PivotInter

/-!
# Uniform control of the conditional cost of one extra clique
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}


def overlapsBounded (n d : ℕ) (p x : ℝ) : Prop :=
  ∀ i : ℕ, 2 ≤ i → i < d →
    (n:ℝ)^(d-i) * p^(d.choose 2 - i.choose 2) ≤ x

theorem boost_le (hp : 0 ≤ p) (hx : 0 ≤ x)
    (hs : H ⊆ layer n d) (ht : T.card = d) (hne : T ∉ H)
    (hb : overlapsBounded n d p x) :
    boost complete H (complete T) p ≤ (2:ℝ)^d * x := by
  let L := neighbors complete H (complete T)
  have h₁ : L ⊆ layer n d := (filter_subset ..).trans hs
  have ha (S : Finset (Fin n)) (hS : S ∈ L) : S ∩ T ∈ overlaps d T := by
    obtain ⟨h,h'⟩ := mem_filter.mp hS
    have hu : S ≠ T := fun he => hne (he ▸ h)
    exact mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
      overlap_range (mem_powersetCard.mp (hs h)).2 ht hu h'⟩
  unfold boost
  rw [←sum_fiberwise_of_maps_to (g:=fun S => S ∩ T) ha]
  refine (sum_le_sum (g:=fun _ => x) ?_).trans ?_
  · intro U hu
    obtain ⟨_,hl,hk⟩ := mem_filter.mp hu
    have he (S) (hS : S ∈ L.filter (fun S => S ∩ T = U)) :
        p^(complete S \ complete T).card = p^(d.choose 2 - U.card.choose 2) := by
      rw [complete_loss (mem_powersetCard.mp (h₁ (mem_filter.mp hS).1)).2 (mem_filter.mp hS).2]
    rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast overlap_count hk h₁ T)
      (by positivity)).trans (hb _ hl hk)
  rw [sum_const,nsmul_eq_mul]
  have hc : (overlaps d T).card ≤ 2^d := (card_filter_le ..).trans_eq (by rw [card_powerset,ht])
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hx

end
end Flagship.Containers.Routing.Universality.Pivot
