import AnchorRange

/-!
# Verification of the two hypotheses of the permutation lemma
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

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

variable {ν : Fin n → Fin m} {ι : Fin m → Fin n} {u₀ : Fin m}
variable {Λ Γ : Finset (Host n)} {I : Finset (Ticket n m)}

theorem FeasibleAnchor.ran (ha : FeasibleAnchor H G X W e Δ m ω p)
    (hΛ : PaidList Λ W e H G (p/ω^6)) (hh : Coordinates W e ν ι)
    (z : Fin n) (u : Fin m) :
    bill (atRan u) (anchoredPile z W e ν H Λ) ≤ 1/8 := by
  have hp : 0 ≤ p/ω^6 := div_nonneg ha.pos.le (by positivity)
  let Q := fun C => remote W e C H (ι u)
  let f := fun C => bill (atRan u) (anchoredBlock z W e ν C H)
  have h₁ : (∑ C ∈ Λ with Q C, f C) ≤ 1/32 := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by exact_mod_cast ha.nonempty)
    rw [Finset.mul_sum]
    have ht (C) (h : C ∈ Λ.filter Q) : (n:ℝ)*f C ≤ rateCost (p/ω^6) C / 32 := by
      obtain ⟨hc,hr⟩ := mem_filter.mp h
      obtain ⟨h₀,hc,hg⟩ := hΛ.proper _ hc
      exact (ha.remote_cost hh hg hc h₀ z hr).trans (payAt_le hp Δ C)
    refine (sum_le_sum ht).trans ?_
    rw [←sum_div,mul_one_div]
    exact div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg
      (filter_subset ..) (fun _ _ _ => rateCost_nn hp _)).trans hΛ.total) (by norm_num)
  have h₂ : (∑ C ∈ Λ with ¬Q C, f C) ≤ 2/32 := by
    refine le_trans ?_ (hΛ.near_sum (o:=ι u) hp ha.start.inj ha.input ha.degree
      (filter_subset ..) (fun _ hc => (mem_filter.mp hc).2))
    refine sum_le_sum fun C hc => ?_
    obtain ⟨h₀,hc,hg⟩ := hΛ.proper _ (mem_filter.mp hc).1
    exact ha.cost hg hc h₀ z ν _
  refine (bill_over ..).trans ?_
  change (∑ C ∈ Λ, f C) ≤ _
  rw [←sum_filter_add_sum_filter_not Λ Q f]
  linarith

theorem FeasibleAnchor.light (ha : FeasibleAnchor H G X W e Δ m ω p)
    (hΛ : PaidList Λ W e H G (p/ω^6)) (hh : Coordinates W e ν ι) (z : Fin n) :
    Light Prod.fst Prod.snd (anchoredPile z W e ν H Λ) := by
  constructor
  · intro v
    convert ha.dom hΛ z v ν using 1
    unfold bill charge
    refine sum_congr rfl fun i _ => ?_
    by_cases h : v ∈ i.1 <;> simp [atDom,h]
  intro u
  convert ha.ran hΛ hh z u using 1
  unfold bill charge
  refine sum_congr rfl fun i _ => ?_
  by_cases h : u ∈ i.1.image i.2 <;> simp [atRan,h]

end
end Flagship.Containers.Routing.Universality.Pivot
