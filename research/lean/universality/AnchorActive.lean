import AnchorBad

/-!
# Local and global budgets restricted to feasible constraints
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

def feasibleList (Λ : Finset (Host n)) (W : Finset (Fin n))
    (e : Fin n → Fin n) (H : Host n) :=
  Λ.filter fun C => (permits W e C H).Nonempty

structure PaidList (Λ : Finset (Host n)) (W : Finset (Fin n))
    (e : Fin n → Fin n) (H G : Host n) (q : ℝ) : Prop where
  proper : admissibleCover G Λ
  occurs : ∀ C ∈ Λ, (permits W e C H).Nonempty
  total : (∑ C ∈ Λ, rateCost q C) ≤ n
  localSum : ∀ v, (∑ C ∈ Λ, localRate q v C) ≤ 1

theorem trim_list (hq : 0 ≤ q) (hΛ : admissibleCover G Λ)
    (ht : Routing.bill q Λ ≤ n) (ha : Anchors H G (exceptional q Λ) W e ω p) :
    PaidList (feasibleList Λ W e H) W e H G q := by
  have hs : feasibleList Λ W e H ⊆ Λ := filter_subset ..
  refine ⟨fun _ h => hΛ _ (hs h),fun _ h => (mem_filter.mp h).2,?_,?_⟩
  · exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => rateCost_nn hq _)).trans
      ((rateCost_sum hq _).trans ht)
  intro v
  by_cases hv : v ∈ exceptional q Λ
  · have he (C) (h : C ∈ feasibleList Λ W e H) : localRate q v C = 0 := by
      obtain ⟨f,hf⟩ := (mem_filter.mp h).2
      have hd := ha.exclude (hΛ C (hs h)).2.2 hf
      exact if_neg (fun hx => disjoint_left.mp hd hx hv)
    rw [sum_eq_zero he];norm_num
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => localRate_nn hq _ _)).trans
    (le_of_not_ge fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩))

def anchoredPile (z : Fin n) (W : Finset (Fin n)) (e : Fin n → Fin n)
    (ν : Fin n → Fin m) (H : Host n) (Λ : Finset (Host n)) :=
  Λ.biUnion fun C => anchoredBlock z W e ν C H

theorem PaidList.support (hΛ : PaidList Λ W e H G q)
    (ha : Anchors H G X W e ω p) (z : Fin n) (ν : Fin n → Fin m)
    (i : Ticket n m) (hi : i ∈ anchoredPile z W e ν H Λ) :
    i.1.Nonempty ∧ i.1 ⊆ univ \ W := by
  obtain ⟨C,hc,h⟩ := mem_biUnion.mp hi
  obtain ⟨f,_,rfl⟩ := mem_image.mp h
  obtain ⟨f,hf⟩ := hΛ.occurs _ hc
  obtain ⟨h₀,_,hg⟩ := hΛ.proper _ hc
  exact ⟨ha.free h₀ hg hf,sdiff_subset_sdiff (subset_univ _) Subset.rfl⟩

theorem FeasibleAnchor.dom (ha : FeasibleAnchor H G X W e Δ m ω p)
    (hΛ : PaidList Λ W e H G (p/ω^6)) (z v : Fin n) (ν : Fin n → Fin m) :
    bill (atDom v) (anchoredPile z W e ν H Λ) ≤ 1/8 := by
  have hp : 0 ≤ p/ω^6 := div_nonneg ha.pos.le (by positivity)
  refine (bill_over ..).trans ?_
  have hh (C) (hc : C ∈ Λ) :
      bill (atDom v) (anchoredBlock z W e ν C H) ≤ localRate (p/ω^6) v C / 32 := by
    obtain ⟨h₀,hc,hg⟩ := hΛ.proper _ hc
    by_cases hv : v ∈ vertices C
    · rw [localRate,if_pos hv]
      exact (ha.cost hg hc h₀ z ν _).trans (payAt_le hp Δ C)
    have he (t) (h : t ∈ anchoredBlock z W e ν C H) : ¬atDom v t := by
      obtain ⟨f,_,rfl⟩ := mem_image.mp h
      exact fun h' => hv (mem_sdiff.mp h').1
    rw [bill,sum_eq_zero (fun t h => if_neg (he t h)),localRate,if_neg hv,zero_div]
  refine (sum_le_sum hh).trans ?_
  rw [←sum_div]
  linarith [hΛ.localSum v]

end
end Flagship.Containers.Routing.Universality.Pivot
