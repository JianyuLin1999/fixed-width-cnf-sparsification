import AnchorCharge

/-!
# Exceptional vertices of a cheap integral cover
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

open Fragments

def localRate (q : ℝ) (v : Fin n) (C : Host n) : ℝ :=
  if v ∈ vertices C then rateCost q C else 0

def exceptional (q : ℝ) (Λ : Finset (Host n)) :=
  univ.filter fun v => 1 ≤ ∑ C ∈ Λ, localRate q v C

def admissibleCover (G : Host n) (Λ : Finset (Host n)) : Prop :=
  ∀ C ∈ Λ, C.Nonempty ∧ C ⊆ pairs n ∧ Disjoint C G

theorem localRate_nn (hq : 0 ≤ q) (v : Fin n) (C : Host n) : 0 ≤ localRate q v C := by
  unfold localRate
  split
  · exact rateCost_nn hq _
  exact le_rfl

theorem localRate_total (hq : 0 ≤ q) (hc : C ⊆ pairs n) :
    (∑ v : Fin n, localRate q v C) ≤ q^C.card := by
  unfold localRate rateCost
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
    div_pow,←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (q^_)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht : 2*C.card < 2^(2*C.card) := Nat.lt_two_pow_self
  rw [pow_mul] at ht
  exact_mod_cast (vertex_bound hc).trans ht.le

theorem exceptional_small (hq : 0 ≤ q) (hΛ : Valid Λ) :
    ((exceptional q Λ).card:ℝ) ≤ Routing.bill q Λ := by
  have he (v) (h : v ∈ exceptional q Λ) : 1 ≤ ∑ C ∈ Λ, localRate q v C := (mem_filter.mp h).2
  have h := (sum_le_sum he).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun v _ _ => sum_nonneg (fun C _ => localRate_nn hq v C)))
  rw [sum_const,nsmul_eq_mul,mul_one,sum_comm] at h
  refine h.trans ?_
  unfold Routing.bill Fragments.price
  simp only [prod_const]
  exact sum_le_sum fun C h => localRate_total hq (hΛ C h).2

theorem cover_admissible (hh : H ⊆ pairs n)
    (h : Covers Λ (rest (copies H) G)) : admissibleCover G Λ := by
  intro C hc
  obtain ⟨he,E,hE,hc⟩ := h.2 C hc
  obtain ⟨J,hJ,rfl⟩ := mem_image.mp hE
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hJ
  refine ⟨he,hc.trans (sdiff_subset.trans ?_),disjoint_left.mpr fun _ he hg => (mem_sdiff.mp
    (hc he)).2 hg⟩
  intro F hf
  obtain ⟨E,he,rfl⟩ := mem_image.mp hf
  exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,(mem_powersetCard.mp (hh he)).2]⟩

theorem rateCost_sum (hq : 0 ≤ q) (Λ : Finset (Host n)) :
    (∑ C ∈ Λ, rateCost q C) ≤ Routing.bill q Λ := by
  unfold Routing.bill Fragments.price
  simp only [prod_const]
  exact sum_le_sum fun _ _ => pow_le_pow_left₀ (by positivity : 0 ≤ q/4) (by linarith : q/4 ≤ q) _

end
end Flagship.Containers.Routing.Universality.Pivot
