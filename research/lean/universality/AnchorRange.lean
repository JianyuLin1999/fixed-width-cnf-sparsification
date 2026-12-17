import AnchorActive

/-!
# Summing charges near anchors by the size of the forbidden graph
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

theorem PaidList.nearby (hΛ : PaidList Λ W e H G q) (hq : 0 ≤ q)
    (hi : Set.InjOn e W) (hh : H ⊆ pairs n) (hd : Deg H Δ)
    (hΓ : Γ ⊆ Λ) (hc : ∀ C ∈ Γ, ¬remote W e C H o) (hb : ∀ C ∈ Γ, C.card = k) :
    (∑ C ∈ Γ, rateCost q C) ≤ (2*(Δ:ℝ)+1)^(2*k) := by
  let T := W.filter fun v => e v ∈ reach H o (2*k)
  have h₁ (C) (h : C ∈ Γ) : rateCost q C ≤ ∑ v ∈ T, localRate q v C := by
    have h₀ := hc C h
    unfold remote at h₀
    push Not at h₀
    obtain ⟨v,hv,he⟩ := h₀
    rw [hb C h] at he
    have ht : v ∈ T := mem_filter.mpr ⟨(mem_inter.mp hv).2,he⟩
    refine le_trans ?_ (single_le_sum (fun v _ => localRate_nn hq v C) ht)
    rw [localRate,if_pos (mem_inter.mp hv).1]
  have h₂ (v : Fin n) (_ : v ∈ T) : (∑ C ∈ Γ, localRate q v C) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hΓ (fun _ _ _ => localRate_nn hq _ _)).trans (hΛ.localSum v)
  have h₃ : T.card ≤ (2*Δ+1)^(2*k) := by
    refine (card_le_card_of_injOn (s:=T) (t:=reach H o (2*k)) e (fun _ h => (mem_filter.mp h).2)
      (hi.mono (show (T : Set (Fin n)) ⊆ W from filter_subset ..))).trans (reach_card hh hd o _)
  refine (sum_le_sum h₁).trans ?_
  rw [sum_comm]
  refine (sum_le_sum h₂).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast h₃

theorem PaidList.near_sum (hΛ : PaidList Λ W e H G q) (hq : 0 ≤ q)
    (hi : Set.InjOn e W) (hh : H ⊆ pairs n) (hd : Deg H Δ)
    (hΓ : Γ ⊆ Λ) (hc : ∀ C ∈ Γ, ¬remote W e C H o) :
    (∑ C ∈ Γ, payAt q Δ C) ≤ 2/32 := by
  have hr (C) (h : C ∈ Γ) : C.card ∈ range ((pairs n).card+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (hΛ.proper _ (hΓ h)).2.1))
  have he (k : ℕ) (_ : k ∈ range ((pairs n).card+1)) :
      (∑ C ∈ Γ with C.card = k, payAt q Δ C) ≤ ((1:ℝ)/2)^k/32 := by
    let S := Γ.filter fun C => C.card = k
    have hs : S ⊆ Γ := filter_subset ..
    have hb (C) (h : C ∈ S) : C.card = k := (mem_filter.mp h).2
    have ht := hΛ.nearby hq hi hh hd (hs.trans hΓ) (fun _ h => hc _ (hs h)) hb
    have h₁ : (∑ C ∈ S, payAt q Δ C) = (∑ C ∈ S, rateCost q C) / (32*growthBase Δ^k) := by
      rw [sum_div];exact sum_congr rfl fun C h => by rw [payAt,hb C h]
    rw [h₁]
    have h₂ : 0 < growthBase Δ := lt_of_lt_of_le (by norm_num) (growthBase_ge Δ)
    refine (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ 32*growthBase Δ^k)).trans ?_
    rw [growthBase,mul_pow,←pow_mul,div_pow,one_pow]
    exact le_of_eq (by field_simp)
  rw [←sum_fiberwise_of_maps_to hr]
  refine (sum_le_sum he).trans ?_
  rw [←sum_div,geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1)]
  rw [show (1:ℝ)/2 - 1 = -(1/2) by norm_num,div_neg]
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) ((pairs n).card+1)]

end
end Flagship.Containers.Routing.Universality.Pivot
