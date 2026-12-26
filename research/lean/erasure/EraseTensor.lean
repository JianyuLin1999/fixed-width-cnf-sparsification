import EraseHolder

/-!
# A power-to-log comparison for the full thinning kernel
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem power_avg (hh : Good W h) (hb : 0 < β) (hb' : β < 1) (hs : 0 < s) (hs' : s ≤ 1/2)
    (ht : t = s * exp (-z)) (ht' : t ≤ 1/2) :
    avg W β (fun Y => exp (z*log (avg Y s h))) ≤
      exp (z*avg W β (fun Y => log (avg Y t h))) := by
  classical
  have ht₀ : 0 ≤ t := ht ▸ mul_nonneg hs.le (exp_pos _).le
  have ht₁ : t ≤ 1 := by linarith
  have hs₁ : s < 1 := by linarith
  induction W using Finset.induction_on generalizing h with
  | empty => simp
  | @insert i W hi ih =>
    let h₁ := fun X => h (insert i X)
    let h₂ := fun X => (1-t)*h X+t*h₁ X
    have h₀ := hh.restrict (subset_insert i W)
    have he : (avg W β fun Y => log (avg (insert i Y) t h)) =
        avg W β (fun Y => log (avg Y t h₂)) := by
      refine avg_congr (fun Y hy => ?_) _
      simp only [h₂,h₁]
      rw [avg_insert (show i ∉ Y from fun hc => hi (hy hc)),avg_lin]
    rw [avg_insert hi,avg_insert hi,he,mul_add,mul_left_comm z (1-β),mul_left_comm z β,
      ←avg_lin]
    refine le_trans ?_ (exp_holder (f:=fun Y => z*log (avg Y s h))
      (g:=fun Y => z*log (avg Y s h₂)) hb.le hb'.le hb.le hb'.le
      (ih h₀) (ih (hh.branch ht₀ ht₁)))
    apply avg_le hb.le hb'.le
    intro Y hy
    have hn : i ∉ Y := fun hc => hi (hy hc)
    have hx : 0 < avg Y s h := avg_pos hs hs₁ (h₀.restrict hy).1
    have hy' : 0 < avg Y s h₁ :=
      avg_pos hs hs₁ (fun X hX => hh.1 _ (insert_subset_insert i (hX.trans hy)))
    have hl : avg Y s h₁ ≤ avg Y s h := avg_le hs.le hs₁.le fun X hX =>
      hh.2 X (insert i X) (subset_insert i X) (insert_subset_insert i (hX.trans hy))
    rw [avg_insert hn,show avg Y s h₂ = (1-t)*avg Y s h+t*avg Y s h₁ from
      avg_lin _ _ _ _ _ _]
    exact power_bit hb.le hs.le hs' ht ht' hx hy' hl

end
end Flagship.Containers.Routing.Erasure
