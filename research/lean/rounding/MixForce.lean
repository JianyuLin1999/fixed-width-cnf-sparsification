import MixVotes

/-!
# Each witness containing the forced vertex loses less than one unit of weight
-/
namespace Flagship.Containers.Routing.Rounding.Mixture
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W U X Y S F E : Finset V} {v₀ : V}
variable {a : I → ℝ} {p q : V → ℝ} {b c t s x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {D : Finset V → Prop} {A : I → Finset V → Prop} {B : Finset I} {v : V}

theorem paid.restrict (hc : paid (insert v W) J a A D) : paid W J a A D := by
  intro X hx
  exact hc X (hx.trans (subset_insert _ _))

theorem paid.force (hc : paid (insert v W) J a A D)
    (ha : ∀ i ∈ J, 0 ≤ a i) (hd : ∀ i ∈ J, down (A i))
    (hb : B ⊆ J) (hl : (∑ i ∈ B, a i) < 1)
    (hp : ∀ i ∈ J, shift A v B i ∅) :
    paid W J a (shift A v B) (fun X => D (insert v X)) := by
  intro X hx hn
  obtain ⟨E,he,he₀,hm⟩ := hc (insert v X) (insert_subset_insert v hx) hn
  by_cases hv : v ∈ E
  · have hs : E.erase v ⊆ X := by
      intro x hh
      exact (mem_insert.mp (he (mem_of_mem_erase hh))).resolve_left (ne_of_mem_erase hh)
    have hw := votes_drop ha hb v A (E.erase v)
    rw [insert_erase hv] at hw
    have h₁ : ((E.erase v).card : ℝ) + 1 = E.card := by
      exact_mod_cast card_erase_add_one hv
    have h₂ : ((E.erase v).card:ℝ) < votes J a (shift A v B) (E.erase v) := by linarith
    refine ⟨_,hs,?_,h₂.le⟩
    by_contra! he'
    rw [he',card_empty,Nat.cast_zero,votes,sum_eq_zero (fun i hi => if_pos (hp i hi))] at h₂
    exact lt_irrefl _ h₂
  exact ⟨E,fun i hi => (mem_insert.mp (he hi)).resolve_left (fun h => hv (h ▸ hi)),
    he₀,hm.trans (votes_add ha hd _ _ _)⟩

end
end Flagship.Containers.Routing.Rounding.Mixture
