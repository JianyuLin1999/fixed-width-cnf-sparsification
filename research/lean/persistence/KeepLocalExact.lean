import KeepFraction

/-!
# Equality requires either no available pair or one legal simultaneous exchange
-/
namespace Flagship.Containers.Routing.Persistence
open Finset Function Fragments Shadow Pivotal
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b : Finset V → ℝ} {f : V → V}

def extendible (H : Graph V) (W Y : Finset V) (u : V) :=
  (∃ P ∈ (available H W Y u).powersetCard 2, allows H Y u P) →
    allows H Y u (available H W Y u)

theorem extensions (he : extendible H W Y u) (q : V → ℝ) :
    sumAt H W Y q u = pairAt H W Y q u := by
  rw [pairAt_eq]
  refine sum_congr rfl fun R hr => congrArg (product q R * ·) ?_
  split
  next hh => exact (full_fraction hh.2 hh.1).symm
  next hn =>
    have hh (P : Finset V) (hp : P ∈ R.powersetCard 2) : ¬allows H Y u P := by
      intro ha
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
      have ht : P ∈ (available H W Y u).powersetCard 2 :=
        mem_powersetCard.mpr ⟨hs.trans (mem_powerset.mp hr),hc⟩
      exact hn ⟨hc.ge.trans (card_le_card hs),allows_sub (he ⟨P,ht,ha⟩) (mem_powerset.mp hr)⟩
    rw [fraction,sum_eq_zero (fun P hp => if_neg (hh P hp)),zero_div]

theorem local_iff (hq : ∀ v, 0 < q v) :
    sumAt H W Y q u = pairAt H W Y q u ↔ extendible H W Y u := by
  refine ⟨?_,fun h => extensions h q⟩
  rintro h ⟨P,hp,ha⟩
  by_contra hn
  apply h.not_lt
  rw [pairAt_eq]
  refine sum_lt_sum (fun R _ => mul_le_mul_of_nonneg_left (local_order ..)
    (Rounding.product_nn (fun v => (hq v).le) R))
    ⟨available H W Y u,mem_powerset.mpr (Subset.refl _),?_⟩
  apply mul_lt_mul_of_pos_left _ (prod_pos fun v _ => hq v)
  rw [if_neg (fun ht => hn ht.2),fraction]
  apply div_pos
  · have hh : 0 < (if allows H Y u P then (1:ℝ) else 0) := by simp [ha]
    exact hh.trans_le (single_le_sum (f := fun R => if allows H Y u R then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) hp)
  have hl := (mem_powersetCard.mp hp).2.ge.trans (card_le_card (mem_powersetCard.mp hp).1)
  exact_mod_cast Nat.choose_pos hl

end
end Flagship.Containers.Routing.Persistence
