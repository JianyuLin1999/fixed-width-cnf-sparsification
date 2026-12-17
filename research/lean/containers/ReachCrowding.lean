import ReachVolume

/-!
# A neighborhood bound on the overlap sum
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

open Universality.Pivot
namespace Reach



theorem crowding (hp : 0 ≤ p) (hh : 1 ≤ h) (hn : Near A L)
    (hs : L * p ≤ F.card * h) (ha : ∀ E ∈ A, E.card = F.card) :
    boost id A F p ≤ (16*h)^F.card := by
  let f := fun E : Finset V => p^(E \ F).card
  have hi : boost id A F p ≤ ∑ v ∈ F, ∑ E ∈ A with v ∈ E, f E := by
    simp only [sum_filter]
    rw [sum_comm]
    unfold boost neighbors
    rw [sum_filter]
    refine sum_le_sum fun E _ => ?_
    split
    · next h =>
        obtain ⟨v,hv⟩ := h
        obtain ⟨he,hf⟩ := mem_inter.mp hv
        refine le_trans ?_ (single_le_sum (f:=fun v => if v ∈ E then f E else 0)
          (fun i _ => by unfold f;split <;> positivity) hf)
        rw [if_pos (show v ∈ E from he)]
        exact le_rfl
    exact sum_nonneg (fun i _ => by unfold f;split <;> positivity)
  refine hi.trans ((sum_le_sum (g:=fun _ => (8*h)^F.card) fun v _ => ?_).trans ?_)
  · obtain ⟨U,hu,h⟩ := hn v
    exact volume_bound hp hh
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hp).trans hs)
      (fun E he => ⟨h E (mem_filter.mp he).1 (mem_filter.mp he).2,
        ha E (mem_filter.mp he).1⟩)
  rw [sum_const,nsmul_eq_mul]
  have h₂ : (F.card:ℝ) ≤ 2^F.card := by exact_mod_cast (Nat.lt_two_pow_self (n:=F.card)).le
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq ?_
  rw [←mul_pow]
  ring

theorem near_pack (ht : 0 ≤ t) (hx : Legal H X) (hh : 1 ≤ h)
    (hn : Near A L) (hs : L * chance t ≤ k * h)
    (ha : ∀ F ∈ A, F ⊆ W ∧ F.card = k)
    (hc : ∀ F ∈ A, Z H W t (X ∪ F) ≤ 1/8 * Z H W t X) :
    A.card * chance t^k ≤ 16*(16*h)^k*D H W t X := by
  refine packing ht hx (one_le_pow₀ (by linarith)) ha hc fun F hf B hb => ?_
  have hn' : Near B L := hn.down fun E he => ⟨E,hb he,Subset.rfl⟩
  rw [←(ha F hf).2] at hs ⊢
  exact crowding (chance_nn ht) hh hn' hs fun E he =>
    (ha E (hb he)).2.trans (ha F hf).2.symm


end Reach
end Sprinkle

end
end Flagship.Containers.Routing
