import TwinRelabel

/-!
# A rare-set estimate using the ordinary fan bound on the original vertex set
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

namespace Hit

open OrderLaw
variable {R Q : Finset (Host n)}

namespace Twins
variable {π : Equiv.Perm (Fin n)}

theorem fresh_eq (hd : Disjoint S T) (hc : S.card = T.card) (Δ : ℕ) (p : ℝ) :
    fresh (block S) p (test Δ (S ∪ T) S) = fresh (block T) p (test Δ (S ∪ T) T) := by
  obtain ⟨π,hπ,hπ'⟩ := exchange hd hc
  funext G
  unfold fresh
  have eq := coin_push (Finset.map_injective π.toEmbedding) (block S) p
    (fun X => test Δ (S ∪ T) T (X ∪ G \ block T))
  rw [block_eq hπ] at eq
  refine Eq.trans ?_ eq.symm
  refine coin_match p fun X _ => congrArg mark (propext ?_)
  constructor
  · intro h w hw F hf
    rw [←hπ] at hw
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
    exact mt (copy_clique hπ hπ' hv (mem_powersetCard.mp hf).1 X G).mpr (h v hv F hf)
  intro h v hv F hf
  have hw : π v ∈ T := hπ ▸ mem_map_of_mem π.toEmbedding hv
  exact mt (copy_clique hπ hπ' hv (mem_powersetCard.mp hf).1 X G).mp (h _ hw F hf)

theorem selected (hp : 0 ≤ p) (hu : p ≤ 1) (hd : Disjoint S T) (hc : S.card = T.card)
    {f : Host n → ℝ} (hf : blind (block S) f) (hf' : ∀ X ⊆ pairs n, 0 ≤ f X ∧ f X ≤ 1)
    (Δ : ℕ) (ha : 0 ≤ a) :
    2 * a * (coin (pairs n) p fun X => f X * mark (S ⊆ unhit Δ X)) ≤
      coin (pairs n) p f + a^2 * coin (pairs n) p (shield complete (fans Δ (S ∪ T))) := by
  have h := twin_cost hp hu (block_sub S) (block_sub T) hf
    (fun X hx => mul_le_of_le_one_right (hf' X hx).1 (hf' X hx).2)
    (test_blind hd Δ) (fresh_eq hd hc Δ p) a
  simp_rw [tests] at h
  exact le_trans (mul_le_mul_of_nonneg_left
    (coin_mono hp hu fun X hx => mul_le_mul_of_nonneg_left (test_le S T Δ X) (hf' X hx).1)
    (by positivity)) h

end Twins

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
