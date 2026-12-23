import BlockNecessary
import BlockFresh

/-!
# Independent choices of a new literal preserve primeness
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

namespace Stability

variable {L K : Graph (Lit V)} {P₀ Q₀ E₀ F₀ R₀ : Finset (Lit V)} {l₀ : Lit V}

theorem grow (hc : ∀ E ∈ L, coherent E) (he : coherent E₀)
    (ha : ∀ F ∈ L, apartVars E₀ F) (hw : E₀ ⊆ literals W)
    (hr : R₀ ∈ primes L W) (hl : l₀ ∈ E₀) :
    insert l₀ R₀ ∈ primes (insert E₀ L) W := by
  obtain ⟨hs,hm⟩ := mem_filter.mp hr
  obtain ⟨hR,ht⟩ := (prime_iff hc).mp hm
  have hh : ∀ E ∈ insert E₀ L, coherent E := by
    intro E h
    rcases mem_insert.mp h with rfl|h'
    · exact he
    exact hc _ h'
  exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (hw hl) (mem_powerset.mp hs)),
    (prime_iff hh).mpr ⟨new_coherent (fresh ht ha) hR hl,new_minimal ht ha hl⟩⟩

theorem different (hc : ∀ E ∈ L, coherent E) (ha : ∀ F ∈ L, apartVars E₀ F) (W : Finset V) :
    Set.InjOn (fun x : Lit V × Finset (Lit V) => insert x.1 x.2)
      ↑(E₀ ×ˢ primes L W) := by
  rintro ⟨l,P⟩ hl ⟨m,Q⟩ hm he
  obtain ⟨hl,hP⟩ := mem_product.mp hl
  obtain ⟨hm,hQ⟩ := mem_product.mp hm
  have hp := fresh ((prime_ready hc W _ hP).2) ha
  have hq := fresh ((prime_ready hc W _ hQ).2) ha
  change insert l P = insert m Q at he
  have h : l ∈ insert m Q := he ▸ mem_insert_self ..
  obtain rfl := (mem_insert.mp h).resolve_right fun h => hq _ hl _ h rfl
  have hp' : l ∉ P := fun h => hp _ hl _ h rfl
  have hq' : l ∉ Q := fun h => hq _ hl _ h rfl
  have hs := congrArg (fun A => A.erase l) he
  simp only [erase_insert hp',erase_insert hq'] at hs
  exact Prod.ext rfl hs

theorem choices (hc : ∀ E ∈ L, coherent E) (he : coherent E₀)
    (ha : ∀ F ∈ L, apartVars E₀ F) (hw : E₀ ⊆ literals W) (hk : E₀.card = k) :
    (1-(1/2:ℝ)^k) * primeWeight k L W ≤ primeWeight k (insert E₀ L) W := by
  let g (x : Lit V × Finset (Lit V)) := insert x.1 x.2
  have hs : (E₀ ×ˢ primes L W).image g ⊆ primes (insert E₀ L) W := by
    intro R hr
    obtain ⟨⟨l,S⟩,h,rfl⟩ := mem_image.mp hr
    exact grow hc he ha hw (mem_product.mp h).2 (mem_product.mp h).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f:=fun R => scalar k ^ R.card) hs fun _ _ _ => pow_nonneg (nn k) _)
  rw [sum_image (different hc ha W),sum_product,←by_size,primeWeight,mul_assoc]
  rw [show (k:ℝ) * (scalar k * (∑ R ∈ primes L W, scalar k ^ R.card)) =
      ∑ _ ∈ E₀, scalar k * (∑ R ∈ primes L W, scalar k ^ R.card) by rw [sum_const,nsmul_eq_mul,hk]]
  refine sum_le_sum fun l hl => ?_
  rw [mul_sum]
  refine sum_le_sum fun R hr => le_of_eq ?_
  have hx : l ∉ R := fun h => fresh (prime_ready hc W _ hr).2 ha _ hl _ h rfl
  dsimp only [g]
  rw [card_insert_of_notMem hx,pow_succ,mul_comm]

end Stability

end
end Flagship.Containers.Routing.Transversal
