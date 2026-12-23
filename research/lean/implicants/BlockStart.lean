import BlockPay
import BlockQuery

/-!
# An invariant with slack from the previously tested part of a row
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

def stage (H A : Graph V) (W : Finset V) (p q : V → ℝ) (b f : Finset V → ℝ) :=
  ∀ E ∈ H, ∀ S ⊆ E, Disjoint W S → ∀ x : ℝ, 0 ≤ x →
    (∀ v ∈ W ∩ E, claim A q b v ≤ x) →
    mass A q b ≤ rests p S * mean W p f + slack p q S * x

theorem vacuous (hp : Valid p) (ha : ready ∅ W A) (hg : majorizes A W b f) (q : V → ℝ) :
    mass A q b ≤ mean W p f := by
  rcases A.eq_empty_or_nonempty with rfl|⟨R,hr⟩
  · simpa [mass] using nonnegative hp hg.1
  have he (S : Finset V) (hs : S ∈ A) : ∅ = S :=
    (ha _ hs).2.2 ∅ (empty_subset _) (by simp [meets])
  have ht : ∅ ∈ A := (he R hr).symm ▸ hr
  have hh : A = {∅} := eq_singleton_iff_unique_mem.mpr ⟨ht,fun S hs => (he S hs).symm⟩
  have h : mean W p (fun _ => b ∅) ≤ mean W p f :=
    Rounding.compare hp fun Q hQ => hg.2 _ (mem_powerset.mp hQ) _ ht (empty_subset _)
  simpa [hh,mass,product,mean_const] using h

theorem start (hp : Valid p) (hq : ∀ v, 0 ≤ q v) (hb : ∀ R, 0 ≤ b R)
    (ha : ready H W A) (hg : majorizes A W b f) (hh : stage H A W p q b f) :
    mass A q b ≤ mean W p f := by
  rcases H.eq_empty_or_nonempty with rfl|⟨E,he⟩
  · exact vacuous hp ha hg q
  have hn := fun v (_ : v ∈ W) => claim_nn hq hb A v
  have h := hh E he ∅ (empty_subset _) (disjoint_empty_right W) _ (sum_nonneg hn)
    (fun v hv => single_le_sum hn (mem_inter.mp hv).1)
  simpa [slack,rests] using h

theorem closed (ha : ready H W A) (he : E ∈ H) (hn : W ∩ E = ∅) : A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro R hr
  obtain ⟨v,hv,hu⟩ := not_disjoint_iff.mp ((ha _ hr).2.1 _ he)
  exact notMem_empty v (hn ▸ mem_inter.mpr ⟨(ha _ hr).1 hu,hv⟩ : v ∈ (∅ : Finset V))

end
end Flagship.Containers.Routing.Transversal
