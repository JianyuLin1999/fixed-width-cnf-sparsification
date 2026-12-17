import RootFiber
import CountJanson

/-!
# A uniform sum over all overlap graphs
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

def overlapCost (K l : ℕ) : ℝ := (2:ℝ)^K * (2*(l:ℝ)*K+3)^K

theorem overlapCost_pos (K l : ℕ) : 0 < overlapCost K l := by unfold overlapCost; positivity

theorem old_edge_sum (hp : 0 < p) (o : Fin n)
    (hw : W.card ≤ K) (hv : vertices C ⊆ W) (hc : C ⊆ pairs n) (hk : C.card ≤ K)
    (hr : localized W R) (hi : ∀ f ∈ R, Set.InjOn f W)
    (hx : X ⊆ W) (hy : ∀ f ∈ R, X.image f ⊆ Y)
    (ht : F.card ≤ l*K) (hy' : Y.card ≤ 2)
    (hb : ∀ f ∈ R, z ≤ shapeMass (vertices (used C F f) ∪ X) (used C F f) p) :
    z * (∑ f ∈ R, p^(pushGraph C f \ F).card) ≤ overlapCost K l * shapeMass W C p := by
  let M := 2*l*K+3
  have hm : 2*F.card+Y.card < M := by unfold M;rw [mul_assoc];omega
  have h (f) (_ : f ∈ R) : used C F f ∈ C.powerset := mem_powerset.mpr (filter_subset _ _)
  rw [←sum_fiberwise_of_maps_to h, Finset.mul_sum]
  have ha (A) (hA : A ∈ C.powerset) :
      z * (∑ f ∈ R with used C F f = A, p^(pushGraph C f \ F).card) ≤
        (M:ℝ)^K * shapeMass W C p := by
    by_cases h₀ : (R.filter fun f => used C F f = A).Nonempty
    · obtain ⟨g,hg⟩ := h₀
      obtain ⟨hg,he⟩ := mem_filter.mp hg
      rw [←he]
      exact fibre_sum z hp o hw hv hc (hr.sub (filter_subset ..))
        (fun _ hf => hi _ (mem_filter.mp hf).1) hx (fun _ hf => hy _ (mem_filter.mp hf).1)
        (fun _ hf => (mem_filter.mp hf).2) hm (filter_subset ..) (hb g hg)
    rw [not_nonempty_iff_eq_empty.mp h₀,sum_empty,mul_zero]
    unfold shapeMass;positivity
  refine (sum_le_sum ha).trans ?_
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,overlapCost,mul_assoc]
  push_cast [M]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk)
    (by unfold shapeMass;positivity)

theorem overlap_boost (hp : 0 < p) (o : Fin n)
    (hw : W.card ≤ K) (hv : vertices C ⊆ W) (hc : C ⊆ pairs n) (hk : C.card ≤ K)
    (hr : localized W R) (hi : ∀ f ∈ R, Set.InjOn f W)
    (hf : F.card ≤ K) (hs : Sufficient C ω p) (hu : 1 ≤ ω) :
    n * ω^8 * boost (pushGraph C) R F p ≤ overlapCost K 1 * shapeMass W C p := by
  refine old_edge_sum (X:=∅) (Y:=∅) hp o hw hv hc hk (hr.sub (filter_subset ..))
    (fun _ h => hi _ (mem_filter.mp h).1) (empty_subset _) (by simp)
    (by simpa using hf) (by simp) ?_
  intro f h
  have hh : (used C F f).Nonempty := by
    apply (image_nonempty (f:=Finset.image f)).mp
    change (pushGraph (used C F f) f).Nonempty
    rw [used_inter];exact (mem_filter.mp h).2
  rw [union_empty,shapeMass]
  refine le_trans ?_ (hs _ (filter_subset ..) hh)
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ hu)
    (Nat.ne_of_gt (card_pos.mpr hh))) (by positivity)

end
end Flagship.Containers.Routing.Universality.Pivot
