import PivotJanson
import PivotRepeat

/-!
# Exponential weights for simultaneous witnesses
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

open Sprinkle
variable {V ι : Type*} [DecidableEq V]
variable {W E F X Y : Finset V} {A : ι → Finset V} {L R : Finset ι} {o : ι}
variable {g : Finset V → ℝ}

def amount (A : ι → Finset V) (L : Finset ι) (X : Finset V) : ℝ :=
  ∑ i ∈ L, mark (A i ⊆ X)

def laplace (A : ι → Finset V) (L : Finset ι) (a : ℝ) (X : Finset V) : ℝ :=
  Real.exp (-(a * amount A L X))

omit [DecidableEq V] in
theorem amount_nn (A : ι → Finset V) (L : Finset ι) (X : Finset V) : 0 ≤ amount A L X :=
  sum_nonneg fun _ _ => mark_nonneg _

omit [DecidableEq V] in
theorem laplace_anti (A : ι → Finset V) (L : Finset ι) (ha : 0 ≤ a) :
    Antitone (laplace A L a) := by
  intro X Y h
  unfold laplace amount
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun i _ => mark_order fun hi => hi.trans h)) ha))

theorem amount_force (A : ι → Finset V) (L : Finset ι) (E X : Finset V) :
    amount A L (E ∪ X) ≤ amount A L X + ∑ i ∈ neighbors A L E, mark (A i \ E ⊆ X) := by
  unfold amount neighbors
  rw [sum_filter,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : (A i ∩ E).Nonempty
  · rw [if_pos h]
    exact le_add_of_nonneg_of_le (mark_nonneg _) (mark_order fun hs _ hv =>
      (mem_union.mp (hs (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2)
  rw [if_neg h, add_zero]
  exact mark_order fun hs v hv => (mem_union.mp (hs hv)).resolve_left
    (fun he => h ⟨v,mem_inter.mpr ⟨hv,he⟩⟩)

theorem laplace_loss (A : ι → Finset V) (L : Finset ι) (E X : Finset V) (ha : 0 ≤ a) :
    laplace A L a X ≤ laplace A L a (E ∪ X) +
      a * ∑ i ∈ neighbors A L E, mark (A i \ E ⊆ X) * laplace A L a X := by
  rw [←sum_mul]
  have h := Real.add_one_le_exp (-(a * ∑ i ∈ neighbors A L E, mark (A i \ E ⊆ X)))
  have ht := mul_le_mul_of_nonneg_right h (show 0 ≤ laplace A L a X from (Real.exp_pos _).le)
  have he : Real.exp (-(a * ∑ i ∈ neighbors A L E, mark (A i \ E ⊆ X))) *
      laplace A L a X ≤ laplace A L a (E ∪ X) := by
    unfold laplace
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (amount_force A L E X) ha]
  linarith

theorem laplace_bound (hp : 0 ≤ p) (hp' : p ≤ 1) (he : E ⊆ W)
    (ha : 0 ≤ a) (hw : ∀ i ∈ L, A i ⊆ W) :
    p^E.card * (1-a*boost A L E p) * coin W p (laplace A L a) ≤
      coin W p (fun X => mark (E ⊆ X) * laplace A L a X) := by
  have h := coin_mono hp hp' (W:=W) (fun X _ => laplace_loss A L E X ha)
  let f := fun i X => mark (A i \ E ⊆ X) * laplace A L a X
  rw [coin_plus,coin_factor,coin_sum (neighbors A L E) W p f] at h
  have hs : (∑ i ∈ neighbors A L E, coin W p (f i)) ≤
      boost A L E p * coin W p (laplace A L a) := by
    rw [boost,sum_mul]
    refine sum_le_sum fun i hi => pin_anti hp hp'
      (sdiff_subset.trans (hw _ (mem_filter.mp hi).1)) (laplace_anti _ _ ha)
  rw [coin_force he,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hs ha]) (by positivity)

end
end Flagship.Containers.Routing.Universality.Pivot
