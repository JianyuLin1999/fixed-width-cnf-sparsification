import PivotInverse

/-!
# Restriction and union of independent Bernoulli samples
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}


open Sprinkle
variable {V Y : Type*} [DecidableEq V] [DecidableEq Y]
variable {B W : Finset V} {g : Finset V → ℝ}

theorem coin_more (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : Antitone g) (hb : B ⊆ W) :
    coin W p g ≤ coin B p g := by
  induction W using Finset.induction_on generalizing B g with
  | empty =>
    rw [subset_empty.mp hb]
  | @insert v S hv ih =>
    rw [coin_insert hv]
    by_cases h : v ∈ B
    · have ha : B.erase v ⊆ S := by
        intro x hx
        exact (mem_insert.mp (hb (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
      have hi := ih hg ha
      have h' := coin_insert (notMem_erase v B) p g
      rw [insert_erase h] at h'
      rw [h']
      have ht : Antitone (fun X => g (insert v X)) := fun _ _ h => hg (insert_subset_insert _ h)
      exact add_le_add (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hp'))
        (mul_le_mul_of_nonneg_left (ih ht ha) hp)
    · have h' : B ⊆ S := by
        intro x hx
        rcases mem_insert.mp (hb hx) with rfl|hs
        · contradiction
        exact hs
      have ht := coin_mono (f:=fun X => g (insert v X)) (g₀:=g)
        hp hp' (W:=S) (fun X _ => hg (subset_insert ..))
      linarith [mul_le_mul_of_nonneg_left ht hp,ih hg h']

theorem coin_push {e : V → Y} (he : Injective e) (W : Finset V) (p : ℝ)
    (f : Finset Y → ℝ) : coin (W.image e) p f = coin W p (fun X => f (X.image e)) := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp [coin]
  | @insert x W hx ih =>
    have h : e x ∉ W.image e := by simpa [he.eq_iff] using hx
    rw [image_insert,coin_insert h,coin_insert hx,ih f,ih (fun X => f (insert (e x) X))]
    simp

theorem coin_union (W : Finset V) (p q : ℝ) (f : Finset V → ℝ) :
    coin W p (fun X => coin W q (fun Y => f (X ∪ Y))) =
      coin W (p+q-p*q) f := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp [coin]
  | @insert v W hv ih =>
    simp only [coin_insert hv,union_insert,insert_union,insert_idem]
    rw [coin_linear W p _ _ (fun X => coin W q (fun Y => f (X ∪ Y)))
      (fun X => coin W q (fun Y => f (insert v (X ∪ Y)))),
      coin_linear W p _ _ (fun X => coin W q (fun Y => f (insert v (X ∪ Y))))
      (fun X => coin W q (fun Y => f (insert v (X ∪ Y)))),
      ih,ih (fun X => f (insert v X))]
    ring

end
end Flagship.Containers.Routing.Universality.Pivot
