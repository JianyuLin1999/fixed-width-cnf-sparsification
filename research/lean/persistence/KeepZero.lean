import KeepPointwise

/-!
# Equality at a single positive parameter characterizes matroids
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

theorem zero_iff (hb : Based H W) (hz : ∀ v, 0 ≤ z v) (hp : Valid p)
    (hw : ∀ v, 0 ≤ w v) :
    gap H W z p w = 0 ↔ ∀ Z ⊆ W, ∀ R ∈ repairs H Z,
      product z Z * (charge (fun v => w v * p v) (core H Z) * product p R) = 0 := by
  constructor
  · intro h Z hs R hr
    refine le_antisymm ((contribution hb hz hp hw hs hr).trans h.le) ?_
    exact mul_nonneg (Rounding.product_nn hz Z) (mul_nonneg
      (charge_nn _ (fun v => (hp v).1) hw) (Rounding.product_nn (fun v => (hp v).1) R))
  intro h
  have he : fanSum H W z (fun v => z v * p v) (fun v => w v * p v) = 0 := by
    rw [fan_eq]
    refine sum_eq_zero fun Z hs => ?_
    simp only [Transversal.termWeight, mul_sum]
    exact sum_eq_zero (h _ (mem_powerset.mp hs))
  exact le_antisymm ((sandwich hb hz hp hw (fun _ => le_rfl) (free_scale hp H)).2.trans he.le)
    (sub_nonneg.mpr (upper hb hz hp hw))

theorem gap_zero (hb : Based H W) (hz : ∀ v, 0 < z v) (hp : Valid p)
    (hpos : ∀ v, 0 < p v) (hw : ∀ v, 0 < w v) :
    gap H W z p w = 0 ↔ matroidal H W := by
  rw [zero_iff hb (fun v => (hz v).le) hp (fun v => (hw v).le),matroid_iff hb]
  constructor
  · intro h Z hs hh
    obtain ⟨hc,R,hr⟩ := bad_iff.mp hh
    apply (h _ hs R hr).not_gt
    exact mul_pos (prod_pos (fun v _ => hz v)) (mul_pos
      (sum_pos (fun v _ => mul_pos (hw v) (hpos v)) hc) (prod_pos fun v _ => hpos v))
  intro h Z hs R hr
  have he : ¬(core H Z).Nonempty := fun hc => h _ hs (bad_iff.mpr ⟨hc,R,hr⟩)
  simp [charge,not_nonempty_iff_eq_empty.mp he]

end
end Flagship.Containers.Routing.Persistence
