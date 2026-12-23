import KeepUnique

/-!
# A single repair and its contribution to the loss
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

theorem miss_nn (H : Graph V) (Z : Finset V) (hp : Valid p) : 0 ≤ miss H p Z :=
  sum_nonneg fun _ _ => Rounding.nonneg hp ..

theorem repair_lb (hr : R ∈ repairs H Z) (hp : Valid p) :
    product p R ≤ miss H p Z := by
  obtain ⟨hs,ht⟩ := Transversal.terms_ready (residual H Z) (spare H Z) _ hr
  rw [miss_eq,Transversal.chance,←Rounding.present hs]
  apply Rounding.compare hp
  intro Q hQ
  by_cases h : R ⊆ Q
  · simp only [h,Transversal.mono ht.1 h,↓reduceIte,le_refl]
  simp only [h,↓reduceIte]
  split <;> norm_num

omit [DecidableEq V] in
theorem charge_nn (S : Finset V) (hp : ∀ v, 0 ≤ p v) (hw : ∀ v, 0 ≤ w v) :
    0 ≤ charge (fun v => w v * p v) S :=
  sum_nonneg fun v _ => mul_nonneg (hw v) (hp v)

theorem contribution (hb : Based H W) (hz : ∀ v, 0 ≤ z v) (hp : Valid p)
    (hw : ∀ v, 0 ≤ w v) (hs : Z ⊆ W) (hr : R ∈ repairs H Z) :
    product z Z * (charge (fun v => w v * p v) (core H Z) * product p R)
      ≤ gap H W z p w := by
  rw [loss hb]
  have hn := charge_nn (w:=w) (p:=p) (hp:=fun v => (hp v).1) (hw:=hw)
  refine le_trans ?_ (single_le_sum (fun X _ => mul_nonneg (Rounding.product_nn hz X)
    (mul_nonneg (hn _) (miss_nn H X hp))) (mem_powerset.mpr hs))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (repair_lb hr hp) (hn _)) (Rounding.product_nn hz Z)

end
end Flagship.Containers.Routing.Persistence
