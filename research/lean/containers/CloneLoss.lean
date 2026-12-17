import CloneCube
import CloneAveraging

/-!
# The exact partition sum and avoidance loss after cloning
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {m : ℕ} {D Z : Finset (V × Fin m)} {J : Graph (V × Fin m)}

theorem collapse (W : Finset V) (m : ℕ) (t : ℝ) (f : Finset V → ℝ) :
    (∑ D ∈ (W ×ˢ (univ : Finset (Fin m))).powerset, t^D.card * f (downstairs D)) =
      ∑ Y ∈ W.powerset, ((1+t)^m-1)^Y.card * f Y := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp [downstairs]
  | @insert v W hv ih =>
    let U : Finset (Fin m) := univ
    have hd : Disjoint (W ×ˢ U) ({v} ×ˢ U) :=
      disjoint_product.mpr (Or.inl (by simpa using hv))
    rw [show insert v W = W ∪ {v} by rw [union_singleton], union_product, split_cube hd]
    let g := fun Y => f Y + ((1+t)^m-1) * f (insert v Y)
    calc
      _ = ∑ D ∈ (W ×ˢ U).powerset, t^D.card * g (downstairs D) := by
        apply sum_congr rfl
        intro D hd'
        unfold g
        rw [←sum_row, mul_sum]
        apply sum_congr rfl
        intro Z hz
        rw [card_union_of_disjoint (hd.mono (mem_powerset.mp hd') (mem_powerset.mp hz)),
          pow_add, mul_assoc]
      _ = _ := by
        rw [ih g,union_singleton,sum_powerset_insert hv,←sum_add_distrib]
        apply sum_congr rfl
        intro Y hy
        have hh : v ∉ Y := fun h => hv (mem_powerset.mp hy h)
        unfold g
        rw [card_insert_of_notMem hh,pow_succ]
        ring

variable [Fintype V]

theorem blow_mass (hm : 0 < m) (H : Graph V) (W : Finset V) (t : ℝ) :
    downMass t (Legal (blow H m)) (W ×ˢ univ) =
      downMass ((1+t)^m-1) (Legal H) W := by
  have hc := collapse W m t (fun Y => if Legal H Y then 1 else 0)
  unfold downMass downWeight
  simp only [blow_legal _ hm]
  simpa only [mul_ite,mul_one,mul_zero] using hc

theorem blow_loss (hm : 0 < m) (H : Graph V) (W : Finset V) (t : ℝ) :
    loss t (blow H m) (W ×ˢ univ) = loss ((1+t)^m-1) H W := by
  unfold loss
  rw [blow_mass hm,card_product,card_univ,Fintype.card_fin,Nat.cast_mul,
    show 1 + ((1+t)^m-1) = (1+t)^m by ring,Real.log_pow]
  ring

theorem preserve (hm : 0 < m) (H : Graph V) (W : Finset V) (a : ℝ) :
    loss (Real.exp (a/m)-1) (blow H m) (W ×ˢ univ) = loss (Real.exp a-1) H W := by
  rw [blow_loss hm,show 1 + (Real.exp (a/m)-1) = Real.exp (a/m) by ring,← Real.exp_nat_mul]
  have hh : (m:ℝ) * (a/m) = a := by field_simp
  rw [hh]

end
end Flagship.Containers.Routing
