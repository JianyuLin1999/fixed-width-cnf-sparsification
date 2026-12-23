import SoftMultiple

/-!
# The cost of completing a shortest witness
-/
namespace Flagship.Containers.Routing.Soft
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A B G : Graph V}
variable {W X Y Z E F S T P R : Finset V} {v : V} {f g : Finset V → ℝ}
variable {a b t x q u c y δ : ℝ} {k n m d : ℕ}

def OpenAt (f : Finset V → ℝ) (X S : Finset V) : Prop :=
  f (S ∪ X) - f X ≤ S.card * Real.log 3 + 1

theorem singles (hb : S ⊆ W) (h : Disjoint S (hot (energy H x) W X)) :
    ∑ E ∈ H, ∑ v ∈ S, inc x X {v} E ≤ S.card * Real.log 3 := by
  rw [sum_comm,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun v hv => ?_
  have ht : v ∉ hot (energy H x) W X := disjoint_left.mp h hv
  have hh := lt_of_not_ge (fun h' => ht (mem_filter.mpr ⟨hb hv,h'⟩))
  simpa only [inc,energy,singleton_union,sum_sub_distrib] using hh.le

theorem open_first (hl : Light H x) (hx : 0 ≤ x) (hf : First H X S) (hb : S ⊆ W)
    (h : Disjoint S (hot (energy H x) W X)) : OpenAt (energy H x) X S := by
  have ht : ∑ E ∈ H, inc x X S E ≤ _ := sum_le_sum fun E _ => parts hx X S E
  rw [sum_add_distrib] at ht
  unfold OpenAt energy
  rw [←sum_sub_distrib]
  exact ht.trans (add_le_add (singles hb h) (many hl hx hf))

theorem open_weight (ho : OpenAt f X S) :
    wt f X ≤ (3 * (3:ℝ)^S.card) * wt f (S ∪ X) := by
  change Real.exp _ ≤ _ * Real.exp _
  have he : (3:ℝ)^S.card = Real.exp (S.card * Real.log 3) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 3)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (show 0 ≤ (3:ℝ)^S.card by positivity))
    (Real.exp_pos _).le)
  rw [he,←Real.exp_add,←Real.exp_add]
  exact Real.exp_le_exp.mpr (by unfold OpenAt at ho; linarith)

end
end Flagship.Containers.Routing.Soft
