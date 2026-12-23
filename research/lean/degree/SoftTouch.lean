import SoftBlend

/-!
# A sufficiently large array leaves few copies accessible from its center
-/
namespace Flagship.Containers.Routing.Soft.Families
open Finset Function Fragments Shadow Pivotal Traces
open scoped Classical
noncomputable section
variable {V U : Type} [DecidableEq V] [DecidableEq U] {H A C G : Graph V}
variable {W X Y Z E F S T P R D : Finset V} {v : V}
variable {a b t x q u c y w δ : ℝ} {k n m d r l : ℕ}
variable [Fintype V] {i j : Index l}

def ample (V : Type) [Fintype V] (q b : ℝ) (n l : ℕ) :=
  (n:ℝ)*b*(1+b)*(2*Fintype.card (Finset V)) ≤ l*q^(Fintype.card V + 2)

omit [Fintype V] in
theorem sum_copy (μ : Average H) (B : Graph (Site V l)) :
    (∑ i : Index l, μ.eval (flag (pull H (entry i) B))) ≤ (touched H B).card := by
  let f := fun i => μ.eval (flag (pull H (entry i) B))
  have h : ∑ i ∈ touched H B, f i = ∑ i : Index l, f i := by
    refine sum_subset (filter_subset ..) ?_
    intro j _ hj
    have hh : pull H (entry j) B = ∅ := eq_empty_iff_forall_notMem.mpr (fun E he =>
      hj (mem_filter.mpr ⟨mem_univ _,⟨E,he⟩⟩))
    have hz : flag (pull H (entry j) B) = 0 := by ext E; simp [flag,hh]
    unfold f
    rw [hz,map_zero]
  change (∑ i : Index l, f i) ≤ _
  rw [←h]
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans_eq (by simp)
  intro i _
  exact (μ.mono (g:=fun _ => 1) (fun E _ => flag_le _ E)).trans_eq μ.one

theorem center_part (μ : Average H) (hq : 0 < q) (hb' : 0 ≤ b)
    (hl : 9 ≤ l) (ha : ample V q b n l) {B : Graph (Site V l)}
    (hb : Limited B q b) (hc : center V l ∈ B) :
    n * (∑ i : Index l, μ.eval (flag (pull H (entry i) B))) / (l*l) ≤ 1/(1+b) := by
  have h₁ := use_bound hl hb hc H
  rw [card_center] at h₁
  push_cast at h₁
  have hp : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_copy μ B)
    (Nat.cast_nonneg _)) (by positivity)).trans ?_
  refine le_of_mul_le_mul_right ?_ (pow_pos hq (Fintype.card V + 2))
  rw [mul_right_comm,mul_assoc (n:ℝ)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
    (Nat.cast_nonneg _)) (by positivity)).trans ?_
  exact (show _ = ((n:ℝ)*b*(1+b)*(2*Fintype.card (Finset V)))*l by ring).trans_le
    ((mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans_eq (by ring))

end
end Flagship.Containers.Routing.Soft.Families
