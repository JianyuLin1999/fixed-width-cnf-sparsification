import BendForce

/-!
# Two prescribed sites, including a coincident pair
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T K ε η μ τ : ℝ}

variable {l r : V}

def hood (H : Graph V) (W : Finset V) (i j : V) := adj H W i ∪ adj H W j

theorem hood_sub (H : Graph V) (W : Finset V) (i j : V) :
    hood H W i j ⊆ W := union_subset (adj_sub _ _ _) (adj_sub _ _ _)

theorem union_mass (hw : ∀ v, 0 < w v) (S U : Finset V) :
    (∑ x ∈ S ∪ U, w x) ≤ (∑ x ∈ S, w x) + ∑ x ∈ U, w x := by
  rw [←sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => (hw i).le)

theorem hood_mass (hw : ∀ v, 0 < w v) (hd : ∀ v ∈ W, deg H W w v ≤ 2*K)
    (hi : i ∈ W) (hj : j ∈ W) : (∑ x ∈ hood H W i j, w x) ≤ 4*K :=
  (union_mass hw _ _).trans ((add_le_add (hd i hi) (hd j hj)).trans_eq (by ring))

theorem forced_legal (hr : ranked H W 2) (ho : Loopless H)
    (h : ({l,r} : Finset V) ∉ H) (hy : Y ⊆ W \ (S ∪ hood H W l r)) (he : Legal H Y) :
    Legal H ({l,r} ∪ Y) := by
  have hd : Disjoint (adj H W l ∪ adj H W r) Y :=
    (disjoint_sdiff_self_right.mono subset_union_right hy)
  obtain ⟨hl,hu⟩ := disjoint_union_left.mp hd
  have h₁ := (legal_at hr ho he r).2 hu
  rw [insert_union,singleton_union,legal_at hr ho h₁,disjoint_insert_right]
  exact ⟨fun hm => h (adj_mem.mp hm).2,hl⟩

theorem forced_pair (hr : ranked H W 2) (ho : Loopless H) (hw : ∀ i, 0 < w i)
    (hd : ∀ v ∈ W, deg H W w v ≤ 2*K) (ht : 0 < t) (hK : t ≤ K)
    (hi : i ∈ W) (hj : j ∈ W) (hl : l ∈ adj H W i) (hu : r ∈ adj H W j)
    (h : ({l,r} : Finset V) ∉ H) :
    exp (-(8*K^2)) * Profile.line w t {l,r} * survive H W w t ≤
      mean W w t (traceOn H (hood H W i j) {l,r}) := by
  let S := hood H W i j
  let B := S ∪ hood H W l r
  have ha : ({l,r} : Finset V) ⊆ S :=
    insert_subset (mem_union_left _ hl) (singleton_subset_iff.mpr (mem_union_right _ hu))
  have hb : B ⊆ W := union_subset (hood_sub _ _ _ _) (hood_sub _ _ _ _)
  have he := force_trace hw ht.le ha subset_union_left hb
    (fun _ hy hy' => forced_legal hr ho h hy hy')
  have hn : (∑ x ∈ B, w x) ≤ 8*K :=
    (union_mass hw _ _).trans ((add_le_add (hood_mass hw hd hi hj)
      (hood_mass hw hd (adj_sub _ _ _ hl) (adj_sub _ _ _ hu))).trans_eq (by ring))
  have hv : t*(∑ x ∈ B, w x) ≤ 8*K^2 := by
    have := ht.trans_le hK
    linarith only [mul_le_mul_of_nonneg_left hn ht.le,
      mul_le_mul_of_nonneg_right hK this.le]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hv))
      (line_nn ht.le (fun x _ => (hw x).le) (ha.trans (hood_sub H W i j))))
    (Profile.safe hr.base ht.le (fun x _ => hw x)).1.le).trans he

end
end Flagship.Containers.Routing.Precision.Dyad.Exact.Gap
