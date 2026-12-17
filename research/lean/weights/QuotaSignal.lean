import QuotaMenu

/-!
# Simultaneous comparison for any subcollection of the levels
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {labels : Finset J} {Outer : Graph J} {cost : J → ℝ} {source : Finset V → Finset J}
variable {keys : Finset I} {pool : I → Finset V} {tags : I → Finset J}
variable {emit : I → Finset V → Finset J} {o e₀ : I} {σ : J → I} {ρ : J → Graph V}
variable {area : J → Finset V} {C : Graph J}

def menu (L q : ℝ) (pool : I → Finset V) (o : I) :=
  (Ico (cutAt L q (pool o).card) ((pool o).card+1)).image (Prod.mk o)

def see (L q : ℝ) (pool : I → Finset V) (o : I) (X : Finset V) :=
  (menu L q pool o).filter fun v => v.2 ≤ X.card

def fare (L q : ℝ) (pool : I → Finset V) (v : I × ℕ) :=
  toll L q (pool v.1).card v.2

omit [DecidableEq V] in
theorem menu_mem {v : I × ℕ} :
    v ∈ menu L q pool o ↔
    v.1 = o ∧ cutAt L q (pool o).card ≤ v.2 ∧ v.2 ≤ (pool o).card := by
  rcases v with ⟨i,j⟩
  simp [menu,mem_Ico,eq_comm,and_comm]

omit [DecidableEq V] in
theorem menu_apart (L q : ℝ) (pool : I → Finset V) : Apart (menu L q pool) := by
  intro i j hij
  refine disjoint_left.mpr fun v hv hv' => hij ?_
  exact (menu_mem.mp hv).1.symm.trans (menu_mem.mp hv').1

omit [DecidableEq V] in
theorem tail_cost {D : Finset (I × ℕ)} (hq : 0 < q) (hh : D ⊆ menu L q pool o)
    (hj : ∀ v ∈ D, j ≤ v.2) :
    (∑ v ∈ D, fare L q pool v) ≤ fullTail L q (pool o).card j := by
  let R := Ico j ((pool o).card+1)
  have he : D ⊆ R.image (Prod.mk o) := by
    intro v hv
    obtain ⟨h,_,ht⟩ := menu_mem.mp (hh hv)
    exact mem_image.mpr ⟨v.2,mem_Ico.mpr ⟨hj _ hv,by omega⟩,by rw [←h]⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg he
    (fun _ _ _ => (show 0 ≤ fare L q pool _ from toll_nn hq.le ..)))
  rw [sum_image (by intro a _ b _ h;exact (Prod.mk.inj h).2)]
  exact le_rfl

omit [DecidableEq V] in
theorem signal (hL : 1 ≤ L) (hp : 0 < p) (hu : p ≤ 1) (hq : 0 < q)
    (hT : 1024*L^3*q ≤ p) (pool : I → Finset V) (o : I) :
    Coupled (pool o) (see L q pool o) (menu L q pool o) (fare L q pool) p (strength p q L) := by
  refine ⟨fun _ _ => filter_subset _ _,?_⟩
  intro D hh
  rcases D.eq_empty_or_nonempty with rfl|hd
  · simp [law_const]
  obtain ⟨v,hv,hmin⟩ := exists_min_image D Prod.snd hd
  obtain ⟨_,hl,hv'⟩ := menu_mem.mp (hh hv)
  have hb := tail_cost hq hh hmin
  have he : miss (pool o) p v.2 ≤ Real.exp
      (-(strength p q L*fullTail L q (pool o).card v.2)) := by
    rcases hl.eq_or_lt with h|h
    · rw [←h,at_cut (h.trans_le hv')]
      exact first hL hp hu hq hT _
    · rw [tail_eq h]
      exact later_level hL hp hu hq hT h
  apply le_trans _ (he.trans (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left hb (strength_pos hL hp hq).le))))
  apply law_mono hp.le
  intro X _
  split
  next he =>
    have hl' : X.card < v.2 := lt_of_not_ge fun h =>
      disjoint_left.mp he hv (mem_filter.mpr ⟨hh hv,h⟩)
    rw [if_pos hl']
  · split <;> norm_num

end
end Flagship.Containers.Routing.Profile
