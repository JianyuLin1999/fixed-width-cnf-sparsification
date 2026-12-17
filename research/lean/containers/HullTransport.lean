import HullMoves

/-!
# A transport inequality with no rank term
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


namespace Growth
variable {U W P R S : Finset V} {x u : V} {c h p m : ℝ}


theorem sum_moves (H : Graph V) (Y : Finset V) {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) :
    ∑ F ∈ moves H Y, ∑ v ∈ F, f v ≤ ∑ v ∈ Y, f v := by
  have hd : (↑(moves H Y) : Set (Finset V)).PairwiseDisjoint id :=
    fun _ h₁ _ h₂ h₃ => apart_moves h₁ h₂ h₃
  refine (sum_biUnion (f:=f) hd).symm.le.trans ?_
  refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) (fun v _ _ => hf v)
  obtain ⟨F,hF,h⟩ := mem_biUnion.mp hv
  exact mem_powerset.mp (mem_filter.mp hF).1 h

theorem local_pay (hq : ∀ v, 0 ≤ q v) (hw : ∀ v, q v ≤ w v) (hf : F ∈ live H X) :
    (∏ v ∈ X, w v) * (∏ v ∈ F, q v) ≤
      ∑ u ∈ F, q u * ∏ v ∈ (X ∪ F).erase u, w v := by
  have hw' := fun v => (hq v).trans (hw v)
  obtain ⟨u,hu⟩ := (lives hf).2
  refine le_trans ?_ (single_le_sum (f:=fun u => q u * ∏ v ∈ (X ∪ F).erase u, w v)
    (fun v _ => mul_nonneg (hq v) (prod_nonneg fun t _ => hw' t)) hu)
  have he : (X ∪ F).erase u = X ∪ F.erase u := by
    rw [erase_union_distrib,erase_eq_of_notMem (fun h => disjoint_left.mp (apart hf) h hu)]
  rw [he,prod_union (Disjoint.mono_right (erase_subset u F) (apart hf)),
    ←mul_prod_erase _ _ hu]
  calc
    _ ≤ (∏ v ∈ X, w v) * (q u * ∏ v ∈ F.erase u, w v) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (prod_le_prod (fun v _ => hq v) (fun v _ => hw v)) (hq u))
        (prod_nonneg fun v _ => hw' v)
    _ = _ := by ring

theorem transport (hq : ∀ v, 0 ≤ q v) (hw : ∀ v, q v ≤ w v) (H : Graph V) :
    ∑ X ∈ hull H, (∏ v ∈ X, w v) * price q (live H X) ≤
      ∑ Y ∈ hull H, ∑ u ∈ Y, q u * ∏ v ∈ Y.erase u, w v := by
  have h (Y : Finset V) (u : V) : 0 ≤ q u * ∏ v ∈ Y.erase u, w v :=
    mul_nonneg (hq u) (prod_nonneg fun v _ => (hq v).trans (hw v))
  unfold price
  simp_rw [mul_sum]
  refine (push (B:=hull H) (M:=moves H) (g:=fun Y F =>
    ∑ u ∈ F, q u * ∏ v ∈ Y.erase u, w v)
    (fun _ hx _ hf => ⟨apart hf,add_live hx hf,member hx hf⟩)
    (fun Y _ _ _ => sum_nonneg (fun v _ => h Y v))
    (fun _ _ _ hf => local_pay hq hw hf)).trans ?_
  exact sum_le_sum fun Y _ => sum_moves H Y (h Y)


end Growth
end
end Flagship.Containers.Fragments
