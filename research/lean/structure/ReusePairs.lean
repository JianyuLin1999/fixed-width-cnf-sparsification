import ReuseCards

/-!
# Combining the certificates at two children
-/
namespace Flagship.Containers.Routing.Reused
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}

theorem tag_union (hd : Disjoint S T) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (A B : Graph V) (b : ℝ) :
    tag q b t (S ∪ T) (A ∪ B) ≤ tag q b t S A * tag q b t T B := by
  unfold tag
  rw [←Real.exp_add,Real.exp_le_exp,card_union_of_disjoint hd,Nat.cast_add]
  have hh : bill q (A ∪ B) ≤ bill q A + bill q B := subadd (fun _ => hq) A B
  linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*b^2*t by positivity)]

theorem Menu.combine (hp : Menu P U W X q b t c) (hh : Menu Q T W X q b t d)
    (hd : Disjoint U T) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    Menu (fun Y => P Y ∧ Q Y) (U ∪ T) W X q b t (c*d) := by
  have hc := hp.nn
  obtain ⟨ι,f,D,L,hD,hL,hw⟩ := hp
  obtain ⟨κ,g,E,K,hE,hK,hv⟩ := hh
  refine ⟨ι × κ,inferInstance,fun i => D i.1 ∪ E i.2,fun i => L i.1 ∪ K i.2,?_,?_,?_⟩
  · rintro ⟨i,j⟩
    obtain ⟨ha,hl,he⟩ := hD i
    obtain ⟨ha',hl',he'⟩ := hE j
    refine ⟨union_subset_union ha ha',union_based hl hl',?_⟩
    intro Y hy hS hB
    exact ⟨he Y hy (disjoint_union_right.mp hS).1
        (fun F hF => hB F (mem_union_left _ hF)),
      he' Y hy (disjoint_union_right.mp hS).2 (fun F hF => hB F (mem_union_right _ hF))⟩
  · intro Y hy hh
    obtain ⟨i,hi⟩ := hL Y hy hh.1
    obtain ⟨j,hj⟩ := hK Y hy hh.2
    exact ⟨(i,j),disjoint_union_right.mpr ⟨hi,hj⟩⟩
  · refine le_trans ?_ (mul_le_mul hw hv (sum_nonneg (fun _ _ => (Real.exp_pos _).le)) hc)
    rw [Fintype.sum_prod_type,sum_mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      tag_union (hd.mono (hD i).1 (hE j).1) hq ht _ _ _

theorem Menu.alternative (hp : Menu P U W X q b t c) (hh : Menu Q T W X q b t d) :
    Menu (fun Y => P Y ∨ Q Y) (U ∪ T) W X q b t (c+d) := by
  obtain ⟨ι,f,D,L,hD,hL,hw⟩ := hp
  obtain ⟨κ,g,E,K,hE,hK,hv⟩ := hh
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim D E,Sum.elim L K,?_,?_,?_⟩
  · rintro (i|j)
    · obtain ⟨ha,hl,he⟩ := hD i
      exact ⟨ha.trans subset_union_left,fun F hF =>
        ⟨(hl F hF).1,(hl F hF).2.trans subset_union_left⟩,
        fun Y hy hS hB => .inl (he Y hy hS hB)⟩
    · obtain ⟨ha,hl,he⟩ := hE j
      exact ⟨ha.trans subset_union_right,fun F hF =>
        ⟨(hl F hF).1,(hl F hF).2.trans subset_union_right⟩,
        fun Y hy hS hB => .inr (he Y hy hS hB)⟩
  · intro Y hy hh
    rcases hh with h|h
    · obtain ⟨i,hi⟩ := hL Y hy h
      exact ⟨.inl i,hi⟩
    · obtain ⟨j,hj⟩ := hK Y hy h
      exact ⟨.inr j,hj⟩
  · rw [Fintype.sum_sum_type]
    exact add_le_add hw hv

end
end Flagship.Containers.Routing.Reused
