import TreeLeaf

/-!
# Taking a union and choosing the cheapest of three covers
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

theorem TreePrice.both (hP : TreePrice P U W r q a) (hQ : TreePrice Q T W s q a)
    (hd : Disjoint U T) (hu : Off U P) (ht : Off T Q)
    (hr : 0 < r) (hs : 0 < s) (ha : 0 ≤ a) (hq : 0 ≤ q) :
    TreePrice (fun X => P X ∧ Q X) (U ∪ T) W (max r s) q a := by
  obtain ⟨A,hA,h₁,hp⟩ := hP.weaken (Q:=P) Subset.rfl (fun _ _ => Iff.rfl) hr
    (le_max_left _ s) ha hq
  obtain ⟨B,hB,h₂,hq'⟩ := hQ.weaken (Q:=Q) Subset.rfl (fun _ _ => Iff.rfl) hs
    (le_max_right r _) ha hq
  refine ⟨A ∪ B,union_based hA hB,?_,?_⟩
  · intro X hx h
    exact ⟨h₁ X hx (fun E he => h E (mem_union_left _ he)),
      h₂ X hx (fun E he => h E (mem_union_right _ he))⟩
  rw [off_mul hd hu ht]
  apply (mul_le_mul hp hq' (accept_nonneg ha W Q) (Real.exp_pos _).le).trans
  rw [←Real.exp_add,←neg_add,←mul_add]
  have h₀ := rate_nn (by omega : 0 < max r s) (show 0 ≤ a/q by positivity)
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (subadd (fun _ => hq) A B) h₀))

theorem cheapest_pair (hA : Based A U) (hB : Based B T) (hd : Disjoint U T) (q : ℝ) :
    ∃ G, Based G (U ∪ T) ∧ (∀ X, Legal G X → Legal A X ∨ Legal B X) ∧
      bill q G ≤ bill q A ∧ bill q G ≤ bill q B ∧ bill q G ≤ bill q A * bill q B := by
  rcases le_total (bill q A) (bill q B) with h|h
  · rcases le_total (bill q A) (bill q A * bill q B) with h'|h'
    · exact ⟨A,fun E he => ⟨(hA E he).1,(hA E he).2.trans subset_union_left⟩,
        fun _ => Or.inl,le_rfl,h,h'⟩
    refine ⟨_,pair_based hA hB,fun X => (pair_legal A B X).mp,?_⟩
    rw [pair_bill hd hA hB]
    exact ⟨h',h'.trans h,le_rfl⟩
  rcases le_total (bill q B) (bill q A * bill q B) with h'|h'
  · exact ⟨B,fun E he => ⟨(hB E he).1,(hB E he).2.trans subset_union_right⟩,
      fun _ => Or.inr,h,le_rfl,h'⟩
  refine ⟨_,pair_based hA hB,fun X => (pair_legal A B X).mp,?_⟩
  rw [pair_bill hd hA hB]
  exact ⟨h'.trans h,h',le_rfl⟩



end
end Flagship.Containers.Routing
