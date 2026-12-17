import RootLower

/-!
# A regular family of disjoint branches
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

variable {m : ℕ} {K : Finset (Fin m)} {i : Fin m}

theorem line_inter (i : Fin m) (E F : Finset V) :
    line i E ∩ line i F = line i (E ∩ F) :=
  (image_inter _ _ (show Injective (fun x : V => (x,i))
   from fun _ _ h => congrArg Prod.fst h)).symm

theorem cross_index {i j : Fin m} (h : (line i E ∩ line j F).Nonempty) : i = j := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨he,hf⟩ := mem_inter.mp hx
  exact (in_copy.mp he).2.trans (in_copy.mp hf).2.symm

theorem Nested.copies (h : Nested H) (K : Finset (Fin m)) : Nested (many H K) := by
  intro D hd T ht R hr h₁ h₂
  obtain ⟨i,_,hd⟩ := mem_biUnion.mp hd
  obtain ⟨j,_,ht⟩ := mem_biUnion.mp ht
  obtain ⟨l,_,hr⟩ := mem_biUnion.mp hr
  obtain ⟨E,he,rfl⟩ := mem_image.mp hd
  obtain ⟨F,hf,rfl⟩ := mem_image.mp ht
  obtain ⟨G,hg,rfl⟩ := mem_image.mp hr
  have hj := cross_index h₁
  have hl := cross_index h₂
  subst j l
  rw [line_inter] at h₁ h₂
  rw [line_inter,line_inter]
  have hn (X : Finset V) (hx : (line i X).Nonempty) : X.Nonempty := by
    rw [← card_pos]
    rw [←Finset.card_pos,line,count_copy] at hx
    exact hx
  exact (h E he F hf G hg (hn _ h₁) (hn _ h₂)).imp (line_le i).mpr (line_le i).mpr

theorem spread_roots (hm : 0 < m) (hq : m*q = 1) (hn : Nested H)
    (hr : ranked H W (n+1)) (hh : Heavy q q H) (ha : 0 ≤ a)
    (he : loss (odds a) H W = q * sequence a q n) :
    let A := many H (univ : Finset (Fin m))
    let U := ground W (univ : Finset (Fin m))
    Nested A ∧ ranked A U (n+1) ∧ Heavy q 1 A ∧ loss (odds a) A U = sequence a q n := by
  have hp : 0 < q := by
    apply pos_of_mul_pos_right (show 0 < (m:ℝ)*q by rw [hq]; norm_num) (by positivity)
  refine ⟨hn.copies _,many_rank hr _,?_,?_⟩
  · have h := many_heavy hr (univ : Finset (Fin m)) hp.le hh
    simpa only [card_univ,Fintype.card_fin,hq] using h
  · rw [many_loss hr _ (odds_nonneg ha),card_univ,Fintype.card_fin,he,←mul_assoc,hq,one_mul]

end Shadow

end
end Flagship.Containers.Routing
