import HalfRows

/-!
# The product of tests on distinct rows
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


theorem independent (W : Finset V) (m : ℕ) (g : ℕ → ℝ) :
    (law (W ×ˢ (univ : Finset (Fin m))) (Real.log 2)
      fun Z => ∏ v ∈ W, g (fibre Z v).card) = trial m g ^ W.card := by
  induction W using Finset.induction_on with
  | empty => simp [law_const]
  | @insert v W hv ih =>
    let A := ({v} : Finset V) ×ˢ (univ : Finset (Fin m))
    let B := W ×ˢ (univ : Finset (Fin m))
    have hs : insert v W ×ˢ (univ : Finset (Fin m)) = A ∪ B := by
      ext ⟨w,i⟩
      simp [A,B,eq_comm]
    have hd : Disjoint A B := by
      refine disjoint_left.mpr ?_
      rintro ⟨w,i⟩ ha hb
      have he : w = v := mem_singleton.mp (mem_product.mp ha).1
      exact hv (he ▸ (mem_product.mp hb).1)
    rw [hs,law_product hd (f:=fun Z => g (fibre Z v).card)
      (g:=fun Z => ∏ w ∈ W, g (fibre Z w).card)]
    · rw [row_trial v g m,ih,card_insert_of_notMem hv,pow_succ']
    intro X hx Y hy
    have hx' : fibre (X ∪ Y) v = fibre X v := by
      ext i
      have hn : (v,i) ∉ Y := fun h => hv (mem_product.mp (hy h)).1
      simp [fibre,hn]
    rw [prod_insert hv,hx']
    congr 1
    refine prod_congr rfl fun w hw => ?_
    have hy' : fibre (X ∪ Y) w = fibre Y w := by
      ext i
      have hn : (w,i) ∉ X := fun h =>
        hv ((show w = v from mem_singleton.mp (mem_product.mp (hx h)).1) ▸ hw)
      simp [fibre,hn]
    rw [hy']

end
end Flagship.Containers.Routing.Half
