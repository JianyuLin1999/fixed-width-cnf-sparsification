import GridNetwork

/-!
# Fixed density and separation even under constant increases of the price parameter
-/
namespace Flagship.Containers.Routing.Cross.Dense.Cells.Grid
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {B I : Type} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
variable {x y z : B} {i j : I}
variable {k m l r t n d : ℕ} {q p a b : ℝ}


abbrev Alphabet (k m : ℕ) := Fin (Dense.size k (m^(2*k)))
abbrev Ground (k m : ℕ) := Words (Fin m) (Alphabet k m)

theorem gap (hk : 3 ≤ k) (hm : 3584 < m) :
    let q := 1/(m:ℝ)
    let W := (univ : Finset (Ground k m))
    0 < q ∧ q < 1/16 ∧ 56*q < 1 ∧ 224*q/(1/16) < 1 ∧
    W.Nonempty ∧ ∃ A : Graph (Ground k m),
      (∀ E ∈ A, E.card = 2*k) ∧ Sparse A 1 ∧ Heavy q (q*W.card/4) A ∧
      (∀ Z ⊆ A, Exposed Z ∨ ChainOnEdges Z → ∀ b : ℝ, 0 ≤ b →
        ∃ C, Covers C Z ∧ (2*(k:ℝ))*bill (b*q) C ≤ b^2*q*W.card) ∧
      (∀ p : ℝ, 56*q ≤ p → p ≤ 1 →
        coin W p (okay A) ≤ Real.exp (-(p*W.card/16))) ∧
      Maps A W q (1/16) 224 := by
  intro q W
  have hmR : (3584:ℝ) < m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have hq : 0 < q := one_div_pos.mpr hm0
  have hq' : q < 1/3584 := one_div_lt_one_div_of_lt (by norm_num) hmR
  have hq1 : q ≤ 1 := by linarith
  have he : (m:ℝ)*q = 1 := mul_one_div_cancel hm0.ne'
  have hl : q^2 ≤ ((m^(2*k):ℕ):ℝ)*q^(2*k) := by
    rw [Nat.cast_pow,←mul_pow,he,one_pow]
    exact pow_le_one₀ hq.le hq1
  obtain ⟨hn,H,hH⟩ := boards (by omega : 2 ≤ k) (m^(2*k))
  have : Nonempty (Alphabet k m) := ⟨⟨0,hn⟩⟩
  let R := net (B:=Alphabet k m) (I:=Fin m)
  have hR : Network R m := by simpa only [Fintype.card_fin] using network (Fin m) (Alphabet k m)
  let A := allRows R H
  have hu : ∀ E ∈ A, E.card = 2*k := fun _ h => size_all hR (fun G hg => (hH.1.2 G hg).2) h
  have hs : Sparse A 1 := (partners hR hH.1.1).sparse
  have hc : Heavy q (q*W.card/4) A := by
    rw [show W.card = Fintype.card (Ground k m) from card_univ]
    exact full_floor hR hH hq hq1 he hl
  refine ⟨hq,by linarith,by linarith,by linarith,univ_nonempty,A,hu,hs,hc,?_,?_,?_⟩
  · intro Z hz h b hb
    rw [show W.card = Fintype.card (Ground k m) from card_univ]
    exact inflated hR hk hH.1 h hz hq he hb
  · intro p hp hp'
    have hb : Based A W := fun E h =>
      ⟨card_pos.mp (by rw [hu E h]; omega),subset_univ _⟩
    have ht := sparse_tail hs hb hq (by convert hp using 2; norm_num [scale]) hp' hc
    have hy : p*(q*W.card/4)/(4*q) = p*W.card/16 := by field_simp; ring
    rwa [hy] at ht
  · have hmap := sparse_maps hs hq (by norm_num : (0:ℝ) < 1/16) (by norm_num) W
    rw [show 4*scale 1 = 224 by norm_num [scale]] at hmap
    exact hmap

end
end Flagship.Containers.Routing.Cross.Dense.Cells.Grid
