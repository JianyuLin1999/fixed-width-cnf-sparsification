import SquareWeight

/-!
# Choosing the first exposure while controlling the cost and the next loss
-/
namespace Flagship.Containers.Routing.Square
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ b u c z : ℝ} {m k n r i h : ℕ}


theorem select (hr : ranked H W (2*k)) (hq : 0 < q) (ha : 32*q ≤ a) (hb : 0 ≤ b)
    (hm : 0 < m) (he : D H W (m*a+b) ∅ ≤ (m:ℝ)*k) (hc : 0 ≤ c) :
    ∃ X ⊆ W, Legal H X ∧
      c * D H W b X + (a * 2^k) * bill q (big H (2*k) X) ≤
        (c+q) * D H W (m*a+b) ∅ := by
  let f := Sprinkle.tilt H W b m
  let L := fun X => bill q (big H (2*k) X)
  let v := fun X => c * D H W b X + (a*2^k) * L X
  have ha' : 0 ≤ a := by linarith
  obtain ⟨X,hx,hmin⟩ := exists_min_image (W.powerset.filter (Legal H)) v
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),hr.base.empty_ok⟩⟩
  refine ⟨X,mem_powerset.mp (mem_filter.mp hx).1,(mem_filter.mp hx).2,?_⟩
  obtain ⟨hy,hu⟩ := aggregate ha' hb hm hr.base
  have hl := weighted hr hq ha hb hm he
  have hh : v X * law W a f ≤
      c * law W a (fun Y => f Y * D H W b Y) + (a*2^k) * law W a (fun Y => f Y * L Y) := by
    rw [←law_scale W a (v X),←law_scale W a c,←law_plus]
    refine law_mono ha' fun Y hy => ?_
    by_cases hg : Legal H Y
    · refine (mul_le_mul_of_nonneg_right
        (hmin Y (mem_filter.mpr ⟨mem_powerset.mpr hy,hg⟩)) (Sprinkle.tilt_nn hb H W Y m)).trans_eq ?_
      unfold v f
      ring
    simp [f,tilt_zero hm hg]
  apply le_of_mul_le_mul_right _ hy
  exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hu hc) hl).trans_eq (by ring))

theorem next_rank (hr : ranked H W (2*k)) (X : Finset V) :
    ranked (small H (2*k) X) W k := by
  intro F hf
  obtain ⟨hu,hs⟩ := mem_filter.mp hf
  obtain ⟨⟨E,he,rfl⟩,hn⟩ := lives hu
  exact ⟨hn,sdiff_subset.trans (hr E he).2.1,by omega⟩

theorem next_loss (hb : 0 ≤ b) (hx : Legal H X) (k : ℕ) (W : Finset V) :
    D (small H (2*k) X) W b ∅ ≤ D H W b X := by
  refine neg_le_neg (Real.log_le_log (Z_pos hb hx W) ?_)
  rw [start]
  refine law_mono hb fun Y _ => ?_
  by_cases hy : Legal H (X ∪ Y)
  · have hg : Legal (small H (2*k) X) Y := by
      intro F hf hs
      obtain ⟨E,he,rfl⟩ := (lives (mem_filter.mp hf).1).1
      exact hy _ he (cut.mp hs)
    simp [okay,hy,hg]
  simp only [okay,if_neg hy]
  split <;> norm_num

end
end Flagship.Containers.Routing.Square
