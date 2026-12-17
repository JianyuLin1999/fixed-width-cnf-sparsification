import CrossCount

/-!
# The two charges at the same legal set
-/
namespace Flagship.Containers.Routing.Cross
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y Z S E F U T : Finset V} {v : V}
variable {q p x y t a b δ : ℝ} {m k n r i h l d : ℕ}


theorem mean_extra (hb : Based H W) (ha : 0 < a) (hq : 0 < q)
    (hs : Sparse H d) (hc : 4*d*q ≤ a) :
    law W a (fun X => okay H X * bill q (extra H X)) ≤
      accept W a (Legal H) * (q/3 * instant H W a) := by
  have hw : a ≤ odds a := by unfold odds; linarith [Real.add_one_le_exp a]
  have hw' := ha.trans_le hw
  have hd : (d:ℝ) * (q / odds a) ≤ 1/4 := by
    rw [←mul_div_assoc,div_le_iff₀ hw']
    linarith
  have h := law_mono (W:=W) ha.le (fun Z _ => count hs (by positivity) hd Z)
  rw [special hb ha q]
  refine h.trans_eq ?_
  rw [law_scale,core_total hb ha]
  field_simp

theorem two_costs (hb : Based H W) (ha : 0 < a) (hq : 0 < q)
    (hs : Sparse H d) (hc : 4*d*q ≤ a) :
    ∃ X, Legal H X ∧ 3/4 * bill q (extra H X) + q * pressure W a (choices H X)
      ≤ (9/4*q) * instant H W a := by
  apply choose_mean hb ha.le
  have e : (fun X => okay H X *
      (3/4 * bill q (extra H X) + q * pressure W a (choices H X))) =
      (fun X => 3/4 * (okay H X * bill q (extra H X)) +
        q * (okay H X * pressure W a (choices H X))) := by
    funext X
    ring
  rw [e,law_plus,law_scale]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (mean_extra hb ha hq hs hc) (by norm_num : (0:ℝ) ≤ 3/4))
    (mul_le_mul_of_nonneg_left (mean_pressure hb ha) hq.le)).trans_eq (by ring)

theorem prob : (3:ℝ)/4 ≤ chance 2 := by
  have hh := Real.exp_one_gt_d9
  have he : (4:ℝ) ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1 + 1 by norm_num,Real.exp_add]
    nlinarith
  unfold chance
  rw [Real.exp_neg]
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) he
  rw [one_div (Real.exp 2)] at hi
  linarith

theorem via_spoke (hh : Based H W) (hs : ∀ E ∈ H, v ∈ E) (hv : v ∈ W)
    (ha : 0 < a) (hq : 0 < q)
    (ih : ∅ ∉ spokes H v → Pays (spokes H v) (W.erase v) q a 2) :
    ∃ G, Covers G H ∧ 3/4 * bill q G ≤ q * law W a (fun X => fired H (insert v X)) := by
  have hh₁ : hit (W.erase v) a (spokes H v) = law W a (fun X => fired H (insert v X)) := by
    apply mul_left_cancel₀ (chance_pos ha).ne'
    rw [←star_chance hv hs,notice hv hs]
  rw [←hh₁]
  rcases H.eq_empty_or_nonempty with he|he
  · subst H
    refine ⟨∅,own_cover (by simp),?_⟩
    have hz : okay (spokes (∅ : Graph V) v) = fun _ => 1 := by
      funext X
      simp [okay,Legal,spokes]
    rw [bill_none,hit,hz,law_const]
    simp
  obtain ⟨G,hg,hg'⟩ := rooted hs he hh ha.le (by norm_num) hq.le ih
  refine ⟨G,hg,(mul_le_mul_of_nonneg_right prob ?_).trans hg'⟩
  rw [bill_sum]
  exact sum_nonneg fun _ _ => by positivity

end
end Flagship.Containers.Routing.Cross
