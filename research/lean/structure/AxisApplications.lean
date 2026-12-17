import AxisExample

/-!
# The two restricted conjectures on the separation family
-/
namespace Flagship.Containers.Routing.Cross.Axis
open Finset Function Fragments Shadow Pivotal
open scoped Classical
noncomputable section
variable {B I : Type} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
variable {a b c : B} {i j : I} {q u : ℝ} {k r m n : ℕ}
variable {x y z w : Board I B} {S E F G : Finset (Board I B)} {A : Graph (Board I B)}


theorem applies (hk : 2 ≤ k) (hm : Even m) (hm' : 8*k < m) (hm'' : 56 < m) :
    let H := exampleFamily m k
    let W := (univ : Finset (Ground m k))
    let q := 1/(m:ℝ)
    let δ := 1/(8*(k:ℝ))
    0 < q ∧ q < δ ∧ δ < 1/2 ∧ 56*q < 1 ∧
    bill q H = 4*δ*q*W.card ∧ Heavy q (4*δ*q*W.card) H ∧
    (∀ p : ℝ, 56*q ≤ p → p ≤ 1 → coin W p (okay H) ≤ Real.exp (-(δ*p*W.card))) ∧
    Maps H W q δ 224 := by
  intro H W q δ
  have hm0 : (56:ℝ) < m := by exact_mod_cast hm''
  have hk0 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hM : (8:ℝ)*k < m := by exact_mod_cast hm'
  have hm1 : (0:ℝ) < m := by linarith
  have hk1 : (0:ℝ) < k := by linarith
  have hq : 0 < q := by unfold q; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hq' : q < δ := one_div_lt_one_div_of_lt (by positivity) hM
  have hd' : δ < 1/2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hq1 : 56*q < 1 := by unfold q; rw [←mul_div_assoc,div_lt_iff₀ hm1]; linarith
  obtain ⟨hs,_,hr,_,hb,hv,_⟩ := separation hk hm (by omega : 2 ≤ m)
  have he : bill q H = 4*δ*q*W.card := by
    apply mul_left_cancel₀ (by positivity : 2*(k:ℝ) ≠ 0)
    change (2*(k:ℝ))*bill q (exampleFamily m k) = _
    rw [hb]
    change q*(W.card:ℝ) = _
    unfold δ
    field_simp
    ring
  have hg : Heavy q (4*δ*q*W.card) H := he ▸ (show Heavy q (bill q H) H from hv)
  refine ⟨hq,hq',hd',hq1,he,hg,?_,?_⟩
  · intro p hp hu
    have hb' : Based H W := fun E h =>
      ⟨card_pos.mp (by rw [hr E h]; omega),subset_univ _⟩
    have hh := sparse_tail hs hb' hq (by convert hp using 2; norm_num [scale]) hu hg
    have hc : p*(4*δ*q*W.card)/(4*q) = δ*p*W.card := by field_simp
    rwa [hc] at hh
  · have hh := sparse_maps hs hq hd (by linarith) W
    rw [show 4*scale 1 = 224 by norm_num [scale]] at hh
    exact hh

end
end Flagship.Containers.Routing.Cross.Axis
