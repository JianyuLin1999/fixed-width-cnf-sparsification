import SwitchMatrix

/-!
# The charge for every long nonempty remainder
-/
namespace Flagship.Containers.Fragments
open Finset Function
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G T : Graph V} {X Y F D E Q : Finset V}
variable {q w : V → ℝ} {b t z a : ℝ} {k r n : ℕ}


def price (q : V → ℝ) (G : Graph V) : ℝ := ∑ E ∈ G, ∏ v ∈ E, q v
def monomial (q : V → ℝ) (t : ℝ) (Y : Finset V) : ℝ := ∏ v ∈ Y, t * q v
def book (H : Graph V) (q : V → ℝ) (t : ℝ) : ℝ := ∑ Y ∈ hull H, monomial q t Y

omit [DecidableEq V] in
theorem mono_nn (hq : ∀ v, 0 ≤ q v) (ht : 0 ≤ t) (Y : Finset V) :
    0 ≤ monomial q t Y := prod_nonneg fun v _ => mul_nonneg ht (hq v)

theorem book_one (hq : ∀ v, 0 ≤ q v) (ht : 0 ≤ t) (H : Graph V) :
    1 ≤ book H q t := by
  have h := single_le_sum (fun Y (_ : Y ∈ hull H) => mono_nn hq ht Y) (empty_in H)
  simpa only [monomial, book, prod_empty] using h

/-- A local transport inequality suffices. The ambient family need not
consist of unions and the weight need not be a product. -/
theorem weighted_switch {A : Graph V} {u : Finset V → ℝ}
    (hr : ∀ E ∈ H, E.card ≤ r) (hu : ∀ Y ∈ A, 0 ≤ u Y)
    (hm : ∀ X ∈ A, ∀ F ∈ big H r X,
      X ∪ F ∈ A ∧ u X * (∏ v ∈ F, q v) * 2^(r+1) ≤ u (X ∪ F)) :
    ∑ X ∈ A, u X * price q (big H r X) ≤ ∑ Y ∈ A, u Y * (Y.card / 2) := by
  unfold price
  simp_rw [mul_sum]
  refine (push (B := A) (M := menu H) (g := fun Y _ => u Y / 2^(r+1))
    (fun X hx F hf => ⟨apart (big_live hf), (hm X hx F hf).1,in_menu (big_live hf)⟩)
    (fun Y hy _ _ => div_nonneg (hu Y hy) (by positivity))
    (fun X hx F hf => (le_div_iff₀ (by positivity)).mpr (hm X hx F hf).2)).trans ?_
  refine sum_le_sum fun Y hy => ?_
  rw [sum_const, nsmul_eq_mul]
  have hh : ((menu H Y).card : ℝ) ≤ (Y.card : ℝ) * 2^r := by
    exact_mod_cast menu_size hr Y
  calc
    _ ≤ (Y.card : ℝ) * 2^r * (u Y / 2^(r+1)) :=
      mul_le_mul_of_nonneg_right hh (div_nonneg (hu Y hy) (by positivity))
    _ = _ := by rw [pow_succ]; field_simp

theorem long_cost (hr : ∀ E ∈ H, E.card ≤ r) (hq : ∀ v, 0 ≤ q v) :
    ∑ X ∈ hull H, monomial q 4 X * price q (big H r X) ≤
      ∑ Y ∈ hull H, monomial q 4 Y * (Y.card / 2) := by
  apply weighted_switch hr (fun Y _ => mono_nn hq (by norm_num) Y)
  intro X hx F hf
  refine ⟨add_live hx (big_live hf), ?_⟩
  have hs : r / 2 < F.card := (mem_filter.mp hf).2
  have hh : (2:ℝ)^(r+1) ≤ 4^F.card := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hn : 0 ≤ monomial q 4 X * ∏ v ∈ F, q v :=
    mul_nonneg (mono_nn hq (by norm_num) X) (prod_nonneg fun v _ => hq v)
  refine (mul_le_mul_of_nonneg_left hh hn).trans_eq ?_
  unfold monomial
  rw [prod_union (apart (big_live hf)), prod_mul_distrib (s := F), prod_const]
  ring

end
end Flagship.Containers.Fragments
