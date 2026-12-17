import CountLaplace

/-!
# A lower-tail inequality for equal-size witnesses
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

open Sprinkle
variable {V ι : Type*} [DecidableEq V]
variable {W E F X Y : Finset V} {A : ι → Finset V} {L R : Finset ι} {o : ι}
variable {g : Finset V → ℝ}

variable [DecidableEq ι]

theorem laplace_drop (A : ι → Finset V) (L : Finset ι) (ho : o ∉ L) (ha : 0 ≤ a)
    (hu : a ≤ 1) (X : Finset V) : laplace A (insert o L) a X +
      a/2 * (mark (A o ⊆ X) * laplace A L a X) ≤ laplace A L a X := by
  unfold laplace amount
  rw [sum_insert ho]
  by_cases h : A o ⊆ X
  · rw [mark_true h,one_mul,mul_add,neg_add,Real.exp_add,mul_one,←add_mul]
    refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
    rw [←le_sub_iff_add_le,Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _),mul_comm (1-a/2)]
    exact le_trans (by nlinarith : (1:ℝ) ≤ (a+1)*(1-a/2))
      (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith))
  simp [h]

omit [DecidableEq ι] [DecidableEq V] in
theorem laplace_nn (hp : 0 ≤ p) (hp' : p ≤ 1) (A : ι → Finset V)
    (L : Finset ι) (a : ℝ) : 0 ≤ coin W p (laplace A L a) := by
  unfold coin laplace
  have : 0 ≤ 1-p := by linarith
  exact sum_nonneg fun _ _ => by positivity

theorem laplace_control (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hw : ∀ i ∈ L, A i ⊆ W ∧ (A i).card = k)
    (hb : ∀ i ∈ L, ∀ S ⊆ L, a * boost A S (A i) p ≤ 1/2) :
    coin W p (laplace A L a) ≤ Real.exp (-(a*p^k/4) * L.card) := by
  induction L using Finset.induction_on with
  | empty =>
    have e : laplace A ∅ a = fun _ => 1 := by funext X;simp [laplace,amount]
    simp [e,coin_fixed]
  | @insert i L hi ih =>
    have hl : L ⊆ insert i L := subset_insert ..
    obtain ⟨h₁,h₂⟩ := hw i (mem_insert_self ..)
    have h₃ := hb i (mem_insert_self ..) L hl
    have h₄ := ih (fun j hj => hw j (hl hj)) (fun j hj S hs => hb j (hl hj) _ (hs.trans hl))
    have h₅ := laplace_bound hp hp' h₁ ha (fun j hj => (hw j (hl hj)).1)
    rw [h₂] at h₅
    have h₆ := coin_mono hp hp' (W:=W) (fun X _ => laplace_drop A L hi ha hu X)
    rw [coin_plus,coin_factor] at h₆
    have ht : 0 ≤ coin W p (laplace A L a) := laplace_nn hp hp' ..
    have hv : p^k * (1/2) * coin W p (laplace A L a) ≤
        coin W p (fun X => mark (A i ⊆ X) * laplace A L a X) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
        (pow_nonneg hp _)) ht).trans h₅
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,mul_add,mul_one,
      Real.exp_add,mul_comm (Real.exp _)]
    refine le_trans ?_ (mul_le_mul (Real.add_one_le_exp _) h₄ ht (Real.exp_pos _).le)
    linarith [mul_le_mul_of_nonneg_left hv ha]

theorem amount_low (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hw : ∀ i ∈ L, A i ⊆ W ∧ (A i).card = k)
    (hb : ∀ i ∈ L, ∀ S ⊆ L, a * boost A S (A i) p ≤ 1/2)
    (hz : z ≤ p^k * L.card / 8) :
    coin W p (fun X => mark (amount A L X ≤ z)) ≤ Real.exp (-(a*z)) := by
  have h := laplace_control hp hp' ha hu hw hb
  have he (X : Finset V) : mark (amount A L X ≤ z) ≤ Real.exp (a*z) * laplace A L a X := by
    by_cases hx : amount A L X ≤ z
    · rw [mark_true hx,laplace,←Real.exp_add, Real.one_le_exp_iff]
      linarith [mul_le_mul_of_nonneg_left hx ha]
    rw [mark_false hx,laplace];positivity
  refine (coin_mono hp hp' (fun X _ => he X)).trans ?_
  rw [coin_factor]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hz ha]

end
end Flagship.Containers.Routing.Universality.Pivot
