import ReachSoft

/-!
# An exponential upper bound for the softened avoidance probability
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

open Universality.Pivot
namespace Reach



theorem damp_step (hf : F ∉ A) (β : ℝ) (Y : Finset V) :
    damp (insert F A) β Y = 1 * damp A β Y +
      (-chance β) * (mark (F ⊆ Y) * damp A β Y) := by
  simp only [damp,tally,sum_insert hf,mul_add,Real.exp_add,chance]
  by_cases hh : F ⊆ Y <;> simp [mark,hh]
  ring

omit [DecidableEq V] in
theorem coin_damp_nn (hp : 0 ≤ p) (hp' : p ≤ 1) (W : Finset V) (A : Graph V) (β : ℝ) :
    0 ≤ coin W p (damp A β) := by
  unfold coin
  exact sum_nonneg fun X _ => mul_nonneg (mul_nonneg (pow_nonneg hp _)
    (pow_nonneg (sub_nonneg.mpr hp') _)) (Real.exp_pos _).le

theorem damp_moment (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (ha : ∀ F ∈ A, F ⊆ W ∧ F.card = k)
    (h : ∀ F ∈ A, ∀ B ⊆ A, β*boost id B F p ≤ 1/2) :
    coin W p (damp A β) ≤ Real.exp (-(β * p^k / 4)*A.card) := by
  induction A using Finset.induction_on with
  | empty =>
    have he : damp (∅ : Graph V) β = fun _ => 1 := by funext X;simp [damp,tally]
    simp [he,coin_fixed]
  | @insert F A hf ih =>
    have hl : A ⊆ insert F A := subset_insert ..
    obtain ⟨hw,hk⟩ := ha _ (mem_insert_self ..)
    have hh := h _ (mem_insert_self ..) _ hl
    have hx := ih (fun i hi => ha i (hl hi)) (fun j hj B hs => h j (hl hj) _ (hs.trans hl))
    have hy := damp_pin hp hp' hw (fun i hi => (ha i (hl hi)).1) hb
    have hnn := coin_damp_nn hp hp' W A β
    rw [hk] at hy
    have h1 : β*p^k/4 ≤ chance β*(p^k*(1-β*boost id A F p)) := by
      have he := mul_le_mul (show β/2 ≤ chance β by linarith [chance_half hb hb'])
        (mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-β*boost id A F p by linarith)
          (pow_nonneg hp k)) (by positivity) (chance_nn hb)
      linarith
    rw [funext (damp_step hf β),coin_linear,one_mul,card_insert_of_notMem hf,
      Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add,mul_comm (Real.exp _)]
    refine le_trans ?_ (mul_le_mul (Real.add_one_le_exp _) hx hnn (Real.exp_pos _).le)
    linarith [mul_le_mul_of_nonneg_right h1 hnn,mul_le_mul_of_nonneg_left hy (chance_nn hb)]

end Reach
end Sprinkle

end
end Flagship.Containers.Routing
