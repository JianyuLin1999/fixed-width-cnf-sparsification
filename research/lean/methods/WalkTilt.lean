import WalkStep

/-!
# Multiplying a joint moment by factors at other sites
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}
variable {O : Finset Ω} {μ : Ω → ℝ} {g : Ω → V → ℝ}

open Real

def Joint (O : Finset Ω) (μ : Ω → ℝ) (a β c : ℝ) (u : V → ℝ) (g : Ω → V → ℝ)
    (W : Finset V) : Prop :=
  ∀ S ⊆ W, ∑ ω ∈ O, μ ω * ∏ i ∈ S, atom a u (g ω) i ≤ c * β^S.card

omit [DecidableEq V] in
theorem factor_le (ha : 0 ≤ a) (hu : ∀ i, 1 ≤ u i) (w : V → ℝ) (i : V) :
    factor a w i ≤ 1 + atom a u w i := by
  unfold factor inc atom
  rcases le_total (1 - w i) 0 with h|h
  · rw [max_eq_right h,mul_zero,exp_zero]
    linarith [Real.exp_pos (a*(u i-w i))]
  rw [max_eq_left h]
  exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right (hu i) _) ha)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem Joint.more (hJ : Joint O μ a β c u g W)
    (hm : ∀ ω ∈ O, 0 ≤ μ ω) (ha : 0 ≤ a) (hu : ∀ i, 1 ≤ u i)
    (he : E ⊆ W) (hs : S ⊆ W) (hd : Disjoint E S) :
    (∑ ω ∈ O, μ ω * (∏ i ∈ S, atom a u (g ω) i) * ∏ i ∈ E, factor a (g ω) i)
      ≤ c * β^S.card * (1+β)^E.card := by
  induction E using Finset.induction_on generalizing S with
  | empty => simpa using hJ S hs
  | @insert i E hi ih =>
    have ht := insert_subset_iff.mp he
    have hx := disjoint_insert_left.mp hd
    have hi' : Disjoint E (insert i S) := disjoint_insert_right.mpr ⟨hi,hx.2⟩
    have h₁ := ih ht.2 hs hx.2
    have h₂ := ih ht.2 (insert_subset ht.1 hs) hi'
    refine le_trans ?_ ((add_le_add h₁ h₂).trans ?_)
    · rw [←sum_add_distrib]
      refine sum_le_sum fun ω hω => ?_
      rw [prod_insert hi,prod_insert hx.1]
      have h₀ := hm ω hω
      have hp : 0 ≤ μ ω * (∏ j ∈ S, atom a u (g ω) j) * ∏ j ∈ E, factor a (g ω) j := by
        unfold factor atom
        positivity
      have h := mul_le_mul_of_nonneg_left (factor_le ha hu (g ω) i) hp
      linarith only [h]
    · rw [card_insert_of_notMem hi,card_insert_of_notMem hx.1,pow_succ,pow_succ]
      exact le_of_eq (by ring)

theorem branch_identity (E : Finset V) (hs : v ∉ S) (a : ℝ) (u w : V → ℝ) :
    atom a u w v * (∏ i ∈ E.erase v, factor a w i) * (∏ i ∈ S, atom a u (raised E w) i) =
      (∏ i ∈ insert v S, atom a u w i) * ∏ i ∈ E \ insert v S, factor a w i := by
  have he : E \ insert v S = E.erase v \ S := by ext i; simp; tauto
  have h0 : ∀ i ∈ S, atom a u w i =
      (if i ∈ E.erase v then factor a w i else 1) * atom a u (raised E w) i := by
    intro i hi
    have hn : i ≠ v := fun h => hs (h ▸ hi)
    by_cases h : i ∈ E
    · rw [if_pos (mem_erase.mpr ⟨hn,h⟩),cancel_factor h]
    rw [if_neg (fun hh => h (mem_of_mem_erase hh)),one_mul]
    unfold atom
    rw [raised,if_neg h]
  rw [he,prod_insert hs,prod_congr (s₁ := S) rfl h0,prod_mul_distrib,
     ←prod_filter,show S.filter (fun i => i ∈ E.erase v) = E.erase v ∩ S by ext; simp only [mem_filter,mem_inter]; apply and_comm,
     ←prod_inter_mul_prod_sdiff (E.erase v) S (factor a w)]
  ring

end
end Flagship.Containers.Routing.Half.Walk
