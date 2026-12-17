import TwoPrune

/-!
# Retaining a quarter of the overall budget
-/
namespace Flagship.Containers.Routing.DualTime
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R D : ℝ} {m k n r i h s l j d : ℕ} {v : V}
theorem save (hq : 0 < q) (ha : 256*q ≤ a)
    (hc : 0 ≤ c) (hc' : 4*c ≤ 1) (hn : Sparse K W b c q)
    (hM : 0 ≤ M) (ht : Expansion.Plan M k n)
    (hr : ranked H W k) (hg : Guards K P H) (hp : P ⊆ W) (hl : Legal K P)
    (hb : b+c*(P.card+n*(2*a*W.card)) ≤ M/4) :
    ∃ G, Covers G H ∧ bill q G ≤ (3/4-(1/2:ℝ)^k) * M := by
  have ha' : 0 ≤ a := by linarith
  induction ht generalizing H P with
  | first =>
    obtain ⟨h₁,h₂⟩ := singleton hq.le hr hg
    refine ⟨H,h₁,h₂.trans ((hn _ hp hl).trans ?_)⟩
    push_cast at hb
    rw [pow_one]
    linarith
  | @stride k s j n _ h₁ h₂ h₃ h₄ ih =>
    rw [Nat.cast_succ] at hb
    have hz : 0 ≤ c*n*(2*a*W.card) := by positivity
    have he : b+c*(P.card+2*a*W.card) ≤ M/4 := by linarith
    obtain ⟨X,hX,hX',hX'',hy⟩ := drop_rank hq ha hr hg hp hl hc hc' hn he h₂ h₃ h₄
    have hh : b+c*((P ∪ X).card+n*(2*a*W.card)) ≤ M/4 := by
      have h₀ : ((P ∪ X).card:ℝ) ≤ P.card + 2*a*W.card :=
        (Nat.cast_le.mpr (card_union_le _ _)).trans (by rw [Nat.cast_add];linarith)
      linarith [mul_le_mul_of_nonneg_left h₀ hc]
    obtain ⟨G,hG,hg'⟩ := ih (early_rank K H W (P ∪ X) s) (early_guard _ _ _ _ _)
      (union_subset hp hX) hX' hh
    refine ⟨_,combine (hg X hX') hG,(merge_le hq.le _ _).trans ((add_le_add hy hg').trans ?_)⟩
    have h₀ := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (show s+1 ≤ k from h₁)
    rw [pow_succ] at h₀
    linarith [mul_le_mul_of_nonneg_right h₀ hM]


theorem affine (hq : 0 < q) (hM : 0 ≤ M) (hm : M ≤ 2^l)
    (hc : 0 ≤ c) (hc' : 4*c ≤ 1) (hn : Sparse K W b c q) (hl : Legal K ∅)
    (hr : ranked H W (2^h)) (hg : H ⊆ K)
    (hb : b+c*((steps l h:ℝ)*(512*q*W.card)) ≤ M/4) :
    ∃ G, Covers G H ∧ bill q G ≤ 3/4*M := by
  obtain ⟨r,hr',ht⟩ := make_plan hm h
  have hy : ranked H W r := fun E he =>
    ⟨(hr E he).1,(hr E he).2.1,(hr E he).2.2.trans hr'⟩
  have hu : Guards K ∅ H := fun X hx E he hE => hx E (hg he) (hE.trans subset_union_right)
  obtain ⟨G,hg',he⟩ := save hq le_rfl hc hc' hn hM ht hy hu (empty_subset _) hl
    (by rw [card_empty,Nat.cast_zero];linarith)
  exact ⟨G,hg',he.trans (by linarith [show 0 ≤ (1/2:ℝ)^r*M by positivity])⟩

end
end Flagship.Containers.Routing.DualTime
