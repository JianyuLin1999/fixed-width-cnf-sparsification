import ExpandPlan

/-!
# Summing the prices along an integer rank schedule
-/
namespace Flagship.Containers.Routing.Expansion
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C : Finset V}
variable {q p x y t a δ b u c z M R D : ℝ} {m k n r i h s l j d : ℕ} {v : V}

theorem singleton (hq : 0 ≤ q) (hr : ranked H W 1) (hg : Guards K P H) :
    Covers H H ∧ bill q H ≤ q*(blocked K W P).card := by
  have he : ∀ E ∈ H, E.card = 1 := by
    intro E hE
    have := card_pos.mpr (hr E hE).1
    exact le_antisymm (hr E hE).2.2 this
  have hs : H ⊆ (blocked K W P).image (fun v => {v}) := by
    intro E hE
    obtain ⟨v,rfl⟩ := card_eq_one.mp (he E hE)
    refine mem_image.mpr ⟨v,mem_filter.mpr ⟨(hr _ hE).2.1 (mem_singleton_self _),?_⟩,rfl⟩
    intro h
    exact hg {v} (by rwa [union_comm,singleton_union]) {v} hE Subset.rfl
  refine ⟨⟨fun E hE => ⟨E,hE,Subset.rfl⟩,fun E hE => ⟨(hr E hE).1,E,hE,Subset.rfl⟩⟩,?_⟩
  rw [bill_sum,sum_congr rfl (g:=fun _ => q) (fun E hE => by rw [he E hE,pow_one]),
    sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)) hq

theorem merge_le (hq : 0 ≤ q) (H G : Graph V) :
    bill q (H ∪ G) ≤ bill q H + bill q G := by
  rw [bill_sum,bill_sum,bill_sum,←sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

theorem execute (hq : 0 < q) (ha : 256*q ≤ a)
    (hc : 0 ≤ c) (hc' : 4*c ≤ 1) (hn : Sparse K W b c q)
    (hM : 0 ≤ M) (ht : Plan M k n)
    (hr : ranked H W k) (hg : Guards K P H) (hp : P ⊆ W) (hl : Legal K P)
    (hb : b+c*(P.card+n*(2*a*W.card)) ≤ M/4) :
    ∃ G, Covers G H ∧ bill q G ≤ (1-(1/2:ℝ)^k) * M := by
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

end
end Flagship.Containers.Routing.Expansion
