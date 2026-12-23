import ShallowBundles

/-!
# The integral price of a dense linear system
-/
namespace Flagship.Containers.Routing.Traces.Rows
open Finset Function Fragments Shadow Flagship.Containers.Routing.Cross Cross.Dense Cross.Dense.Cells
open scoped Classical
noncomputable section
variable {B V J : Type} [Fintype B] [DecidableEq B] [DecidableEq V] [Fintype J] [DecidableEq J]
variable {H : Graph B} {A C : Graph V} {S W E F U Z P Q : Finset V} {u v : V}
variable {G D T : Finset B} {x y z : B} {i j : J}
variable {k m l r s t n d : ℕ} {q p a b : ℝ}
variable {f : Row B V} {R : J → Row B V}


theorem one_label (C : Graph B) (p : ℝ)
    (hh : 0 ≤ p) (ht : Fintype.card B ≤ 2*(univ.filter (fun x : B => {x} ∈ C)).card) :
    Fintype.card B*p ≤ 2*bill p C := by
  let F := univ.filter (fun x : B => {x} ∈ C)
  have hf : (F.image (fun x => {x})) ⊆ C := by
    intro S hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp hx).2
  have hc : (F.card : ℝ)*p ≤ bill p C := by
    rw [bill_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => by positivity))
    rw [sum_image (show Set.InjOn (fun x => ({x} : Finset B)) F from
      fun _ _ _ _ h => singleton_injective h)]
    simp
  have hi : (Fintype.card B:ℝ) ≤ 2*F.card := by exact_mod_cast ht
  linarith [mul_le_mul_of_nonneg_right hi hh]

theorem linear_floor (hH : rich H k l univ) {C : Graph B}
    (hne : ∀ S ∈ C, S.Nonempty) (hc : ∀ G ∈ H, ∃ T ∈ C, T ⊆ G)
    (hp : 0 < p) (hu : p ≤ 1) (hl : p ≤ l*p^k) :
    Fintype.card B*p ≤ 2*bill p C := by
  let D := univ.filter (fun x : B => {x} ∈ C)
  by_cases ht : Fintype.card B ≤ 2*D.card
  · exact one_label C p hp.le ht
  let T := univ \ D
  have hn : (univ : Finset B).card ≤ 2*T.card := by
    have hh := card_sdiff_add_card_eq_card (subset_univ D)
    change T.card + D.card = _ at hh
    rw [card_univ] at hh ⊢
    omega
  have hm := hH.2 T (subset_univ _) hn
  rw [card_univ] at hm
  choose! g hg hs using hc
  have hv (G) (hi : G ∈ induced H T) : 1 < (g G).card := by
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    have ht := card_pos.mpr (hne _ (hg _ h))
    by_contra! he
    obtain ⟨x,hx⟩ := card_eq_one.mp (show (g G).card = 1 by omega)
    have hG := hs _ h
    rw [hx,singleton_subset_iff] at hG
    exact (mem_sdiff.mp (h' hG)).2 (mem_filter.mpr ⟨mem_univ _,hx ▸ hg _ h⟩)
  have hj : Set.InjOn g (induced H T) := by
    intro E he F hf hh
    by_contra h
    have he' := (mem_filter.mp he).1
    have hf' := (mem_filter.mp hf).1
    have hsub : g E ⊆ E ∩ F := subset_inter (hs _ he') (hh.symm ▸ hs _ hf')
    exact (hv E he).not_ge ((card_le_card hsub).trans (hH.1.1 E he' F hf' h))
  have hm' : (l:ℝ)*Fintype.card B ≤ (induced H T).card := by exact_mod_cast hm
  have hq : ((induced H T).card : ℝ)*p^k ≤ bill p C := by
    rw [bill_sum]
    have ha : (induced H T).image g ⊆ C := by
      intro S h
      obtain ⟨E,he,rfl⟩ := mem_image.mp h
      exact hg E (mem_filter.mp he).1
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => by positivity))
    rw [sum_image hj,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun E he => pow_le_pow_of_le_one hp.le hu
      ((card_le_card (hs E (mem_filter.mp he).1)).trans_eq (hH.1.2 E (mem_filter.mp he).1).2)
  linarith [mul_le_mul_of_nonneg_right hm' (show 0 ≤ p^k by positivity),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (Fintype.card B)),
    show 0 ≤ Fintype.card B*p by positivity]

end
end Flagship.Containers.Routing.Traces.Rows
