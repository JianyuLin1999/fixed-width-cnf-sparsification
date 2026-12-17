import HalfAverage
import HalfSlope

/-!
# An exact identity for induced clone hypergraphs
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


variable [Fintype V] {Z : Finset (V × Fin m)} {J : Graph (V × Fin m)}


theorem lift_budget (hm : 0 < m) (hy : 0 ≤ y) (G : Graph V)
    (Z : Finset (V × Fin m)) :
    bill y (induced (blow G m) Z) ≤ price (quote y Z) G := by
  let J := induced (blow G m) Z
  have hj : ∀ D ∈ J, D ⊆ Z ∧ ∃ E b, copy E b = D := by
    intro D hd
    obtain ⟨he,hs⟩ := mem_filter.mp hd
    obtain ⟨E,-,b,rfl⟩ := in_blow.mp he
    exact ⟨hs,E,b,rfl⟩
  have hl (a : V → Fin m) : project J a ⊆ G := by
    intro F hf
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hf
    obtain ⟨E,he,b,rfl⟩ := in_blow.mp (mem_filter.mp (mem_filter.mp hd).1).1
    rw [downstairs_copy]
    exact he
  rw [←average_cost hm y hj]
  calc
    _ ≤ ∑ a, chances Z a * price (quote y Z) G := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (chances_nn a)
      exact sum_le_sum_of_subset_of_nonneg (hl a) fun _ _ _ =>
        prod_nonneg fun _ _ => mul_nonneg hy (Nat.cast_nonneg _)
    _ = _ := by rw [←sum_mul,normalized hm,one_mul]

theorem lift_pay (hr : ranked H W r) (hy : 0 ≤ y) (hg : Covers G H)
    (Z : Finset (V × Fin m)) :
    τ y (induced (blow H m) Z) ≤ bill y (induced (blow G m) Z) := by
  have hl : ranked (blow H m) (W ×ˢ univ) r := fun _ h => within h hr
  refine pay (rank_inside hl Z).base (fun _ => hy) ?_
  intro D hd
  obtain ⟨hf,hs⟩ := mem_filter.mp hd
  obtain ⟨E,he,a,rfl⟩ := in_blow.mp hf
  obtain ⟨F,hF,hF'⟩ := hg.1 E he
  have ht : copy F a ⊆ copy E a := image_mono (fun v => (v,a v)) hF'
  exact ⟨copy F a,mem_filter.mpr
    ⟨in_blow.mpr ⟨F,hF,a,rfl⟩,ht.trans hs⟩,(hg.2 F hF).1.image _,ht⟩

/-- Neither side uses a fractional cover. Fibres may be empty. -/
theorem compression (hr : ranked H W r) (hm : 0 < m) (hy : 0 ≤ y)
    (Z : Finset (V × Fin m)) :
    τ y (induced (blow H m) Z) = value (quote y Z) H := by
  apply le_antisymm
  · obtain ⟨G,hg,hc,-⟩ := attained hr.base (quote y Z)
    rw [←hc]
    exact (lift_pay hr hy hg Z).trans (lift_budget hm hy G Z)
  have hl : ranked (blow H m) (W ×ˢ univ) r := fun _ h => within h hr
  obtain ⟨J,hj,hc,-⟩ := optimal (rank_inside hl Z).base y
  exact (projected hm hr.base hy hj).trans_eq hc

theorem full_price (hr : ranked H W r) (hm : 0 < m) (hy : 0 ≤ y) :
    τ y (blow H m) = τ (y*m) H := by
  have hi : induced (blow H m) univ = blow H m := by ext; simp [induced]
  have he : quote y (univ : Finset (V × Fin m)) = fun _ => y*m := by
    funext v
    simp [quote,fibre]
  rw [←hi,compression hr hm hy,he,at_constant]

theorem deficit (hr : ranked H W r) (hm : 0 < m) (hy : 0 ≤ y) (hq : 0 ≤ q)
    (Z : Finset (V × Fin m)) :
    τ q H ≤ τ y (induced (blow H m) Z) +
      ∑ v, max (q - y * (fibre Z v).card) 0 := by
  rw [compression hr hm hy]
  exact budget hr.base (fun v => mul_nonneg hy (Nat.cast_nonneg _)) (fun _ => hq)
    univ (fun i h => (h (mem_univ i)).elim)

end
end Flagship.Containers.Routing.Half
