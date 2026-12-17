import HalfFibre

/-!
# The exact price of a lifted family by taking independent sections
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


variable [Fintype V] {Z : Finset (V × Fin m)} {J : Graph (V × Fin m)}


theorem trace_sum (a : V → Fin m) (J : Graph (V × Fin m)) (w : V → ℝ) :
    price w (project J a) =
      ∑ D ∈ J, if D ⊆ copy univ a then ∏ v ∈ downstairs D, w v else 0 := by
  have hi : Set.InjOn (downstairs (m := m) (V := V)) ↑(J.filter (fun D => D ⊆ copy univ a)) := by
    intro D hD B hB he
    have hd := from_copy (mem_filter.mp hD).2
    rw [he] at hd
    exact hd.symm.trans (from_copy (mem_filter.mp hB).2)
  unfold project price
  rw [sum_image hi,←sum_filter]

theorem average_cost (hm : 0 < m) (y : ℝ)
    (hj : ∀ D ∈ J, D ⊆ Z ∧ ∃ E b, copy E b = D) :
    (∑ a : V → Fin m, chances Z a * price (quote y Z) (project J a)) = bill y J := by
  simp_rw [trace_sum,mul_sum]
  rw [sum_comm,bill_sum]
  refine sum_congr rfl fun D hd => ?_
  obtain ⟨hs,E,b,rfl⟩ := hj D hd
  rw [downstairs_copy,count_copy]
  exact cylinder hm hs y

theorem project_lb {a₀ : V → Fin m} (hb : Based H W) (hy : 0 ≤ y) (ha : 0 < chances Z a₀)
    (hj : Covers J (induced (blow H m) Z)) :
    value (quote y Z) H ≤ price (quote y Z) (project J a₀) := by
  let U := univ.filter fun v => fibre Z v = ∅
  let T : Graph V := U.image fun v => {v}
  have hq (v : V) : 0 ≤ quote y Z v := mul_nonneg hy (Nat.cast_nonneg _)
  have h : ∀ E ∈ H, ∃ F ∈ project J a₀ ∪ T, F.Nonempty ∧ F ⊆ E := by
    intro E he
    by_cases he' : ∀ v ∈ E, (v,a₀ v) ∈ Z
    · have hs : copy E a₀ ⊆ Z := by
        intro z hz
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
        exact he' v hv
      have hi : copy E a₀ ∈ induced (blow H m) Z :=
        mem_filter.mpr ⟨in_blow.mpr ⟨E,he,a₀,rfl⟩,hs⟩
      obtain ⟨D,hd,hs'⟩ := hj.1 _ hi
      have hd' : D ⊆ copy univ a₀ :=
        hs'.trans (image_mono (fun v => (v,a₀ v)) (subset_univ E))
      have hf : downstairs D ∈ project J a₀ :=
        mem_image.mpr ⟨D,mem_filter.mpr ⟨hd,hd'⟩,rfl⟩
      refine ⟨_,mem_union_left _ hf,(hj.2 D hd).1.image _,?_⟩
      intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact (in_copy.mp (hs' hz)).1
    push Not at he'
    obtain ⟨v,hv,hn⟩ := he'
    have hU : v ∈ U := mem_filter.mpr ⟨mem_univ _,(chances_pos ha v).resolve_left hn⟩
    exact ⟨{v},mem_union_right _ (mem_image_of_mem (fun v => ({v} : Finset V)) hU),
      singleton_nonempty _,singleton_subset_iff.mpr hv⟩
  have ht : price (quote y Z) T = 0 := by
    apply sum_eq_zero
    intro F hf
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    rw [prod_singleton,quote,(mem_filter.mp hv).2,card_empty,Nat.cast_zero,mul_zero]
  have hn : 0 ≤ price (quote y Z) (project J a₀ ∩ T) :=
    sum_nonneg fun _ _ => prod_nonneg fun v _ => hq v
  have hu : price (quote y Z) (project J a₀ ∪ T) + price (quote y Z) (project J a₀ ∩ T) =
      price (quote y Z) (project J a₀) + price (quote y Z) T := sum_union_inter
  linarith [pay hb hq h]

theorem projected (hm : 0 < m) (hb : Based H W) (hy : 0 ≤ y)
    (hj : Covers J (induced (blow H m) Z)) : value (quote y Z) H ≤ bill y J := by
  have hs : ∀ D ∈ J, D ⊆ Z ∧ ∃ E b, copy E b = D := by
    intro D hd
    obtain ⟨-,F,hf,hs⟩ := hj.2 D hd
    obtain ⟨hp,hu⟩ := mem_filter.mp hf
    obtain ⟨E,-,a,rfl⟩ := in_blow.mp hp
    exact ⟨hs.trans hu,_,_,from_copy hs⟩
  rw [←average_cost hm y hs]
  calc
    _ = ∑ a, chances Z a * value (quote y Z) H := by rw [←sum_mul,normalized hm,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro a _
      rcases (chances_nn (Z := Z) a).eq_or_lt with h|h
      · rw [←h,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (project_lb hb hy h hj) h.le

end
end Flagship.Containers.Routing.Half
