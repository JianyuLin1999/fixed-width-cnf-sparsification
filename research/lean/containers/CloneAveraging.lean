import CloneSections

/-!
# Each projected transversal has exactly the prescribed average price
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {m : ℕ} {D Z : Finset (V × Fin m)} {J : Graph (V × Fin m)}

variable [Fintype V]

theorem prob_copy (hm : 0 < m) (E : Finset V) (b : V → Fin m) (q : ℝ) :
    (∑ a : V → Fin m, if copy E b ⊆ copy univ a then q^E.card else 0) =
      ∑ _ : V → Fin m, (q/m)^E.card := by
  let f := fun v : V => fun i : Fin m => if v ∈ E then if i = b v then q else (0:ℝ) else 1
  have ha (a : V → Fin m) : (∏ v, f v (a v)) =
      if copy E b ⊆ copy univ a then q^E.card else 0 := by
    have hh : copy E b ⊆ copy univ a ↔ ∀ v ∈ E, a v = b v := by
      simp [copy,image_subset_iff]
    unfold f
    rw [←prod_filter,filter_mem_eq_inter,univ_inter,prod_ite_zero,prod_const]
    simp only [hh]
    split <;> simp_all only
  have hv (v : V) : (∑ i, f v i) = (m:ℝ) * (if v ∈ E then q/m else 1) := by
    have hp : (m:ℝ) ≠ 0 := by positivity
    by_cases h : v ∈ E <;> simp [f,h]
    field_simp
  simp_rw [←ha]
  rw [←Fintype.prod_sum]
  simp_rw [hv]
  rw [prod_mul_distrib,←prod_filter,filter_mem_eq_inter,univ_inter,
    prod_const,prod_const,sum_const,nsmul_eq_mul]
  simp

theorem average (hm : 0 < m) (hq : 0 ≤ q) (h : Covers J (blow H m)) :
    (∑ a : V → Fin m, Fragments.price (fun _ => q) (project J a)) ≤
      ∑ _ : V → Fin m, Fragments.price (fun _ => q/m) J := by
  calc
    _ ≤ ∑ a : V → Fin m, ∑ D ∈ J, if D ⊆ copy univ a then q^(downstairs D).card else 0 := by
      apply sum_le_sum
      intro a _
      rw [←sum_filter]
      unfold project Fragments.price
      simp_rw [prod_const]
      exact sum_image_le_of_nonneg fun _ _ => by positivity
    _ = _ := by
      unfold Fragments.price
      rw [sum_comm, sum_comm (s := univ) (t := J)]
      apply sum_congr rfl
      intro D hd
      obtain ⟨_,Z,hz,hs⟩ := h.2 D hd
      obtain ⟨E,he,b,rfl⟩ := in_blow.mp hz
      rw [←from_copy hs,downstairs_copy]
      simp only [prod_const,count_copy]
      exact prob_copy hm _ _ _

theorem project_price (hm : 0 < m) (hq : 0 ≤ q) (h : Covers J (blow H m)) :
    ∃ G, Covers G H ∧ Fragments.price (fun _ => q) G ≤ Fragments.price (fun _ => q/m) J := by
  have : (univ : Finset (V → Fin m)).Nonempty := ⟨fun _ => ⟨0,hm⟩,mem_univ _⟩
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le this (average hm hq h)
  exact ⟨_,project_cover h a,ha⟩

end
end Flagship.Containers.Routing
