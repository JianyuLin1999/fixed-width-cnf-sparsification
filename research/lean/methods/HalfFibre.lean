import HalfEnvelope

/-!
# Independent choices on the surviving clones of each point
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


def fibre (Z : Finset (V × Fin m)) (v : V) : Finset (Fin m) :=
  univ.filter fun i => (v,i) ∈ Z

def quote (y : ℝ) (Z : Finset (V × Fin m)) (v : V) : ℝ := y * (fibre Z v).card

def selector (S : Finset (Fin m)) (i : Fin m) : ℝ :=
  if S = ∅ then 1 / m else if i ∈ S then 1 / S.card else 0

theorem selector_nn (S : Finset (Fin m)) (i : Fin m) : 0 ≤ selector S i := by
  unfold selector
  split_ifs <;> positivity

theorem selector_sum (hm : 0 < m) (S : Finset (Fin m)) :
    ∑ i, selector S i = 1 := by
  by_cases hs : S = ∅
  · simp [selector,hs,hm.ne']
  have hp : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
  simp only [selector,hs,↓reduceIte,←sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul]
  have : (S.card:ℝ) ≠ 0 := by positivity
  field_simp

theorem selector_pick {S : Finset (Fin m)} {i : Fin m} (hi : i ∈ S) (y : ℝ) :
    selector S i * (y * S.card) = y := by
  have hp : 0 < S.card := card_pos.mpr ⟨i,hi⟩
  rw [selector,if_neg (nonempty_iff_ne_empty.mp ⟨i,hi⟩),if_pos hi]
  field_simp


variable [Fintype V] {Z : Finset (V × Fin m)} {J : Graph (V × Fin m)}

def chances (Z : Finset (V × Fin m)) (a : V → Fin m) : ℝ :=
  ∏ v, selector (fibre Z v) (a v)

theorem chances_nn (a : V → Fin m) : 0 ≤ chances Z a :=
  prod_nonneg fun _ _ => selector_nn _ _

theorem normalized (hm : 0 < m) (Z : Finset (V × Fin m)) :
    ∑ a, chances Z a = 1 := by
  unfold chances
  rw [←Fintype.prod_sum]
  simp [selector_sum hm]

theorem chances_pos {a : V → Fin m} (ha : 0 < chances Z a) (v : V) :
    (v,a v) ∈ Z ∨ fibre Z v = ∅ := by
  by_contra! h
  have hn : a v ∉ fibre Z v := fun hv => h.1 (mem_filter.mp hv).2
  exact ha.ne' (prod_eq_zero (mem_univ v) (by simp [selector,h.2.ne_empty,hn]))

theorem cylinder (hm : 0 < m) {E : Finset V} {b : V → Fin m} (he : copy E b ⊆ Z)
    (y : ℝ) :
    (∑ a : V → Fin m, chances Z a *
      if copy E b ⊆ copy univ a then ∏ v ∈ E, quote y Z v else 0) = y^E.card := by
  let f := fun v : V => fun i : Fin m => selector (fibre Z v) i *
    (if v ∈ E then if i = b v then quote y Z v else 0 else 1)
  have ha (a : V → Fin m) : (∏ v, f v (a v)) = chances Z a *
      if copy E b ⊆ copy univ a then ∏ v ∈ E, quote y Z v else 0 := by
    have hh : copy E b ⊆ copy univ a ↔ ∀ v ∈ E, a v = b v := by
      simp [copy,image_subset_iff]
    unfold f
    rw [prod_mul_distrib,←prod_filter,filter_mem_eq_inter,univ_inter,prod_ite_zero]
    simp only [hh,chances]
    split_ifs <;> rfl
  have hv (v : V) : (∑ i, f v i) = if v ∈ E then y else 1 := by
    by_cases h : v ∈ E
    · have hi : b v ∈ fibre Z v :=
        mem_filter.mpr ⟨mem_univ _,he (mem_image_of_mem (fun v => (v,b v)) h)⟩
      simp only [f,h,↓reduceIte,mul_ite,mul_zero,sum_ite_eq',mem_univ]
      exact selector_pick hi y
    simp [f,h,selector_sum hm]
  simp_rw [←ha]
  rw [←Fintype.prod_sum]
  simp_rw [hv]
  rw [←prod_filter,filter_mem_eq_inter,univ_inter,prod_const]

end
end Flagship.Containers.Routing.Half
