import CellsPrice

/-!
# All local charges fit into the original cover bill
-/
namespace Flagship.Containers.Routing.Cross.Dense.Cells
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {B V J : Type} [Fintype B] [DecidableEq B] [DecidableEq V] [Fintype J] [DecidableEq J]
variable {H : Graph B} {A C : Graph V} {S W E F U Z : Finset V} {u v : V}
variable {G D T : Finset B} {x y z : B} {i j : J}
variable {k m l r t n d : ℕ} {q p a b : ℝ}

variable {f : Row B V} {R : J → Row B V}


omit [DecidableEq B] in
theorem load_one (hn : Network R m) (hne : S.Nonempty) (hq : 0 < q)
    (hm : m*q = 1) :
    ((univ.filter fun i => S ⊆ site (R i)).card:ℝ) * unitVal q S ≤ q^S.card := by
  by_cases h : 1 < S.card
  · have hx : (univ.filter fun i => S ⊆ site (R i)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      exact one_site hn (mem_filter.mp hi).2 (mem_filter.mp hj).2 h
    rw [unitVal,max_eq_left (show 2 ≤ S.card from h)]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hx)
  · obtain ⟨v,rfl⟩ := card_eq_one.mp (show S.card = 1 by have := card_pos.mpr hne; omega)
    simp only [singleton_subset_iff,hn.2.2,unitVal,card_singleton,show max 1 2 = 2 by decide,
      pow_one,pow_two,←mul_assoc,hm,one_mul,le_refl]

omit [DecidableEq B] in
theorem combined (hn : Network R m) (hne : ∀ S ∈ C, S.Nonempty) (hq : 0 < q)
    (hm : m*q = 1) : ∑ i, cost (R i) C q ≤ bill q C := by
  simp only [cost,localTests,sum_filter,bill_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro S hs
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact load_one hn (hne _ hs) hq hm

variable [Fintype V]

omit [DecidableEq B] [DecidableEq J] in
theorem point_count (hn : Network R m) :
    (Fintype.card J:ℝ) * (2*Fintype.card B) = Fintype.card V * (m:ℝ) := by
  have h : ∑ i : J, ∑ v : V, (if v ∈ site (R i) then 1 else 0 : ℕ) =
      Fintype.card J * (2*Fintype.card B) := by
    simp [site_card (hn.1 _)]
  rw [sum_comm] at h
  have hv (v : V) : ∑ i, (if v ∈ site (R i) then 1 else 0 : ℕ) = m := by
    rw [←sum_filter,sum_const,hn.2.2]; simp
  simp only [hv,sum_const,card_univ,smul_eq_mul] at h
  exact_mod_cast h.symm

theorem full_floor [Nonempty B] (hn : Network R m) (hH : rich H k l univ)
    (hq : 0 < q) (hq' : q ≤ 1) (hm : m*q = 1) (hl : q^2 ≤ l*q^(2*k)) :
    Heavy q (q*Fintype.card V/4) (allRows R H) := by
  intro C hc
  have hh (i : J) (hi : i ∈ (univ : Finset J)) :
      (Fintype.card B:ℝ)*q^2 ≤ 2 * cost (R i) C q := by
    exact row_floor (hn.1 i) hH (fun S hs => (hc.2 S hs).1)
      (fun G hg => hc.1 (lift (R i) G) (all_mem.mpr ⟨i,mem_image.mpr ⟨G,hg,rfl⟩⟩))
      hq hq' hl
  have h := sum_le_sum hh
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_sum] at h
  have ht := combined hn (fun S hs => (hc.2 S hs).1) hq hm
  linarith [congrArg (fun s : ℝ => s*q^2) (point_count hn),
    congrArg (fun s : ℝ => s*q*Fintype.card V) hm]

end
end Flagship.Containers.Routing.Cross.Dense.Cells
