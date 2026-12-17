import RootCountEdges

/-!
# In the dense regime singleton constraints already suffice
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Shadow
variable {X Z : Finset V} {L : Finset V → Finset V → Prop}
variable {u z : Finset V × Finset V}

def forced (H : Graph V) (W : Finset V) : Finset V := W.filter fun v => {v} ∈ H

theorem Nested.density (h : Nested H) (hb : Based H W)
    (hq : 0 ≤ q) (hu : q ≤ 1) :
    bill q H ≤ W.card*q^2 + (forced H W).card*q := by
  let A := H.filter fun E => E.card = 1
  have hc : A.card ≤ (forced H W).card := by
    rw [← card_image_of_injective (forced H W) (show Function.Injective (fun v => ({v} : Finset V))
      from fun _ _ he => singleton_inj.mp he)]
    apply card_le_card
    intro E he
    obtain ⟨he,hs⟩ := mem_filter.mp he
    obtain ⟨v,rfl⟩ := card_eq_one.mp hs
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨(hb _ he).2 (mem_singleton_self v),he⟩,rfl⟩
  rw [bill_sum]
  have hh : ∑ E ∈ H, q^E.card ≤ ∑ E ∈ H, (q^2 + if E.card = 1 then q else 0) := by
    apply sum_le_sum
    intro E he
    split_ifs with he'
    · rw [he',pow_one]; nlinarith
    rw [add_zero]
    have h' := card_pos.mpr (hb E he).1
    exact pow_le_pow_of_le_one hq hu (by omega)
  apply hh.trans
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast h.edges hb) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hq)

theorem forced_tail (H : Graph V) (W : Finset V) (hp : 0 ≤ p) (hu : p ≤ 1) :
    coin W p (okay H) ≤ Real.exp ((forced H W).card * (-p)) := by
  have hm : Antitone (okay H) := by
    intro X Y hs
    by_cases h : Legal H Y
    · simp [okay,h,h.mono hs]
    · simp only [okay,if_neg h]; split <;> norm_num
  apply (compare_coin hp hu W hm).trans
  rw [← absent_law (show forced H W ⊆ W from filter_subset _ _)]
  apply law_mono hp
  intro X _
  by_cases hx : Legal H X
  · have h₀ : Disjoint (forced H W) X :=
      disjoint_left.mpr fun v hv ht => hx _ (mem_filter.mp hv).2 (singleton_subset_iff.mpr ht)
    simp [absent,h₀,okay,hx]
  simp only [okay,if_neg hx,absent]; split <;> norm_num

theorem dense_nested_tail (h : Nested H) (hb : Based H W) (hq : 0 < q)
    (hd : q < δ) (hd' : δ < 1/2) (hy : Heavy q (4*δ*q*W.card) H)
    (hp : 0 ≤ p) (hu : p ≤ 1) :
    coin W p (okay H) ≤ Real.exp (-(3*δ*p*W.card)) := by
  have hh := (hy H (own_cover (fun E he => (hb E he).1))).trans
    (h.density hb hq.le (by linarith))
  have hs : 3*δ*W.card ≤ (forced H W).card := by
    apply le_of_mul_le_mul_right _ hq
    linarith [mul_le_mul_of_nonneg_right hd.le (by positivity : 0 ≤ q*W.card)]
  apply (forced_tail H W hp hu).trans
  rw [Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hs hp]

end Shadow

end
end Flagship.Containers.Routing
