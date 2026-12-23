import CloneTransfer
import RobustOptimum

/-!
# Removing the lower density restriction by passing to transversal blow-ups
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section

namespace Window
variable {V : Type*} [DecidableEq V] {H : Graph V}
variable {W S I C T : Finset V} {v : V} {a b t β p q δ κ : ℝ} {r : ℕ}
variable {m : ℕ}

omit [DecidableEq V] in
theorem cap (hr : Based H W) (hq : 0 ≤ q) (hh : Heavy q b H) : b ≤ q * W.card := by
  let A := W.filter fun v => ∃ E ∈ H, v ∈ E
  let G : Graph V := A.image fun v => {v}
  have hc : Covers G H := by
    constructor
    · intro E he
      obtain ⟨v,hv⟩ := (hr E he).1
      have ha : v ∈ A := mem_filter.mpr ⟨(hr E he).2 hv,E,he,hv⟩
      exact ⟨{v},mem_image_of_mem _ ha,singleton_subset_iff.mpr hv⟩
    · intro F hf
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
      obtain ⟨E,he,hs⟩ := (mem_filter.mp hv).2
      exact ⟨singleton_nonempty _,E,he,singleton_subset_iff.mpr hs⟩
  have hs : G.card ≤ W.card := card_image_le.trans (card_le_card (filter_subset _ _))
  refine (hh G hc).trans ?_
  rw [bill_sum]
  calc
    _ = ∑ _ ∈ G, q := by
      refine sum_congr rfl ?_
      intro F hf
      obtain ⟨v,_,rfl⟩ := mem_image.mp hf
      rw [card_singleton,pow_one]
    _ = q * G.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hs) hq

theorem price_step [Fintype V] (hm : 0 < m) (hq : 0 ≤ q)
    (hh : Heavy q (4 * δ * q * W.card) H) :
    Heavy (q/m) (4 * δ * (q/m) * (W ×ˢ (univ : Finset (Fin m))).card) (blow H m) := by
  intro A ha
  obtain ⟨G,hg,hp⟩ := project_price hm hq ha
  rw [card_product,card_univ,Fintype.card_fin,Nat.cast_mul,
    show 4 * δ * (q/m) * (W.card*m) = 4 * δ * q * W.card by field_simp]
  exact (hh G hg).trans hp

theorem trials (hp : 0 < p) (ha : p < a) (hq : 0 < q) (hd : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ q/m < δ ∧ p/m ≤ 1 - Real.exp (-(a/m)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (q/δ) (p*a/(a-p)))
  obtain ⟨hmq,hma⟩ := max_lt_iff.mp hm
  have hm' : (0:ℝ) < m := lt_trans (by positivity) hmq
  refine ⟨m,by exact_mod_cast hm',(div_lt_iff₀ hm').mpr ((div_lt_iff₀' hd).mp hmq),?_⟩
  have hu := (div_lt_iff₀ (sub_pos.mpr ha)).mp hma
  rw [Real.exp_neg,le_sub_comm,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hk : 0 ≤ 1-p/m := by
    have ht : p ≤ (m:ℝ) := le_of_mul_le_mul_right (by nlinarith) (hp.trans ha)
    exact sub_nonneg.mpr ((div_le_one hm').mpr ht)
  calc
    _ ≤ (a/m + 1) * (1 - p/m) := by field_simp; nlinarith
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hk

end Window
end
end Flagship.Containers.Routing
