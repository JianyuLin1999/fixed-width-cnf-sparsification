import FullRows

/-!
# A posterior correction can use the least occupied row
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


variable {L : Finset (V × Fin m)} {T : Graph (V × Fin m)}
  {J : V → Graph V} {K : V × Fin m → Graph (V × Fin m)}
  {t₀ : V → Fin m} {z : V × Fin m}

theorem row_power (hr : 2 ≤ r) :
    doubleRate (window r) r ^ r ≤ (r:ℝ)⁻¹ := by
  obtain ⟨ha,_,he⟩ := window_facts hr
  have hp : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hd : 0 ≤ doubleRate (window r) r := by
    have hh : law (univ : Finset (Fin r)) (window r) (fun _ => 0) ≤
        law (univ : Finset (Fin r)) (window r) paired :=
      law_mono ha.le fun X _ => by unfold paired; split <;> norm_num
    simpa only [law_const,at_most_one,card_univ,Fintype.card_fin] using hh
  have ht : doubleRate (window r) r ≤ Real.exp (-window r) := by
    rw [doubleRate,←Real.exp_nat_mul,he,Real.exp_log hp]
    have hu : window r ≤ (1+r*odds (window r))/(r:ℝ) := by
      rw [le_div_iff₀ hp,odds]
      nlinarith [Real.add_one_le_exp (window r)]
    linarith [Real.add_one_le_exp (-window r)]
  have hh := pow_le_pow_left₀ hd ht r
  rwa [←Real.exp_nat_mul,mul_neg,he,Real.exp_neg,Real.exp_log hp] at hh

theorem row_size (L : Finset (V × Fin m)) (v : V) :
    (inRow L v).card ≤ m := by
  have hs : inRow L v ⊆ {v} ×ˢ (univ : Finset (Fin m)) := fun z hz =>
    mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp hz).2,mem_univ _⟩
  simpa using card_le_card hs

variable [Fintype V]

theorem remove_row (v : V) (hv : v ∈ W) (L : Finset (V × Fin m)) :
    clean (blow {W} m) L ≤ (inRow L v).card := by
  have hl : Legal (blow {W} m) (L \ inRow L v) := by
    intro E he hs
    obtain ⟨F,hf,t,rfl⟩ := in_blow.mp he
    have he := mem_singleton.mp hf
    have hh := mem_sdiff.mp (hs (show (v,t v) ∈ copy F t from
      in_copy.mpr ⟨he.symm ▸ hv,rfl⟩))
    exact hh.2 (mem_filter.mpr ⟨hh.1,rfl⟩)
  have hh := clean_le hl L
  rw [sdiff_sdiff_self_left] at hh
  exact hh.trans (card_le_card inter_subset_right)

theorem row_adaptive (hr : 2 ≤ r) (hw : W.card = r) :
    law (W ×ˢ univ) (window r) (edits (blow {W} r)) ≤ 2 := by
  have hv : W.Nonempty := card_pos.mp (by omega)
  obtain ⟨ha,-⟩ := window_facts hr
  have hh : law (W ×ˢ univ) (window r) (edits (blow {W} r)) ≤
      law (W ×ˢ (univ : Finset (Fin r))) (window r)
        (fun X => 1 + r * crowded W X) := by
    refine law_mono ha.le fun L _ => ?_
    unfold edits crowded
    split
    next =>
      obtain ⟨v,hv⟩ := hv
      have h' : (clean (blow {W} r) L:ℝ) ≤ r :=
        Nat.cast_le.mpr ((remove_row v hv L).trans (row_size L v))
      linarith
    next hn =>
      push Not at hn
      obtain ⟨v,hv,hm⟩ := hn
      rw [mul_zero,add_zero]
      exact_mod_cast (remove_row v hv L).trans (by omega : (inRow L v).card ≤ 1)
  rw [law_plus _ _ _ (fun _ => 1) (crowded W),law_const,all_pairs,hw] at hh
  have hp : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hi := mul_le_mul_of_nonneg_left (row_power hr) hp.le
  rw [mul_inv_cancel₀ hp.ne'] at hi
  linarith



end
end Flagship.Containers.Routing
