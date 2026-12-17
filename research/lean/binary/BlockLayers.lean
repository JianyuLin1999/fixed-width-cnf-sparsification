import BlockIncidence

/-!
# Summing the high-degree layers over all nearly complete blocks
-/
namespace Flagship.Binary.Paper
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


variable {B : ℝ} {Y : Alphabet h M} {V : CNF (m*h)}

theorem layer_count (hh : 0 < h) (ha : 0 < α) (i : Fin m)
    (hi : i ∉ deficient Y V (α^2)) : (1-α)*h ≤ ((layer Y V α i).card:ℝ) := by
  let f := fun v : Fin h => degree (V ∩ input m Y) (pos i v)
  let T := layer Y V α i
  have hb (v : Fin h) : (f v : ℝ) ≤ (1-α)*h + if v ∈ T then α*h else 0 := by
    by_cases he : v ∈ T
    · rw [if_pos he]
      have hc : (f v:ℝ) ≤ h := by exact_mod_cast degree_cap V Y i v
      linarith
    rw [if_neg he,add_zero]
    refine le_of_not_gt (fun hl => he ?_)
    exact mem_filter.mpr ⟨mem_univ _,high_mem.mpr hl⟩
  have hs : (1-α^2)*(h:ℝ)^2 ≤ ∑ v, (f v:ℝ) := by
    have he := outside hi
    unfold load at he
    push_cast at he
    exact he
  have ht := hs.trans (sum_le_sum (s:=univ) fun v _ => hb v)
  rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at ht
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < α*h by positivity)
  change _ ≤ α*h*(T.card:ℝ)
  linarith only [ht]

theorem layer_total (Y : Alphabet h M) (V : CNF (m*h)) (α : ℝ) :
    ∑ i, (layer Y V α i).card = (high (V ∩ input m Y) ((1-α)*h)).card := by
  let T := high (V ∩ input m Y) ((1-α)*h)
  let f := fun j : Fin (m*h) => finProdFinEquiv.symm j |>.1
  have he (i : Fin m) : (layer Y V α i).card = (T.filter (fun j => f j = i)).card := by
    apply card_bij (fun v _ => finProdFinEquiv (i,v))
    · intro v hv
      exact mem_filter.mpr ⟨(mem_filter.mp hv).2, by simp only [f,Equiv.symm_apply_apply]⟩
    · intro u _ v _ he
      exact (Prod.mk.inj (finProdFinEquiv.injective he)).2
    intro j hj
    obtain ⟨ht,hh⟩ := mem_filter.mp hj
    have h₁ : finProdFinEquiv (i,(finProdFinEquiv.symm j).2) = j := by
      rw [← hh]
      exact finProdFinEquiv.apply_symm_apply _
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,by rw [h₁]; exact ht⟩,h₁⟩
  rw [sum_congr rfl (fun i _ => he i),sum_card_fiberwise_eq_card_filter]
  simp [T]

end
end Flagship.Binary.Paper
